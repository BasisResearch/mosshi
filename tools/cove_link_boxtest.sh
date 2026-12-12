#!/bin/sh
# Live sessions from this Mac to a host's mosshi daemon over the tailnet,
# kept running across a host reboot (D18), and the checks after it.
#   cove_link_boxtest.sh start            start the sessions (detached; logs in $W)
#   cove_link_boxtest.sh mark             note the state before a reboot (ring ends, pids, boot id)
#   cove_link_boxtest.sh check            the checks after it (exit 1 on any failure)
#   cove_link_boxtest.sh simreboot [S]    a simulated reboot of the host side (S s down)
#   cove_link_boxtest.sh stop             end the sessions, on both sides
# Sessions:
#   agent1, agent2: agent-like: a numbered, timestamped line a second, a
#     2000-line burst every 10 minutes, typed lines echoed; the number is kept
#     in a file on the host, so a program started again after a reboot resumes
#     from it (as `claude --resume` does), and says so ("resumed at N");
#   shell1: a root shell, idle; `check` types a command into it.
# Each attach reads a FIFO held open, so it stays up without a terminal.
set -eu
CL=${COVE_LINK_BIN:-$(cd "$(dirname "$0")/.." && pwd)/spec/.lake/build/bin/mosshi}
HOST=${HOST:-mochi-box}
ADDR=${ADDR:-100.69.121.94}
PORT=${PORT:-7767}
SSHH=${SSHH:-hetzner-mochi}
W=${W:-$HOME/cove-link-boxtest}
HDIR=${HDIR:-/var/lib/cove-link/holders}
BT=/var/lib/cove-link/boxtest
SESS="agent1 agent2 shell1"
mkdir -p "$W"

prog() {
  printf '%s' ": cove-boxtest-prog; trap 'kill 0' EXIT HUP TERM; mkdir -p $BT; C=$BT/$1.count; i=\$(cat \$C 2>/dev/null || echo 0); echo resumed at \$i; (while :; do i=\$((i+1)); echo a:\$i \$(date +%s) || exit; echo \$i > \$C; [ \$((i % 600)) = 0 ] && seq 1 2000 | sed s/^/burst:\$i:/; sleep 1; done) & while read l; do echo got:\$l; done"
}

start1() {
  s=$1; shift
  rm -f "$W/$s.in"; mkfifo "$W/$s.in"
  # The FIFO held open for writing, so the attach never sees end of input.
  nohup sh -c "exec 3<>'$W/$s.in'; while :; do sleep 3600; done" > /dev/null 2>&1 &
  echo $! > "$W/$s.holdpid"
  nohup "$CL" attach --host "$HOST" --addr "$ADDR" --port "$PORT" --create "$s" -- "$@" < "$W/$s.in" >> "$W/$s.log" 2>&1 &
  echo $! > "$W/$s.pid"
}

typein() { printf '%s\r' "$2" > "$W/$1.in"; }

clean() { tr -d '\r' < "$W/$1.log" | tr -d '\000'; }

case "${1:-}" in
start)
  for s in agent1 agent2; do start1 $s sh -c "$(prog $s)"; done
  start1 shell1 bash
  sleep 5
  for s in $SESS; do printf '%s attach pid %s, %s bytes\n' $s "$(cat "$W/$s.pid")" "$(wc -c < "$W/$s.log" | tr -d ' ')"; done
  ;;
mark)
  date +%s > "$W/mark.time"
  ssh "$SSHH" "cat /proc/sys/kernel/random/boot_id; for s in $SESS; do printf '%s ' \$s; cat $HDIR/\$s/ring/reserved; done" > "$W/mark.host"
  for s in $SESS; do clean $s | grep -c '^\[mosshi: session restarted\]$' > "$W/$s.markrestarts" || true; done
  cat "$W/mark.host"
  ;;
simreboot)
  down=${2:-30}
  # Everything of the daemon's unit killed at once (daemon, holders, programs),
  # each ring's last segment cut by 4 KB, its reservation's boot id changed,
  # the host "down" for a while, the daemon started again.
  ssh "$SSHH" "set -e
    systemctl stop cove-link-l3
    for p in \$(cat /sys/fs/cgroup/system.slice/cove-link-l3.service/cgroup.procs); do kill -9 \$p 2>/dev/null || true; done
    for s in $SESS; do R=$HDIR/\$s/ring; last=\$(ls \$R | grep -E '^[0-9]+\$' | sort -n | tail -1)
      sz=\$(stat -c %s \$R/\$last); truncate -s \$(( sz > 4096 ? sz - 4096 : 0 )) \$R/\$last
      read res b < \$R/reserved; echo \"\$res simulated-earlier-boot\" > \$R/reserved; done
    sleep $down
    systemctl start cove-link-l3"
  date +%s > "$W/up.time"
  echo "host side down $down s, daemon started again"
  ;;
check)
  fail=0
  bad() { echo "FAIL $*"; fail=1; }
  ok() { echo "ok   $*"; }
  t0=$(cat "$W/mark.time" 2>/dev/null || echo 0)
  # 1. The host: a new boot (or, after simreboot, the same), the service up, new holders.
  ssh "$SSHH" "echo boot \$(cat /proc/sys/kernel/random/boot_id); echo up \$(cut -d. -f1 /proc/uptime); echo svc \$(systemctl is-active cove-link-l3) \$(systemctl is-enabled cove-link-l3); for s in $SESS; do echo hold \$s \$(pgrep -f \"[c]ove-link hold \$s \" | head -1); echo res \$s \$(cat $HDIR/\$s/ring/reserved); done" > "$W/check.host"
  grep -q "^svc active enabled" "$W/check.host" && ok "host: cove-link-l3 active and enabled" || bad "host: service $(grep ^svc "$W/check.host")"
  oldboot=$(head -1 "$W/mark.host" 2>/dev/null || echo none); newboot=$(sed -n 's/^boot //p' "$W/check.host")
  [ "$oldboot" != "$newboot" ] && ok "host: a new boot ($(sed -n 's/^up //p' "$W/check.host") s up)" || echo "note host: same boot as at mark (a simulation, or no reboot yet)"
  for s in $SESS; do
    pid=$(cat "$W/$s.pid")
    kill -0 "$pid" 2>/dev/null && ok "$s: the attach on this Mac never ended (pid $pid)" || bad "$s: the attach ended: $(clean $s | tail -2 | tr '\n' ' ')"
    grep -q "^hold $s [0-9]" "$W/check.host" && ok "$s: a holder on the host" || bad "$s: no holder on the host"
    n=$(clean $s | grep -c '^\[mosshi: session restarted\]$' || true); m=$(cat "$W/$s.markrestarts" 2>/dev/null || echo 0)
    [ "$n" -gt "$m" ] && ok "$s: '[mosshi: session restarted]' since the mark ($m before, $n now)" || bad "$s: no new restart marker since the mark ($m before, $n now)"
    old=$(grep "^$s " "$W/mark.host" 2>/dev/null | awk '{print $2}'); new=$(sed -n "s/^res $s //p" "$W/check.host" | awk '{print $1}')
    [ -n "$old" ] && [ "${new:-0}" -ge "$old" ] && ok "$s: ring reservation $old then $new (no offset reused)" || bad "$s: reservation $old then $new"
  done
  for s in agent1 agent2; do
    # The program's lines, run by run: in order, nothing twice inside a run; the
    # run after the restart resumes where the count file says, and is current.
    clean $s | awk -v s=$s '
      /^\[mosshi: session restarted\]$/ { run++; prev = -1; next }
      /^resumed at [0-9]+$/ { res[run] = $3; prev = $3; next }
      /^a:[0-9]+ / { n = substr($1, 3) + 0; if (prev >= 0 && n != prev + 1) { bad++; if (bad < 4) print "gap " prev " -> " n " in run " run } prev = n; last = n; lastt = $2 }
      END { printf "runs %d last %d at %d bad %d\n", run + 1, last, lastt, bad + 0 }' > "$W/$s.chk"
    r=$(tail -1 "$W/$s.chk")
    case "$r" in *" bad 0") ok "$s: output in order, once, in every run ($r)";; *) bad "$s: $(cat "$W/$s.chk" | tr '\n' ' ')";; esac
    lastt=$(echo "$r" | awk '{print $6}'); age=$(( $(date +%s) - lastt ))
    [ "$age" -le 5 ] && ok "$s: current (last line ${age} s old)" || bad "$s: last line ${age} s old"
    tok="k$(date +%s)$s"; typein $s "$tok"
    i=0; while ! clean $s | grep -q "^got:$tok$"; do i=$((i+1)); [ $i -gt 100 ] && break; sleep 0.1; done
    [ "$(clean $s | grep -c "^got:$tok$")" = 1 ] && ok "$s: a keystroke line reached the program once (${i}00 ms)" || bad "$s: typed line seen $(clean $s | grep -c "^got:$tok$") times"
  done
  tok="sh$(date +%s)"; typein shell1 "echo $tok-\$((6*7))"
  i=0; while ! clean shell1 | grep -q "$tok-42"; do i=$((i+1)); [ $i -gt 100 ] && break; sleep 0.1; done
  clean shell1 | grep -q "$tok-42" && ok "shell1: the shell runs a typed command (${i}00 ms)" || bad "shell1: no answer to a typed command"
  # Who may connect, after the reboot too.
  a=$(ssh "$SSHH" "/opt/cove-link/bin/cove-link allowed 100.78.85.47; /opt/cove-link/bin/cove-link allowed 100.95.108.61" 2>&1 | awk '{print $1}' | tr '\n' ' ')
  [ "$a" = "allowed refused " ] && ok "allowlist: this Mac allowed, another user's Mac refused" || bad "allowlist: $a"
  [ $fail = 0 ] && echo "box reboot checks: all passed" || echo "box reboot checks: FAILED"
  exit $fail
  ;;
stop)
  for s in $SESS; do
    [ -f "$W/$s.pid" ] && { printf '\035d' > "$W/$s.in" 2>/dev/null & sleep 1; kill "$(cat "$W/$s.pid")" 2>/dev/null || true; }
    [ -f "$W/$s.holdpid" ] && kill "$(cat "$W/$s.holdpid")" 2>/dev/null || true
  done
  ssh "$SSHH" "for s in $SESS; do h=\$(pgrep -f \"[c]ove-link hold \$s \" | head -1); [ -n \"\$h\" ] || continue; for c in \$(pgrep -P \$h); do kill -9 -- -\$c 2>/dev/null || kill -9 \$c; done; kill \$h; done; echo left \$(pgrep -f '[:] cove-boxtest-prog' | wc -l)"
  ;;
*) sed -n '2,16p' "$0"; exit 2 ;;
esac
