#!/bin/sh
# Link vs ssh over the real tailnet (D16): the storm test, or the echo test,
# under network conditions set on HOST. This machine is the
# client, HOST (a second tailnet node, reached by `ssh HOST` on port 22) runs
#   - `mosshi daemon` on its tailnet address, port 7767, with the normal
#     authorization (tailscale whois; no test switches), started beforehand;
#   - a private sshd on its tailnet address, port 2222, for the ssh arm.
# The outage drops only those two ports on HOST's tailscale0, both ways
# (iptables, its own chains, removed afterwards), so control ssh stays up.
# HOST must resolve without this machine's ssh aliases (the arms use their own
# ssh config): a tailnet name, e.g. root@mochi-box.
#   cove_link_tailnet.sh HOST HOSTIP COVE_REMOTE COVE_LINK REMOTE_DIR storm [N] [DROP_S]
#   cove_link_tailnet.sh HOST HOSTIP COVE_REMOTE COVE_LINK REMOTE_DIR echo N SECS PREDICT [BURST]
# REMOTE_DIR on HOST holds bin/cove-remote, shape.sh (tools/cove_link_tailnet_shape.sh)
# and daemon.log (the daemon's log). NETEM="delay 150ms loss 2%" and RATE=1mbit
# (optional) shape the test ports, both ways, for the run (ARMS: default "ssh link").
# OUTAGE=restart: the storm's outage restarts HOST's link daemon (the systemd
# user unit DAEMON_UNIT, default cove-link-d16) instead of cutting the network;
# the holders, and so the sessions, should carry on (only the link arm).
# OUTAGE=stop: the outage stops this machine's side (SIGSTOP to the arm's
# attach, linkd and ssh processes; SIGCONT after): a stand-in for the Mac
# sleeping, flagged as such in results (the network stays up, the kernel's
# sockets still take packets).
set -eu
HOST=$1; HIP=$2; CR=$3; CL=$4; RD=$5; MODE=${6:-storm}; shift 6 || shift $#
N=${1:-40}; DROP=${2:-20}; ARGS="$*"
HERE=$(cd "$(dirname "$0")" && pwd)
W=$(mktemp -d "${TMPDIR:-/tmp}/cove-storm-tn.XXXXXX")
R="ssh -o BatchMode=yes $HOST"
# The test's HOME: short, as linkd's Unix socket path (under it) must fit in 104 bytes on macOS.
TH=$(mktemp -d /tmp/cst.XXXXXX)
cat > "$W/shape.sh" <<SH
#!/bin/sh
# shape DELAY LOSS: LOSS 100 drops the test ports on $HOST, anything else restores.
CLIENTS='(attach --session (storm|echo)-|attach --host stormhost|linkd stormhost|$W/ssh_config)'
if [ "\$3" = 100 ] && [ "${OUTAGE:-cut}" = stop ]; then
  pkill -STOP -f "\$CLIENTS"
elif [ "${OUTAGE:-cut}" = stop ]; then
  pkill -CONT -f "\$CLIENTS" || true
elif [ "\$3" = 100 ] && [ "${OUTAGE:-cut}" = restart ]; then
  $R 'systemctl --user restart ${DAEMON_UNIT:-cove-link-d16}'
elif [ "\$3" = 100 ]; then
  $R 'sudo -n sh -c "iptables -N COVESTORM_IN; iptables -N COVESTORM_OUT; iptables -A COVESTORM_IN -p udp --dport 7767 -j DROP; iptables -A COVESTORM_IN -p tcp --dport 2222 -j DROP; iptables -A COVESTORM_OUT -p udp --sport 7767 -j DROP; iptables -A COVESTORM_OUT -p tcp --sport 2222 -j DROP; iptables -I INPUT 1 -i tailscale0 -j COVESTORM_IN; iptables -I OUTPUT 1 -o tailscale0 -j COVESTORM_OUT"'
else
  $R 'sudo -n sh -c "iptables -D INPUT -i tailscale0 -j COVESTORM_IN; iptables -D OUTPUT -o tailscale0 -j COVESTORM_OUT; iptables -F COVESTORM_IN; iptables -F COVESTORM_OUT; iptables -X COVESTORM_IN; iptables -X COVESTORM_OUT" 2>/dev/null || true'
fi
SH
cleanup() {
  $R "sh $RD/shape.sh clear" || true
  # KEEP=DIR: linkd's log (COVE_LINK_DEBUG=1 for its per-second state) kept there.
  [ -n "${KEEP:-}" ] && mkdir -p "$KEEP" && cp "$TH"/.cache/cove-link/l/*.log "$KEEP"/ 2>/dev/null
  rm -rf "$TH"
  sh "$W/shape.sh" shape 0 0 || true
  pkill -f "$CR attach --session (storm|echo)-" 2>/dev/null || true
  pkill -f "$CL attach --host stormhost" 2>/dev/null || true
  pkill -f "$CL linkd stormhost" 2>/dev/null || true
  pkill -f "$CR link --remote-bin $RD/bin/cove-remote stormhost" 2>/dev/null || true
  # Bracketed patterns: they do not match this command's own shell.
  # Only this test's processes: its own cove-remote (not a live Cove's), its
  # holders, its marked session programs; never the remote shell running this.
  # The processes show REMOTE_DIR resolved (a home behind a symlink: matched
  # as given, 47 ssh-arm sessions were left on aws-dev).
  $R "[ -f $RD/storm/sshd.pid ] && kill \$(cat $RD/storm/sshd.pid); for p in \$(pgrep -f \"\$(readlink -f $RD)/bin/cove-remote serve\") \$(pgrep -f '[c]ove-link hold (storm|echo)-') \$(pgrep -f '[:] cove-storm-prog'); do [ \$p = \$\$ ] || kill -KILL \$p; done; true" || true
}
trap cleanup EXIT
trap 'exit 130' INT TERM HUP
renice -n 10 -p $$ >/dev/null 2>&1 || true

# The ssh arm: a private sshd on HOST, key login only.
RU=$($R id -un)
# This machine's tailnet address: handshakes are counted for it only.
ME=$(for t in /Applications/Tailscale.app/Contents/MacOS/Tailscale tailscale; do "$t" ip -4 2>/dev/null && break; done | head -1)   # the user the sessions run as there (root on the box)
ssh-keygen -q -t ed25519 -N '' -f "$W/userkey"
$R "rm -rf $RD/storm && mkdir -p $RD/storm && cd $RD/storm && ssh-keygen -q -t ed25519 -N '' -f hostkey && cat > authorized_keys && cat > sshd_config <<C
ListenAddress $HIP
Port 2222
HostKey $RD/storm/hostkey
AuthorizedKeysFile $RD/storm/authorized_keys
PidFile $RD/storm/sshd.pid
PasswordAuthentication no
KbdInteractiveAuthentication no
UsePAM no
StrictModes no
LogLevel VERBOSE
C
/usr/sbin/sshd -f $RD/storm/sshd_config -E $RD/storm/sshd.log" < "$W/userkey.pub"
mkdir -p "$W/bin" "$W/home" "$W/tmp"
cat > "$W/ssh_config" <<EOF2
Host stormhost
  HostName $HIP
  Port 2222
  User $RU
  IdentityFile $W/userkey
  IdentitiesOnly yes
  IdentityAgent none
  StrictHostKeyChecking no
  UserKnownHostsFile /dev/null
  LogLevel ERROR
EOF2
printf '#!/bin/sh\nexec /usr/bin/ssh -F %s "$@"\n' "$W/ssh_config" > "$W/bin/ssh"; chmod +x "$W/bin/ssh"
$R "grep -q 'new link' $RD/daemon.log" || true

run() { arm=$1; shift
  # HOME is the test's own (as in the netns run): nothing touches this machine's
  # Cove state. ssh reads its config from the passwd home, so control ssh works.
  env PATH="$W/bin:$PATH" HOME="$TH" TMPDIR="$W/tmp" TERM=xterm STORM_LOG_HOST="$HOST" STORM_CLIENT_IP="$ME" \
    STORM_REMOTE_BIN="$RD/bin/cove-remote" STORM_COVE_REMOTE="$CR" STORM_SHAPE="$W/shape.sh" STORM_DELAY=0 \
    STORM_SSHD_LOG="$RD/storm/sshd.log" STORM_DAEMON_LOG="$RD/daemon.log" \
    COVE_LINK_CARRIER_DIR="$W/carrier-$arm" "$@"; }
[ -n "${NETEM:-}" ] && $R "sh $RD/shape.sh set '$NETEM' ${RATE:-}"
echo "conditions: ${NETEM:-none} ${RATE:-}"
one_arm() { arm=$1
  if [ "$MODE" = echo ]; then drv="python3 $HERE/cove_link_echo.py $arm $ARGS"
  else drv="python3 $HERE/cove_link_storm.py $arm $N 20 $DROP 40"; fi
  if [ $arm = link ]; then
    run link env COVE_LINK_HOSTS=stormhost COVE_LINK_BIN="$CL" COVE_LINK_ADDR="$HIP" COVE_LINK_PORT=7767 $drv
  else
    run ssh $drv
  fi
  pkill -f "$CR attach --session storm-$arm" 2>/dev/null || true
}
# PARALLEL=1: both arms at once (their sessions typing at the same instants, the
# outage cutting both together), so drift in the path between one arm's run and
# the other's does not enter the comparison. Each arm's JSON line is printed whole.
if [ "${PARALLEL:-}" = 1 ]; then
  for arm in ${ARMS:-ssh link}; do one_arm $arm > "$W/arm-$arm.out" 2>&1 & done
  wait
  for arm in ${ARMS:-ssh link}; do cat "$W/arm-$arm.out"; done
else
  for arm in ${ARMS:-ssh link}; do one_arm $arm; sleep 3; done
fi
echo "logs: $W"
