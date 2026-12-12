#!/bin/sh
# Storm test, link vs ssh, between the two namespaces of tools/cove_link_netns.sh
# (run as root on a Linux test machine; nothing leaves it):
#   cove_link_storm.sh COVE_REMOTE COVE_LINK [N] [DROP_S] [DELAY_MS]
# For each arm (ssh: today's cove-remote over a private sshd in the host
# namespace; link: the same cove-remote with COVE_LINK_HOSTS, so it execs
# mosshi attach), N sessions (default 40) run 20 s, the network is
# blackholed (netem 100% loss both ways) for DROP_S (default 20) and restored,
# and they run 40 s more. Prints one JSON line per arm (tools/cove_link_storm.py),
# with the handshakes (sshd's accepted logins, or the link daemon's new links)
# before the outage and after it.
set -eu
# A fleet job (board C31-R3): low priority in fleet.slice through `fleet-run`
# (or, where that is not installed, an equivalent scope: CPU weight 20, nice 10,
# 8 GB), so a test never crowds out production. When the run ends, however it
# ends, the scope is stopped, which kills anything of it still left.
if [ "$(uname)" = Linux ] && [ -z "${COVE_STORM_SCOPED:-}" ] && [ "$(id -u)" = 0 ] && command -v systemd-run >/dev/null; then
  u=storm-$$
  trap 'systemctl stop "fleet-$u.scope" 2>/dev/null || true' EXIT INT TERM
  rc=0
  if command -v fleet-run >/dev/null; then
    env COVE_STORM_SCOPED=1 fleet-run --name "$u" sh "$0" "$@" || rc=$?
  else
    env COVE_STORM_SCOPED=1 systemd-run --quiet --collect --scope --unit="fleet-$u" -p CPUWeight=20 -p MemoryMax=8G nice -n 10 sh "$0" "$@" || rc=$?
  fi
  exit $rc
fi
renice -n 10 -p $$ >/dev/null 2>&1 || true
CR=$(readlink -f "$1"); CL=$(readlink -f "$2"); N=${3:-40}; DROP=${4:-20}; DELAY=${5:-10}
HERE=$(cd "$(dirname "$0")" && pwd)
NS="$HERE/cove_link_netns.sh"
W=$(mktemp -d /tmp/cove-storm.XXXXXX)
sh "$NS" up "$DELAY" 0 >/dev/null
cleanup() {
  [ -f "$W/sshd.pid" ] && kill "$(cat "$W/sshd.pid")" 2>/dev/null || true
  pkill -f "$CL daemon --bind 10.77.0.1 --port 7767" 2>/dev/null || true
  pkill -f "$CR attach --session storm-" 2>/dev/null || true
  pkill -f "$CL attach --host stormhost" 2>/dev/null || true
  pkill -f "$CL linkd stormhost" 2>/dev/null || true
  pkill -f "$CR link stormhost" 2>/dev/null || true
  pkill -f "$CR serve" 2>/dev/null || true
  pkill -f "$CL hold storm-" 2>/dev/null || true
  # Session programs (marked; the bracket keeps this from matching itself).
  pkill -KILL -f "[:] cove-storm-prog" 2>/dev/null || true
  sh "$NS" shape "$DELAY" 0 >/dev/null 2>&1 || true
}
trap cleanup EXIT
trap 'exit 130' INT TERM HUP

# The ssh side: a private sshd in the host namespace, key login only.
ssh-keygen -q -t ed25519 -N '' -f "$W/hostkey"
ssh-keygen -q -t ed25519 -N '' -f "$W/userkey"
cp "$W/userkey.pub" "$W/authorized_keys"
cat > "$W/sshd_config" <<EOF
ListenAddress 10.77.0.1
Port 2222
HostKey $W/hostkey
AuthorizedKeysFile $W/authorized_keys
PidFile $W/sshd.pid
PermitRootLogin prohibit-password
PasswordAuthentication no
KbdInteractiveAuthentication no
UsePAM no
StrictModes no
LogLevel VERBOSE
EOF
mkdir -p /run/sshd "$W/bin" "$W/home" "$W/tmp"
ip netns exec covehost /usr/sbin/sshd -f "$W/sshd_config" -E "$W/sshd.log"
cat > "$W/ssh_config" <<EOF
Host stormhost
  HostName 10.77.0.1
  Port 2222
  User root
  IdentityFile $W/userkey
  StrictHostKeyChecking no
  UserKnownHostsFile /dev/null
  LogLevel ERROR
EOF
printf '#!/bin/sh\nexec /usr/bin/ssh -F %s "$@"\n' "$W/ssh_config" > "$W/bin/ssh"
chmod +x "$W/bin/ssh"

# The link side: the daemon in the host namespace.
ip netns exec covehost env COVE_LINK_DIR="$W/link" COVE_LINK_TEST=1 COVE_LINK_TRACE="${COVE_LINK_TRACE:-}" "$CL" daemon --bind 10.77.0.1 --port 7767 --allow-any \
  > "$W/daemon.log" 2>&1 &
sleep 1

run() { # arm command...
  arm=$1; shift
  ip netns exec coveclient env PATH="$W/bin:$PATH" HOME="$W/home" TMPDIR="$W/tmp" TERM=xterm \
    COVE_REMOTE_BIN="$CR" STORM_REMOTE_BIN="$CR" STORM_COVE_REMOTE="$CR" STORM_SHAPE="$NS" STORM_DELAY="$DELAY" \
    STORM_SSHD_LOG="$W/sshd.log" STORM_DAEMON_LOG="$W/daemon.log" \
    COVE_LINK_DIR="$W/link" COVE_LINK_CARRIER_DIR="$W/carrier-$arm" "$@"
}
for arm in ${ARMS:-ssh link}; do
  # ECHO_ARGS="N SECS PREDICT [BURST]": the keystroke echo test (cove_link_echo.py) instead.
  if [ -n "${ECHO_ARGS:-}" ]; then drv="python3 $HERE/cove_link_echo.py $arm $ECHO_ARGS"
  else drv="python3 $HERE/cove_link_storm.py $arm $N 20 $DROP 40"; fi
  if [ $arm = link ]; then
    out=$(run link env COVE_LINK_HOSTS=stormhost COVE_LINK_BIN="$CL" COVE_LINK_ADDR=10.77.0.1 COVE_LINK_PORT=7767 $drv)
  else
    out=$(run ssh $drv)
  fi
  echo "$out"
  # Let the arm's processes go before the next.
  pkill -f "$CR attach --session storm-$arm" 2>/dev/null || true
  sleep 3
done
echo "logs: $W"
