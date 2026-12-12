#!/bin/sh
# L3's acceptance matrix, link vs ssh over the real tailnet (D16): this
# machine is the client, HOST the second tailnet node (see cove_link_tailnet.sh
# for what HOST runs). One JSON line per run, to stdout and to OUT.
#   cove_link_matrix.sh HOST HOSTIP COVE_REMOTE COVE_LINK REMOTE_DIR OUT [PARTS]
# PARTS (default "latency rate"; "latency400" for the 400 ms rows only):
#   latency  150 and 400 ms each way x 0/2/5% loss: keystroke echo with
#            prediction off and forced on (1 session, 30 s), and recovery
#            after a 20 s outage (10 sessions)
#   rate     256 kbit/s and 1 Mbit/s: typing in other sessions while one
#            session prints 5 MB (as base64)
set -eu
HOST=$1; HIP=$2; CR=$3; CL=$4; RD=$5; OUT=$6; PARTS=${7:-latency rate}
HERE=$(cd "$(dirname "$0")" && pwd)
T="$HERE/cove_link_tailnet.sh"
run() { # label env... -- args...
  label=$1; shift
  r=$("$@" 2>/dev/null | grep '^{' || true)
  echo "$r" | while read -r l; do [ -n "$l" ] && printf '{"case": "%s", "r": %s}\n' "$label" "$l" | tee -a "$OUT"; done
}
for part in $PARTS; do
  case $part in
  latency|latency400)
    ds="150 400"; [ $part = latency400 ] && ds=400
    for d in $ds; do for loss in 0 2 5; do
      ne="delay ${d}ms loss ${loss}%"
      [ "$loss" = 0 ] && ne="delay ${d}ms"
      for pr in off force; do
        run "echo d=$d loss=$loss predict=$pr" env NETEM="$ne" sh "$T" "$HOST" "$HIP" "$CR" "$CL" "$RD" echo 1 30 $pr
      done
      run "recovery d=$d loss=$loss" env NETEM="$ne" sh "$T" "$HOST" "$HIP" "$CR" "$CL" "$RD" storm 10 20
    done; done ;;
  rate)
    for rate in 256kbit 1mbit; do
      # 5 MB as base64 is 6.7 MB: about 210 s at 256 kbit/s, 55 s at 1 Mbit/s at
      # best; the windows leave room for a slower sender to finish.
      secs=200; [ $rate = 256kbit ] && secs=600
      run "rate=$rate burst=5MB" env NETEM="delay 10ms" RATE=$rate sh "$T" "$HOST" "$HIP" "$CR" "$CL" "$RD" echo 4 $secs off 5000000 8
    done ;;
  esac
done
