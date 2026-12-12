#!/bin/sh
# Who the host daemon admits (`mosshi allowed IP`, the daemon's own check):
# an allowlist of one user and one tagged node, against a stand-in `tailscale`
# (tests only, COVE_LINK_TEST=1) answering `whois` for made-up peers like the
# real tailnet's: the user's own untagged nodes, her tagged node, another
# user's nodes, other tagged nodes, look-alike names, an unknown address.
set -eu
BIN=${COVE_LINK_BIN:-$(cd "$(dirname "$0")/.." && pwd)/spec/.lake/build/bin/mosshi}
T=$(mktemp -d "${TMPDIR:-/tmp}/cove-allow-test.XXXXXX")
trap 'rm -rf "$T"' EXIT
mkdir -p "$T/home/.config/mosshi" "$T/home/.config/cove-link"
printf 'user owner@example.com\nnode owners-air\n' > "$T/home/.config/mosshi/allow"
# the pre-rename file, which must be ignored while ~/.config/mosshi/allow exists
printf 'user other@example.com\n' > "$T/home/.config/cove-link/allow"
cat > "$T/tailscale" <<'TS'
#!/bin/sh
w() { printf '{"Node":{"ComputedName":"%s","Name":"%s.tailnet.ts.net.","Tags":%s},"UserProfile":{"LoginName":"%s"}}\n' "$1" "$1" "$2" "$3"; }
[ "$1" = whois ] || exit 1
case "$3" in
  100.0.0.1) w owners-mbp null owner@example.com ;;
  100.0.0.2) w owners-air '["tag:client"]' tagged-devices ;;
  100.0.0.3) w others-mbp null other@example.com ;;
  100.0.0.4) w others-tagged-mac '["tag:client"]' tagged-devices ;;
  100.0.0.5) w owners-air-2 '["tag:client"]' tagged-devices ;;
  100.0.0.6) w owners-phone '["tag:server"]' owner@example.com ;;
  100.0.0.7) w owners-air.evil null other@example.com ;;
  *) echo "no such peer" >&2; exit 1 ;;
esac
TS
chmod +x "$T/tailscale"
chk() { want=$1 ip=$2 what=$3
  got=$(HOME="$T/home" COVE_LINK_TEST=1 COVE_LINK_TAILSCALE="$T/tailscale" "$BIN" allowed "$ip" | cut -d' ' -f1) || true
  [ "$got" = "$want" ] || { echo "FAIL $what: $got, wanted $want"; exit 1; }
  echo "ok   $what: $got"; }
chk allowed 100.0.0.1 "the user's own untagged node"
chk allowed 100.0.0.2 "the user's tagged node, listed by name"
chk refused 100.0.0.3 "another user's node (and the old file, which allows it, is not read)"
chk refused 100.0.0.4 "another tagged node"
chk refused 100.0.0.5 "a tagged node whose name only starts like the listed one"
chk refused 100.0.0.6 "the user's login on a tagged node not listed"
chk refused 100.0.0.7 "another user's node named like the listed one plus a suffix"
chk refused 100.0.0.9 "an address tailscale does not know"
# Without the stand-in the switch is ignored outside tests:
got=$(HOME="$T/home" COVE_LINK_TAILSCALE="$T/tailscale" "$BIN" allowed 100.0.0.1 | cut -d' ' -f1) || true
[ "$got" = refused ] || { echo "FAIL the stand-in was used outside tests"; exit 1; }
echo "ok   the stand-in is ignored without COVE_LINK_TEST=1"
# Only the pre-rename file: it is read (an install from before the rename keeps its allowlist)
rm "$T/home/.config/mosshi/allow"
chk allowed 100.0.0.3 "~/.config/cove-link/allow read when ~/.config/mosshi/allow is absent"
chk refused 100.0.0.1 "...and only it"
# The shipped example (tools/mosshi/allow.example), with the stand-in's names put in: its
# one user and one device are admitted, nobody else
EX=$(cd "$(dirname "$0")" && pwd)/mosshi/allow.example
sed -e 's/you@example.com/owner@example.com/' -e 's/your-laptop/owners-air/' "$EX" > "$T/home/.config/mosshi/allow"
chk allowed 100.0.0.1 "allow.example: its user"
chk allowed 100.0.0.2 "allow.example: its device"
chk refused 100.0.0.3 "allow.example: anyone else"
echo "mosshi allow: all checks passed"
