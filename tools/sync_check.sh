#!/bin/sh
# What mosshi took from Mochi, and whether what must still match still matches.
#
#   tools/sync_check.sh              the guarded copies still have their bytes
#   tools/sync_check.sh MOCHI_WS     also: compare them against a Mochi workspace
#
# MOCHI_WS is a checkout of Mochi's main, from
#   mochi workspace new <you> --base head --remote https://mochi.kirancodes.me
# which leaves it in ws/<you>.
#
# docs/copied-from-mochi.tsv is the record, one line per file, with a GUARD
# column (see the header there):
#
#   keep     vendored from Mochi and not mosshi's to diverge. Checked here; any
#            drift is a failure.
#   origin   came from Mochi at change 617 and is mosshi's own since the cutover
#            (docs/provenance.md). Not checked: editing it is the normal thing
#            to do, and before the cutover this script reported all 43 files,
#            which after the rename meant 25 failures that were all expected --
#            a check whose output you have to ignore is worse than no check.
#
# Exit 0 when nothing printed, 1 when something did, 2 on a usage problem.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd -P)
man=$root/docs/copied-from-mochi.tsv
ws=${1:-}
[ -f "$man" ] || { echo "sync_check.sh: no manifest at $man" >&2; exit 2; }
if [ -n "$ws" ]; then
  [ -d "$ws" ] || { echo "sync_check.sh: no such directory: $ws" >&2; exit 2; }
  ws=$(cd "$ws" && pwd -P)
fi
bad=0
kept=0
noted=0
while IFS='	' read -r here there want guard; do
  case $here in \#* | '') continue ;; esac
  if [ "${guard:-origin}" != keep ]; then noted=$((noted + 1)); continue; fi
  kept=$((kept + 1))
  if [ ! -f "$root/$here" ]; then
    echo "gone: $here (vendored from Mochi $there)"; bad=1; continue
  fi
  got=$(sha256sum "$root/$here" | cut -d' ' -f1)
  if [ "$got" != "$want" ]; then
    echo "edited here, but vendored: $here (manifest $want, now $got)"; bad=1
  fi
  [ -n "$ws" ] || continue
  if [ ! -f "$ws/$there" ]; then
    echo "gone in Mochi: $there (mosshi vendors it as $here)"; bad=1; continue
  fi
  up=$(sha256sum "$ws/$there" | cut -d' ' -f1)
  if [ "$up" != "$want" ]; then
    echo "moved in Mochi: $there -> $here"
    diff -u "$root/$here" "$ws/$there" | sed 's/^/    /' || true
    bad=1
  fi
done < "$man"
if [ "$bad" = 0 ]; then
  if [ -n "$ws" ]; then
    echo "sync_check: $kept vendored file(s) as copied and as Mochi has them; $noted more recorded as mosshi's own"
  else
    echo "sync_check: $kept vendored file(s) as copied; $noted more recorded as mosshi's own"
  fi
fi
exit "$bad"
