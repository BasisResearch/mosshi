#!/bin/sh
# What mosshi copied from Mochi, and whether it has moved since.
#
#   tools/sync_check.sh              every copy still has the bytes it was copied with
#   tools/sync_check.sh MOCHI_WS     also: compare each one against a Mochi workspace
#
# MOCHI_WS is a checkout of Mochi's main, from
#   mochi workspace new <you> --base head --remote https://mochi.kirancodes.me
# which leaves it in ws/<you>.
#
# mosshi started as part of Mochi (docs/provenance.md). Most of its files were
# copied from there as they stood at one recorded change, and the manifest
# docs/copied-from-mochi.tsv is the record: one line per file, with the path it
# came from and the SHA-256 it came with. Two questions, two answers:
#
#  1. "Is mosshi's copy still the copy?" An edit here is not wrong -- after the
#     cutover mosshi owns these files -- but it should be a deliberate change
#     with its own change in mosshi's store, not a surprise. Run with no
#     argument and every line that prints is a file that no longer matches the
#     manifest.
#  2. "Has Mochi's version moved?" Before the cutover, Mochi's is still the one
#     that matters. Pass a workspace and every line that prints is a file to
#     bring over.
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
# The manifest's columns: mosshi path, Mochi path, the SHA-256 at the copy.
while IFS='	' read -r here there want; do
  case $here in \#* | '') continue ;; esac
  if [ ! -f "$root/$here" ]; then
    echo "gone: $here (copied from Mochi $there)"; bad=1; continue
  fi
  got=$(sha256sum "$root/$here" | cut -d' ' -f1)
  if [ "$got" != "$want" ]; then
    echo "edited here: $here (manifest $want, now $got)"; bad=1
  fi
  [ -n "$ws" ] || continue
  if [ ! -f "$ws/$there" ]; then
    echo "gone in Mochi: $there (mosshi has it as $here)"; bad=1; continue
  fi
  up=$(sha256sum "$ws/$there" | cut -d' ' -f1)
  if [ "$up" != "$want" ]; then
    echo "moved in Mochi: $there -> $here"
    diff -u "$root/$here" "$ws/$there" | sed 's/^/    /' || true
    bad=1
  fi
done < "$man"
if [ "$bad" = 0 ]; then
  n=$(grep -cv '^#' "$man" || true)
  if [ -n "$ws" ]; then echo "sync_check: $n files, all as copied and as Mochi has them"
  else echo "sync_check: $n files, all as copied"; fi
fi
exit "$bad"
