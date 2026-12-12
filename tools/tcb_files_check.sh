#!/bin/sh
# The trusted files `docs/TCB.md` lists are the files that are there.
#
#   tools/tcb_files_check.sh
#
# `docs/TCB.md` opens with one list, in a ```tcb-files block: every file that
# ships unverified. Two ways for that list to go quietly wrong, two checks:
#
#  1. An entry that names nothing -- a file renamed or removed, and the list
#     left behind. Every entry must name a regular file, or a directory with at
#     least one file under it if it ends in `/`.
#  2. Trusted code that the list does not name -- the worse direction, because
#     the document then reads as a complete account of what is trusted when it
#     is not. Every C file in the project, and every Lean module in
#     `lean_lib CoveLinkIO` (`spec/lakefile.lean`), must be covered by an entry.
#
# Lean modules in `Mochi.Link.*` are not checked for: they are the proofs.
#
# Exit 0 when nothing printed, 1 when something did.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd -P)
doc=$root/docs/TCB.md
[ -f "$doc" ] || { echo "tcb_files_check: no $doc" >&2; exit 2; }
bad=0

entries=$(awk '/^```tcb-files$/{f=1;next} /^```$/{f=0} f' "$doc")
[ -n "$entries" ] || { echo "tcb_files_check: no tcb-files block in docs/TCB.md"; exit 1; }

# 1. every entry names something
for e in $entries; do
  case $e in
    */)
      if [ ! -d "$root/$e" ] || [ -z "$(find "$root/$e" -type f -print -quit)" ]; then
        echo "names nothing: $e"; bad=1
      fi ;;
    *)
      [ -f "$root/$e" ] || { echo "names nothing: $e"; bad=1; } ;;
  esac
done

# 2. every trusted file is named by an entry
covered() {
  for e in $entries; do
    case $e in
      */) case "$1" in "$e"*) return 0 ;; esac ;;
      *) [ "$1" = "$e" ] && return 0 ;;
    esac
  done
  return 1
}
io_roots=$(sed -n '/^lean_lib CoveLinkIO/,/^$/p' "$root/spec/lakefile.lean" \
  | sed -n 's/.*roots := #\[\(.*\)\].*/\1/p' | tr ',' '\n' \
  | sed 's/[ `]//g; s/^CoveLink\.//; /^$/d')
for m in $io_roots; do
  f="spec/CoveLink/$m.lean"
  [ -f "$root/$f" ] || continue
  covered "$f" || { echo "trusted but not in the list: $f"; bad=1; }
done
for f in $(cd "$root" && find spec/c vendor -name '*.c' | sort); do
  covered "$f" || { echo "trusted but not in the list: $f"; bad=1; }
done

if [ "$bad" = 0 ]; then
  echo "tcb_files_check: $(echo "$entries" | wc -l | tr -d ' ') entries, all present, and nothing trusted is missing"
fi
exit "$bad"
