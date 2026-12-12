#!/bin/sh
# Does the README name things that exist, and commands the program accepts?
#
#   tools/readme_check.sh
#
# The rule this exists for: never publish a command that does not work. Reading
# the README and trying its commands is how that is checked on the day someone
# remembers to; this checks the mechanical part of it on demand, and keeps
# working after a rename because it reads the program's name out of
# spec/lakefile.lean rather than knowing it.
#
# What it checks, in the README's Setup and Building sections:
#
#  1. every image the README shows is a file that is here;
#  2. every path named in a command is a file or directory that is here;
#  3. every `lake exe TARGET` names a target the lakefile has;
#  4. every subcommand and every --option handed to the program is one the
#     program advertises in its own top-level usage (skipped, loudly, if it is
#     not built). A hit means one of the two is wrong, and it is not always the
#     README: it caught mosshi advertising only the old `attach` forms after the
#     positional form was implemented;
#  5. the versions in the Requirements table are the versions actually pinned,
#     in spec/lean-toolchain and in the client's go.mod. A README that asks for
#     an older Go than go.mod accepts is a README whose build instructions fail.
#
# What it does not check: whether the Setup commands work. They need a tailnet,
# a second machine and a daemon running on it. tools/README.md says which
# suites run unaided, and those are the ones to run.
#
# Exit 0 when nothing printed but the last line, 1 when something did, 2 if it
# could not check at all.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd -P)
cd "$root"
[ -f README.md ] || { echo "readme_check: no README.md here" >&2; exit 2; }
[ -f spec/lakefile.lean ] || { echo "readme_check: no spec/lakefile.lean here" >&2; exit 2; }

work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
probs=$work/problems; : > "$probs"
say() { echo "$*" >> "$probs"; }

# The program: the lakefile's lean_exe targets, minus the shim test.
sed -n 's/^lean_exe  *«\{0,1\}\([A-Za-z0-9_-]*\)»\{0,1\}.*/\1/p' spec/lakefile.lean > "$work/targets"
exe=$(grep -v '^linkshim_test$' "$work/targets" | head -1 || true)
[ -n "$exe" ] || { echo "readme_check: spec/lakefile.lean has no program target" >&2; exit 2; }
bin=spec/.lake/build/bin/$exe
usage=""
if [ -x "$bin" ]; then usage=$("$bin" 2>&1 || true); fi

# 1. the images
grep -o 'src="[^"]*"' README.md | sed 's/src="//;s/"//' > "$work/imgs" || true
while IFS= read -r p; do
  [ -n "$p" ] || continue
  case $p in http*) continue ;; esac
  [ -f "$p" ] || say "shows an image that is not here: $p"
done < "$work/imgs"

# 2-4. the Setup and Building commands
awk '
  /^## / { want = ($0 ~ /Setup/ || $0 ~ /Building/) ? 1 : 0 }
  want && /^```/ { infence = !infence; next }
  want && infence { print }
' README.md > "$work/cmds"

# `cd` inside a block moves where later commands in that block resolve, so this
# tracks it rather than resolving everything from the root. Redirected, not
# piped: a pipe would run the loop in a subshell and throw the findings away.
cwd=.
while IFS= read -r line; do
  [ -n "$line" ] || continue
  # shellcheck disable=SC2086
  set -- $line
  case $1 in
    cd)
      for d in $2; do :; done
      if [ -d "$cwd/$2" ]; then cwd=$cwd/$2
      elif [ -d "$2" ]; then cwd=$2
      else say "says \`cd $2\`, which is not a directory"; fi ;;
    sh | bash | python3 | python)
      p=${2:-}
      [ -n "$p" ] || continue
      if [ ! -f "$cwd/$p" ] && [ ! -f "$p" ]; then say "runs a file that is not here: $p"; fi ;;
    lake)
      if [ "${2:-}" = exe ]; then
        grep -qx "${3:-}" "$work/targets" ||
          say "runs \`lake exe ${3:-}\`, which spec/lakefile.lean has no target for"
      fi ;;
    go)
      [ -f "$cwd/go.mod" ] || say "runs \`$line\` where there is no go.mod ($cwd)" ;;
    "$exe")
      if [ -z "$usage" ]; then
        say "note: $bin is not built, so \`$line\` was not checked against its usage (run lake build first)"
      else
        sub=${2:-}
        case $sub in -*) sub="" ;; esac
        if [ -n "$sub" ]; then
          printf '%s' "$usage" | grep -q -- "$sub" ||
            say "runs \`$exe $sub\`, which $exe's usage does not advertise"
        fi
        for a in "$@"; do
          case $a in
            --*) printf '%s' "$usage" | grep -q -- "$a" ||
                   say "passes \`$a\` to $exe, which its usage does not advertise (so either the README or the usage is out of date)" ;;
          esac
        done
      fi ;;
  esac
done < "$work/cmds"

# 5. the Requirements table against what is pinned
want_lean=$(sed 's#.*/lean4:##' spec/lean-toolchain)
grep -q "$want_lean" README.md ||
  say "does not name the pinned Lean version ($want_lean, spec/lean-toolchain)"
want_go=$(sed -n 's/^go  *//p' go/*/go.mod 2>/dev/null | head -1 || true)
readme_go=$(sed -n 's/^| *Go *| *\([0-9][0-9.]*\).*/\1/p' README.md | head -1 || true)
if [ -n "$want_go" ] && [ -n "$readme_go" ] && [ "$readme_go" != "$want_go" ]; then
  say "asks for Go $readme_go; go.mod requires $want_go, and an older Go refuses the module outright"
fi

if [ -s "$probs" ]; then
  sed 's/^/README /' "$probs"
  exit 1
fi
echo "readme_check: the README's images, paths, commands and pinned versions all check out"
