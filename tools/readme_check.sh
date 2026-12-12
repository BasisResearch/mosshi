#!/bin/sh
# Does the README name things that exist, and commands that work?
#
#   tools/readme_check.sh
#
# The rule this exists for: never publish a command that does not work. Trying
# the README's commands by hand is how that gets checked on the day someone
# remembers to; this checks the mechanical part on demand, and keeps working
# after a rename because it reads the program's name out of spec/lakefile.lean
# rather than knowing it.
#
# In the README's Setup and Building sections it checks:
#
#  1. every image the README shows is a file that is here;
#  2. every path named in a command is a file or directory that is here,
#     `cp` sources included;
#  3. every `lake exe TARGET` names a target the lakefile has;
#  4. every script is given at least as many arguments as its own `usage:` line
#     says it needs. This is the one that matters most: the Setup section used
#     to say `sh go/cove-remote/install-linux.sh` with no arguments, for a
#     script whose first line is `host=${1:?usage: ...}`, and "the file exists"
#     is happy with that;
#  5. every subcommand and every --option handed to the program is one the
#     program advertises in its own top-level usage (skipped, loudly, if it is
#     not built). A hit means one of the two is wrong and it is not always the
#     README: this caught mosshi advertising only the old `attach` forms after
#     the positional form was implemented;
#  6. the versions in the Requirements table are the versions actually pinned,
#     in spec/lean-toolchain and in the client's go.mod. A README asking for an
#     older Go than go.mod accepts is a README whose build instructions fail.
#
# What it does not check: whether the Setup commands do their job. They need a
# tailnet, a second machine and a daemon on it. tools/README.md says which
# suites run unaided; those are the ones to run.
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

# How many arguments does a script say it needs? Its own usage line, counting
# the words after its name that are neither optional ([...]) nor options (-...).
needs() {
  f=$1; base=${f##*/}
  sed -n "s/.*[Uu]sage: *$base //p" "$f" 2>/dev/null | head -1 > "$work/u" || true
  [ -s "$work/u" ] || { echo 0; return; }
  n=0
  for w in $(cat "$work/u"); do
    case $w in
      \[*) break ;;
      -*) ;;
      *) n=$((n + 1)) ;;
    esac
  done
  echo "$n"
}

# 1. the images
grep -o 'src="[^"]*"' README.md | sed 's/src="//;s/"//' > "$work/imgs" || true
while IFS= read -r p; do
  [ -n "$p" ] || continue
  case $p in http*) continue ;; esac
  [ -f "$p" ] || say "shows an image that is not here: $p"
done < "$work/imgs"

# 2-5. the Setup and Building commands. `&&` and `;` chains are split, so each
# command in a line is checked rather than only the first.
awk '
  /^## / { want = ($0 ~ /Setup/ || $0 ~ /Building/) ? 1 : 0 }
  want && /^```/ { infence = !infence; next }
  want && infence { print }
' README.md | sed 's/ *&& */\n/g; s/ *; */\n/g' > "$work/cmds"

cwd=.
while IFS= read -r line; do
  [ -n "$line" ] || continue
  case $line in \#*) continue ;; esac
  # shellcheck disable=SC2086
  set -- $line
  case $1 in
    cd)
      if [ -d "$cwd/$2" ]; then cwd=$cwd/$2
      elif [ -d "$2" ]; then cwd=$2
      else say "says \`cd $2\`, which is not a directory"; fi ;;
    cp | mv)
      src=${2:-}
      [ -n "$src" ] || continue
      if [ ! -e "$cwd/$src" ] && [ ! -e "$src" ]; then
        say "copies a file that is not here: $src"
      fi ;;
    sh | bash | python3 | python)
      p=${2:-}
      [ -n "$p" ] || continue
      found=""
      [ -f "$cwd/$p" ] && found=$cwd/$p
      [ -z "$found" ] && [ -f "$p" ] && found=$p
      if [ -z "$found" ]; then
        say "runs a file that is not here: $p"
      else
        want=$(needs "$found")
        shift 2
        if [ "$want" -gt "$#" ]; then
          say "runs \`$p\` with $# argument(s); its own usage line needs $want"
        fi
      fi ;;
    lake)
      if [ "${2:-}" = exe ]; then
        grep -qx "${3:-}" "$work/targets" ||
          say "runs \`lake exe ${3:-}\`, which spec/lakefile.lean has no target for"
      fi ;;
    go)
      [ -f "$cwd/go.mod" ] || say "runs \`$line\` where there is no go.mod ($cwd)" ;;
    "$exe")
      if [ -z "$usage" ]; then
        say "note: $bin is not built, so \`$line\` was not checked against its usage (lake build first)"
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

# 6. the Requirements table against what is pinned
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
