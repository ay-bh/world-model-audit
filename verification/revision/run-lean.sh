set -eu
cd "$(dirname "$0")/../../proofs"
mathlib_root=${MATHLIB_ROOT:-"$PWD/vendor"}
out=${CHECK_DIR:-"$PWD/.check"}
lean_bin=${LEAN:-lean}
case "$("$lean_bin" --short-version)" in
  4.37.1*) ;;
  *) echo 'The pinned toolchain is Lean 4.37.1.' >&2; exit 1 ;;
esac
if [ ! -f "$mathlib_root/.lake/build/lib/lean/Mathlib/Topology/Sion.olean" ]; then
  echo 'Set MATHLIB_ROOT to the prepared mathlib v4.37.1 checkout.' >&2
  exit 1
fi
mkdir -p "$out"
lean_modules="$out:$mathlib_root/.lake/build/lib/lean"
packages="${MATHLIB_PACKAGES:-$mathlib_root/.lake/packages}"
if [ ! -d "$packages" ] && [ -d "$mathlib_root/../batteries" ]; then
  packages="$mathlib_root/.."
fi
for dir in "$packages"/*/.lake/build/lib/lean; do
  if [ -d "$dir" ]; then lean_modules="$lean_modules:$dir"; fi
done
export LEAN_PATH="$lean_modules"
export LEAN_NUM_THREADS=1
tools="$("$lean_bin" --print-prefix)/bin"
"$lean_bin" --version
if [ ! -f "$out/Budget.olean" ]; then
  echo 'First run sh proofs/check.sh with the same environment.' >&2
  exit 1
fi
cd ../verification/revision
"$tools/lean" -j1 -DwarningAsError=true -o "$out/Revision.olean" Revision.lean
"$tools/leanchecker" -v Revision
set -- $(awk '/^#print axioms / {print "Revision."$3}' Revision.lean)
"$tools/leanexport" Revision -- "$@" > "$out/Revision.export"
"$tools/leanchecker" --from-export "$out/Revision.export"
