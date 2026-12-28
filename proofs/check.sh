set -eu
cd "$(dirname "$0")"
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
for mod in FiniteCredit ProfileRecovery FiniteSwitch HiddenPolicy SignedPrice ManyRecords DimensionFree Agreement Logged Sweep Budget Loss Decision Smooth SmoothTransfer Stratification SmoothBudget Access; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide|axiom|unsafe)([^[:alnum:]_]|$)' "$mod.lean"; then
    echo 'Unexpected trust directive in the submitted source.' >&2
    exit 1
  fi
  if ! "$lean_bin" -j1 -DwarningAsError=true -o "$out/$mod.olean" "$mod.lean" > "$out/audit.log" 2>&1; then
    cat "$out/audit.log" >&2
    exit 1
  fi
  cat "$out/audit.log"
  audit_count=$(grep -c '^#print axioms ' "$mod.lean")
  accepted=$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/audit.log" || true)
  if [ "$audit_count" -eq 0 ] || [ "$accepted" -ne "$audit_count" ]; then
    echo 'A theorem has an unexpected trust dependency.' >&2
    exit 1
  fi
  "$tools/leanchecker" -v "$mod"
done
if [ "${FRESH:-0}" = 1 ]; then
  set -- $(awk '/^#print axioms / {print $3}' FiniteCredit.lean ProfileRecovery.lean FiniteSwitch.lean HiddenPolicy.lean SignedPrice.lean ManyRecords.lean DimensionFree.lean Agreement.lean Logged.lean Sweep.lean Budget.lean Loss.lean Decision.lean Smooth.lean SmoothTransfer.lean Stratification.lean SmoothBudget.lean Access.lean)
  "$tools/leanexport" Access -- "$@" > "$out/checked.export"
  "$tools/leanchecker" --from-export "$out/checked.export"
fi
