#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
logs="$root/verification"
export PATH="$HOME/.elan/bin:$PATH"
cd "${CDV_LEAN_ENV:-$root}"
mathlib_commit=db584cd6d46c92f209a44c0f1c829460d327499d

# Reuse the Mathlib environment from the Hadwiger replay when supplied.
if [ ! -f lake-manifest.json ]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
fi
if [ "$(git -C .lake/packages/mathlib rev-parse HEAD)" != "$mathlib_commit" ] ||
    ! git -C .lake/packages/mathlib diff --quiet HEAD; then
  echo "Expected an unmodified Mathlib checkout of $mathlib_commit." >&2
  exit 1
fi
mkdir -p "$logs" .lake/build/lib/lean
lake env lean --version | tee "$logs/lean-version.txt"
case "$(cat "$logs/lean-version.txt")" in
  'Lean (version 4.33.0,'*) ;;
  *) echo 'Expected Lean 4.33.0.' >&2; exit 1 ;;
esac

mathlib_modules=()
while IFS= read -r module; do
  mathlib_modules+=("+$module")
done < <(sed -n 's/^import \(Mathlib\.[^ ]*\)$/\1/p' "$root"/lean/*.lean | sort -u)
if ! lake --no-cache --no-build build "${mathlib_modules[@]}" > "$logs/mathlib.log" 2>&1; then
  if ! lake exe cache get "${mathlib_modules[@]#+}" >> "$logs/mathlib.log" 2>&1; then
    lake --no-cache build "${mathlib_modules[@]}" 2>&1 | tee -a "$logs/mathlib.log"
  fi
fi

modules=(ColinDeVerdiereMatrix ColinDeVerdiereGraphs ColinDeVerdiereStress ColinDeVerdiere)
for module in "${modules[@]}"; do
  lake env lean -DwarningAsError=true --root="$root/lean" \
    -o ".lake/build/lib/lean/$module.olean" "$root/lean/$module.lean" \
    2>&1 | tee "$logs/$module.log"
done
python3 "$logs/check_axioms.py" | tee "$logs/axiom-audit.log"
(
  lake env leanchecker -v "${modules[@]}" &&
  echo 'PASS: Kernel replay completed for all four modules.'
) 2>&1 | tee "$logs/kernel-replay.log"
echo 'PASS: The three conditional disproofs passed the axiom audit and kernel replay.'
