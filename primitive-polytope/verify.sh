#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
log="$root/verification"
modules=(PrimitivePolytope PrimitiveGeometry)
cd "${RESEARCH_LEAN_ENV:-$root}"

if [ ! -f lake-manifest.json ]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
fi
mathlib_commit=db584cd6d46c92f209a44c0f1c829460d327499d
if [ "$(git -C .lake/packages/mathlib rev-parse HEAD)" != "$mathlib_commit" ] ||
   ! git -C .lake/packages/mathlib diff --quiet HEAD; then
  echo "Expected an unmodified Mathlib checkout of $mathlib_commit." >&2
  exit 1
fi
mkdir -p "$log" .lake/build/lib/lean
lake env lean --version | tee "$log/lean-version.txt"
case "$(cat "$log/lean-version.txt")" in
  'Lean (version 4.33.0,'*) ;;
  *) echo 'Expected Lean 4.33.0.' >&2; exit 1 ;;
esac
imports=()
while IFS= read -r name; do
  imports+=("$name")
done < <(sed -n 's/^import \(Mathlib\.[^ ]*\)$/\1/p' "$root"/lean/*.lean | sort -u)
if ! lake --no-cache --no-build build "${imports[@]/#/+}" >/dev/null 2>&1; then
  lake exe cache get "${imports[@]}" || lake --no-cache build "${imports[@]/#/+}"
fi
{
  for module in "${modules[@]}"; do
    lake env lean -DwarningAsError=true --root="$root/lean" \
      -o ".lake/build/lib/lean/$module.olean" "$root/lean/$module.lean"
  done
} 2>&1 | tee "$log/axiom-audit.log"
python3 - "$root/lean" "$log/axiom-audit.log" <<'PYTHON'
import re
import sys
from pathlib import Path
source = "\n".join(path.read_text() for path in Path(sys.argv[1]).glob("*.lean"))
output = Path(sys.argv[2]).read_text()
expected = set(re.findall(r"^#print axioms (\S+)$", source, re.M))
parsed = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
allowed = {"propext", "Classical.choice", "Quot.sound"}
if not expected or {name for name, _ in parsed} != expected:
    raise SystemExit("Incomplete axiom audit.")
for name, axioms in parsed:
    extra = {axiom.strip() for axiom in axioms.split(",") if axiom.strip()} - allowed
    if extra:
        raise SystemExit(f"{name} has unsupported axioms: {sorted(extra)}")
print(f"PASS: {len(expected)} declarations use only standard Lean axioms.")
PYTHON
{
  lake env leanchecker -v "${modules[@]}" &&
  echo "PASS: Kernel replay completed for both primitive polytope modules."
} 2>&1 | tee "$log/kernel-replay.log"
