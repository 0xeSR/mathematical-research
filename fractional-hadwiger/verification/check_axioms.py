#!/usr/bin/env python3
"""Fail closed unless each requested theorem has an allowed axiom list."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAMES = [
    "small_member_cover", "weighted_bramble_bound",
    "fractional_hadwiger_matching_bound", "fractional_chromatic_lower",
    "fractional_chromatic_le_chromatic", "fractional_hadwiger_isGreatest",
    "fractional_chromatic_isLeast", "matching_number_bridge", "construction_from_archive",
    "final_separation", "final_attained_separation", "not_integral_fractional_hadwiger",
    "not_fully_fractional_hadwiger", "final_additive_gap",
    "final_multiplicative_gap",
]
log = (Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "final-build.log").read_text()
for name in NAMES:
    full = "FractionalHadwiger." + name
    records = re.findall(
        rf"^'{re.escape(full)}' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
        log, re.MULTILINE,
    )
    if len(records) != 1:
        raise SystemExit(f"FAIL: expected one recognized kernel axiom record for {full}")
    axioms = {axiom.strip() for axiom in records[0].split(",") if axiom.strip()}
    if axioms - ALLOWED:
        raise SystemExit(f"FAIL: {full} has unexpected axioms {sorted(axioms-ALLOWED)}")
    print(f"PASS: {full}: {', '.join(sorted(axioms)) or '(none)'}")
print(f"PASS: all {len(NAMES)} audited declarations use only permitted axioms.")
