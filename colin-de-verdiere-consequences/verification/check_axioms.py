#!/usr/bin/env python3
"""Require one Lean axiom report per result, with no extra axioms."""
import re
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = (
    "arnold_dimension", "mu_dimension", "extracted_family", "complement_edges_lt",
    "stress_dimension", "stress_dimension_real", "fixed_graph_bounds",
    "fixed_margin_family", "asymptotic_family", "asymptotic_complement",
    "asymptotic_sequence", "not_complement_conjecture",
    "not_extremal_conjecture", "not_stress_freeness_conjecture",
)

log = Path(__file__).with_name("ColinDeVerdiere.log").read_text()
for name in THEOREMS:
    full = f"ColinDeVerdiere.{name}"
    records = re.findall(
        rf"^'{re.escape(full)}' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
        log, re.MULTILINE,
    )
    if len(records) != 1:
        raise SystemExit(f"FAIL: expected one axiom report for {full}")
    axioms = {axiom.strip() for axiom in records[0].split(",") if axiom.strip()}
    if extra := axioms - ALLOWED:
        raise SystemExit(f"FAIL: {full} uses {sorted(extra)}")
    print(f"PASS: {full}: {', '.join(sorted(axioms)) or '(none)'}")

print(f"PASS: all {len(THEOREMS)} declarations use only permitted axioms.")
