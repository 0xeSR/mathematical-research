#!/usr/bin/env python3
"""Check the exact set of expected Lean axiom reports."""
import re
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = (
    "sublevel_rect", "convex_potential", "layer_cake_identity", "rawMass_formula",
    "joint_rectangle_mixture", "projection_rectangle_mixture", "averaged_projection_peaking",
    "centered_uniform_interval", "normalized_density",
    "joint_probability", "density_concavity_parameter", "mass_probabilities",
    "mixture_bounds", "peakedness_orders_entropy", "h_scale",
    "projectionFacts_of_peaking", "ratio_at_1024", "quantitative_violation",
    "conditional_counterexamples", "boxProjection_volume", "rawProfile_total",
    "profileDensity_law", "projectionFacts", "shannon_gap", "shannon_gap_at_1024",
    "shannon_gap_unbounded", "shannon_counterexamples",
)
log = Path(__file__).with_name("ReverseEntropy.log").read_text()
for name in THEOREMS:
    full = f"ReverseEntropy.{name}"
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
print(f"PASS: {len(THEOREMS)} declarations passed the transitive axiom audit.")
