---
title: "Verification supplement for the Merino–Welsh manuscripts"
author: Sai Suhas Rangineeni
date: December 11, 2026
geometry: margin=0.85in
fontsize: 11pt
colorlinks: true
---

## Formal verification

The accompanying Lean 4.33.0 development elaborates without warnings and passes kernel replay and a transitive axiom audit. It uses the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

**Rectangular grids.** Lean checks the midpoint certificates, their cosine comparisons, the radical bounds, and the orientation-extension factor. The all-index scalar theorems are:

- `grid_acyclic_from_bounds` and `grid_product_from_bounds` for rectangles;
- `ladder_product_from_bounds` and `grid_path_from_counts` for ladders and paths.

The manuscript supplies the orientation bounds, planar duality, and the spectral and integral estimates used by these theorems.

**Three-spoke reduction.** In Lean, `mixed_spoke_directions` checks the six mixed direction patterns. The theorems `three_spoke_weighted` and `three_spoke_from_counts` derive the factor \(10/9\) and strictness from the counting identities, count comparisons, and five smaller product inequalities. The manuscript supplies the graph counting arguments and the minimum-counterexample corollary.

## Exact finite checks

The Python checker computes exact cofactors for **45** rectangular sizes up to transposition and checks **seven** of those by orientation enumeration, rank-subset sums, and planar duality. It also checks the three-spoke identities and the quantitative inequality on **six** exteriors. A C++ screen checks **4,857,664** labeled edge decorations of simple 3-edge-connected cores through order six, with zero violations. These checks cover the stated finite ranges. The unrestricted graph conjecture remains open in the sources reviewed.

From the project directory, run `./verify.sh` to replay Lean and the Python checks, or `./verify.sh --screen` to include the C++ search. The README gives the pinned Mathlib revision and links to the logs.

I relied heavily on OpenAI’s GPT-6.2 to write and revise the manuscripts and this supplement, explore proof strategies, check arguments, and prepare verification materials. I directed the research and take responsibility for the manuscripts.
