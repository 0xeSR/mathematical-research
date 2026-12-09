# Counterexamples to the primitive-polytope vertex conjecture

Sai Suhas Rangineeni

[Manuscript (PDF)](reports/Primitive_Polytope.pdf) · [LaTeX source](reports/Primitive_Polytope.tex)

**Lean scope.** Lean checks the actual box-fiber vertex equivalence
and the number of lifted vertices over a base vertex. It also checks
strict feasibility, coordinate bounds, unboundedness after deletion
of every displayed constraint, the base slack inequalities and the
arithmetic for the stated examples and growth rate. The full
classification of the base vertices and the cyclic-polytope argument
remain analytic deductions in the manuscript.

[Lean geometry](lean/PrimitiveGeometry.lean) · [Lean arithmetic](lean/PrimitivePolytope.lean) · [Axiom audit](verification/axiom-audit.log) · [Kernel replay](verification/kernel-replay.log)

Run `./verify.sh` with Git, Python 3 and Lean 4.33.0. Set
`RESEARCH_LEAN_ENV` to an existing Lake project with the same Mathlib
revision to reuse its cache.
