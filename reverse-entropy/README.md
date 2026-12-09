# Lean audit of the reverse entropy counterexample

Sai Suhas Rangineeni

[Manuscript (PDF)](reports/Reverse_Entropy.pdf) · [LaTeX source](reports/Reverse_Entropy.tex)

Lean 4.33.0 constructs the explicit law and its Shannon projection densities.
It proves the ratio exceeds $4/3$ at $L=1024$ and is unbounded over this family.

## Checked statements

- [Geometry and normalization](lean/ReverseEntropyLayers.lean) determine the
  rectangular sublevels, exact normalizer, and plane layer representation.
  [Scale masses](lean/ReverseEntropyMass.lean) proves that both elongated
  regimes have probability greater than one third.
- [Projection kernels](lean/ReverseEntropyKernels.lean) identify the densities
  for both coordinates and their sum in every rectangle. The sum density uses
  a Lebesgue-measure-preserving shear and the length of an interval intersection.
- [Normalized projections](lean/ReverseEntropyProjections.lean) construct
  bounded, compactly supported Shannon densities of the scale mixtures.
- [Final statements](lean/ReverseEntropy.lean) verify their projection laws,
  all three regime mixture identities, and both scaling comparisons.
  The unconditional results are `shannon_gap`, `shannon_gap_at_1024`, and
  `shannon_gap_unbounded`.
- `shannon_counterexamples` uses one explicit external theorem hypothesis,
  `BorellInPlane`. It converts the proved density power convexity to negative
  measure concavity. The paper gives analytic proofs for the continuation to
  Rényi orders above one and the related Li formulations.

## Replay

Run `./verify.sh` with Git, Python 3, and Lean 4.33.0 on your PATH. Set
`REVERSE_ENTROPY_LEAN_ENV` to the absolute path of a Lake project at the same
pinned Mathlib revision to reuse its build cache. The script checks the Lean
source, audits the transitive axioms, and runs kernel replay. The results
are written to [verification/](verification/).
