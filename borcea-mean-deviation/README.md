# Borcea's mean-deviation bound for at most three distinct zeros

Sai Suhas Rangineeni

[Manuscript (PDF)](reports/Borcea_Mean_Deviation.pdf) · [LaTeX source](reports/Borcea_Mean_Deviation.tex)

**Lean scope.** Lean 4.33.0 proves the mean-deviation theorem for arbitrary
complex polynomials of degree at least two with at most three distinct
roots. It uses the actual root multiplicities and the infimum over centers.
The real-weight quadratic numerator bound is also checked. The paper gives
the weighted Cauchy-transform identification.

[Lean source](lean/BorceaMeanDeviation.lean) · [Axiom audit](verification/axiom-audit.log) · [Kernel replay](verification/kernel-replay.log)

Run `./verify.sh` with Git, Python 3 and Lean 4.33.0. Set
`RESEARCH_LEAN_ENV` to an existing Lake project with the same Mathlib
revision to reuse its cache.
