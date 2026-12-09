# Three consequences of the Colin de Verdière construction

Sai Suhas Rangineeni

This repository formalizes the deductions in *Three consequences of the 2026
Colin de Verdière construction*. The note derives failures of the
Kotlov–Lovász–Vempala graph-complement inequality, the Nevo–Tait extremal edge
bound, and Nevo's generic stress-freeness conjecture.

**Verification scope.** All three Lean negations take Theorems 1.2 and 3.1
of the pinned upstream preprint as explicit hypotheses. These are the base
graph existence theorem and the matrix obstruction. The kernel replay covers
the deductions from those two inputs. [Pinned upstream preprint](https://raw.githubusercontent.com/openai/math/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-counterexample-to-the-Colin-de-Verdiere-chromatic-conjecture-September-23-2026/paper.pdf)

## Paper and audit

- [Research note (PDF)](reports/Colin_de_Verdiere_Consequences.pdf)
- [LaTeX source](reports/Colin_de_Verdiere_Consequences.tex)
- [Mathematical audit](reports/mathematical-audit.md)

## Lean verification

Lean 4.33.0 and kernel replay accepted the proofs of the three conditional
negations, the Strong Arnold Property dimension estimate, the explicit edge
and stress margins, and the asymptotic conclusions. The stress dimension bound
applies to every placement. The transitive axiom audit found only `propext`,
`Classical.choice`, and `Quot.sound` across 14 audited declarations.

- [Conjecture negations and quantitative bounds](lean/ColinDeVerdiere.lean)
- [Source theorem statements and graph construction interface](lean/ColinDeVerdiereGraphs.lean)
- [Matrix definitions and Strong Arnold Property](lean/ColinDeVerdiereMatrix.lean)
- [Equilibrium stresses](lean/ColinDeVerdiereStress.lean)
- [Lean output](verification/ColinDeVerdiere.log), [axiom audit](verification/axiom-audit.log), and [kernel replay](verification/kernel-replay.log)

## Reproduce

On macOS or Linux, install Git, Python 3, and Lean via
[elan](https://lean-lang.org/install/). Run the verifier from the repository root.

```sh
./verify.sh
```

The script uses Lean 4.33.0 and Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d`. The first run requires network
access. Set `CDV_LEAN_ENV` to the absolute path of an existing Lake project
with this Mathlib revision to reuse its build cache. Verification output goes
to [verification/](verification/).
