# Counterexamples to two fractional Hadwiger conjectures

Sai Suhas Rangineeni

The same family of arbitrarily large finite simple graphs satisfies

$$
h_f(G) < \frac{26n}{75}+\frac23 < \frac n2 \le \chi_f(G) \le \chi(G).
$$

This refutes parts (b) and (c) of the Fractional Hadwiger problem. The main
estimate is $3h_f(G) \le n+4\operatorname{cm}(G)+2$, where
$\operatorname{cm}(G)$ is the maximum size of a connected matching.
[Open Problem Garden](https://openproblemgarden.org/op/fractional_hadwiger)

## Papers

| Result | PDF | LaTeX |
| --- | --- | --- |
| (b) Integral coloring versus the fractional Hadwiger number | [PDF](reports/01_Integral_Coloring_Fractional_Hadwiger.pdf) | [Source](reports/01_Integral_Coloring_Fractional_Hadwiger.tex) |
| (c) Fractional coloring versus the fractional Hadwiger number | [PDF](reports/02_Fully_Fractional_Hadwiger.pdf) | [Source](reports/02_Fully_Fractional_Hadwiger.tex) |

## Lean verification

Lean 4.33.0 compiled both conjecture negations with the proved upstream graph
construction. The package also checks attainment of the fractional parameters,
strict separation at arbitrarily large orders, and the additive and
multiplicative gap bounds. Kernel replay passed for all four modules. The
transitive axiom audit found only `propext`, `Classical.choice`, and
`Quot.sound` across 15 declarations.

- [Final theorems](lean/FractionalHadwiger.lean)
- [Fractional bounds](lean/FractionalHadwigerCore.lean) and [attainment proofs](lean/FractionalHadwigerExtrema.lean)
- [Upstream build log](verification/construction-build.log), [axiom audit](verification/axiom-audit.log), and [kernel replay](verification/kernel-replay.log)

## Reproduce

On macOS or Linux, install Git, Python 3, and Lean via
[elan](https://lean-lang.org/install/). Run the verifier from the repository root.

```sh
./verify.sh
```

The script fetches the pinned Bonnet archive at
`7681499cc08e2ba78b6470d47d2983fdf3fbaed8` and uses its Mathlib revision
`db584cd6d46c92f209a44c0f1c829460d327499d`. It reuses the checkout, build cache,
and official Mathlib cache when available. Set `HADWIGER_ARCHIVE_DIR` to the
absolute path of an existing checkout at that commit. The first run requires
network access. Build and audit output goes to [verification/](verification/).

The independent diagnostic can be rerun with
`python3 verification/check_small_graphs.py`. It checks the hitting-set
argument on all labeled graphs up through five vertices.
[Diagnostic log](verification/small_graphs.log)

## Source construction

The graph family comes from OpenAI's *A counterexample to Hadwiger's conjecture*.
The Lean adapter uses Édouard Bonnet's archive of the complete construction
proof, pinned above. Ryan gives both fractional disproofs and the same universal estimate in Section 5.1 of his November 2026 preprint. The papers and Lean modules here provide separate proofs and formalizations. [Ryan preprint record](https://aixiv.online/abs/2611.02966)
[Source paper](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-counterexample-to-Hadwigers-conjecture-September-23-2026/paper.pdf)
· [Bonnet archive](https://github.com/EdouardBonnet/hadwiger-counterexample/tree/7681499cc08e2ba78b6470d47d2983fdf3fbaed8)
