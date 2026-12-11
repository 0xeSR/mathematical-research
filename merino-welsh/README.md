# Merino–Welsh inequalities

Sai Suhas Rangineeni

| Manuscript | Result | Lean scope |
| --- | --- | --- |
| [Rectangular grids](reports/Merino_Welsh_Rectangular_Grids.pdf) | For every nontrivial rectangular grid, (A>	au). With both sides at least two, (AC>	au^2). | Numerical certificates and all-index implications of the orientation and tree bounds. |
| [Three-spoke reduction](reports/Merino_Welsh_Three_Spoke_Reduction.pdf) | The five smaller product inequalities imply (ACge (10/9)	au^2>	au^2) for the three-spoke construction, including repeated terminals. | Direction patterns and the weighted inequality from the counting premises. |
| [Verification supplement](reports/Merino_Welsh_Verification_Supplement.pdf) | Theorem names, assumptions, and finite search scope. | Lean 4.33.0 kernel replay and transitive axiom audit. |

The manuscripts supply the grid and dual orientation bounds, the spectral and integral tree estimates, the three-spoke graph counting identities, and the minimum-counterexample argument. The unrestricted multiplicative conjecture for graphs remains open in the sources reviewed. The [manuscript audit](MANUSCRIPT_AUDIT.md) records mathematical checks and related work.

## Reproduce the checks

With Lean installed through [Elan](https://github.com/leanprover/elan) and Python 3, run this from the project directory.

```sh
./verify.sh
```

Add `--screen` to compile and replay the exhaustive small-core screen. It needs GCC or Clang with C++17 and a 128-bit integer type. The Python and C++ programs can also be run separately and have no third-party package dependencies.

The Lean project pins Mathlib to `db584cd6d46c92f209a44c0f1c829460d327499d`. To reuse that Mathlib checkout and its prebuilt dependencies, set `MERINO_WELSH_LEAN_ENV` to the checkout directory. The script checks Lean and Mathlib versions, elaborates with warnings treated as errors, audits the transitive axioms, and replays the module with `leanchecker`.

The recorded runs are in [verification](verification/). The exact scripts check 45 grid cofactors, seven comparable orientation and dual computations, six spoke examples, and 4,857,664 labeled core decorations with zero violations.

## Rebuild the PDFs

The editable Markdown sources are in [manuscripts](manuscripts/). Run `./build-pdfs.sh` with Pandoc and Tectonic on the path. The generated LaTeX is included alongside the PDFs in [reports](reports/).

I relied heavily on OpenAI’s GPT-6.2 to write and revise the manuscripts, explore proof strategies, check arguments, and prepare verification materials. I directed the research and take responsibility for the manuscripts.
