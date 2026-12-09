# Strong edge-colouring and excluded clique minors

Sai Suhas Rangineeni

[Manuscript (PDF)](reports/Strong_Edge_Colouring.pdf) · [LaTeX source](reports/Strong_Edge_Colouring.tex)

**Lean scope.** Lean 4.33.0 verifies arbitrarily large counterexamples
to the simple-graph strong edge-colouring bound. The proof checks the
actual pendant graph, minor preservation, its maximum degree bound,
and the obstruction to any strong edge colouring with at most the
conjectured number of colours. The final theorem imports the proved
core construction and matching–minor bound from the pinned upstream
archive. The fractional covering strengthening and the limiting
ratio of $3/2$ are analytic deductions in the manuscript. The latter
uses Ryan's stronger core family.

[Counterexample theorem](lean/StrongEdgeCounterexample.lean) · [Pendant graph](lean/StrongEdgeGraph.lean) · [Axiom audit](verification/axiom-audit.log) · [Kernel replay](verification/kernel-replay.log)

Run `./verify.sh` with Git, Python 3, and Lean 4.33.0. The script fetches
Bonnet's archive at commit 7681499cc08e2ba78b6470d47d2983fdf3fbaed8.
Set `HADWIGER_ARCHIVE_DIR` to an existing checkout at that commit to
reuse the Mathlib build. The first run requires network access.
