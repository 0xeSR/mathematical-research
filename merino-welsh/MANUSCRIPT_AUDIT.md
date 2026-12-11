# Manuscript audit · December 11, 2026

## Mathematical checks

- **Rectangular grids.** I checked the topological-order extension and the row scans for the grid and its simplified planar dual. The two old neighbors at an interior step are nonadjacent. In the dual, the exterior edge of a first-column left neighbor replaces its absent left edge. For the tree estimate, I checked the cancellation of the single-zero Laplacian eigenvalue factors, the Chebyshev product, and the boundary term. The chord lower bound on the integral and midpoint upper bound follow from concavity. The rational comparison uses the squared bound with $29/5<(1+\sqrt2)^2$ and treats ladders and paths separately.
- **Three spokes.** I checked the orientation classification by coherent paths, the extension multiplicity for an incoming–outgoing pair, and the tree lifting count $2^{3-|J|}$. Repeated terminals are allowed because the spokes are distinct edges and digons count as cycles. The factor $10/9$ follows by weighted Cauchy–Schwarz from the five explicit product hypotheses. The forbidden configuration also uses the series-class size bound. Its graph argument handles a disconnected exterior and a possible exterior bridge separately.
- **Reproducibility.** The supplied archive referenced proposed Lean proofs and a separate arithmetic script. Those files were absent from the archive. The package includes the reconstructed Lean proofs, an axiom audit, a replay command, exact arithmetic integrated into the Python checker, and refreshed finite check logs. The Lean theorems retain the graph and spectral estimates as explicit hypotheses.

## Literature scope

The searches covered all-size square and rectangular grid comparisons, the multiplicative grid inequality, three-spoke and three-subdivided-edge reductions, and the series structure of minimum-edge counterexamples.

## Primary sources and relation

1. **Merino and Welsh (1999)**, *Forests, colourings and acyclic orientations of the square lattice*, Annals of Combinatorics 3, 417–429. Original graph conjecture and lattice questions.
2. **Conde and Merino (2009)**, *Comparing the number of acyclic and totally cyclic orientations with the number of spanning trees of a graph*, Section 2, printed p. 3. [Primary PDF](https://www.matem.unam.mx/~merino/online_papers/conjecture_5.pdf). The relevant page was inspected: it states that the asymptotic square-grid comparison and small cases were known but that the all-size comparison lacked proof. The current grid theorem addresses all nontrivial squares as well as rectangles. This does not by itself establish that no intervening paper solved the question.
3. **Calkin, Merino, Noble and Noy (2003)**, *Improved bounds for the number of forests and acyclic orientations in the square lattice*, EJC 10 R4. [Primary journal record](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v10i1r4). Asymptotic acyclic-orientation growth bounds; not in themselves the stated all-size finite comparison.
4. **Noble and Royle (2014)**, *The Merino–Welsh conjecture holds for series–parallel graphs*, [arXiv:1303.6416](https://arxiv.org/abs/1303.6416). Restricted graph class and minimum-counterexample series/parallel structure. Distinguish already covered small-width grids from unrestricted rectangular dimensions.
5. **Ok**, *New results for variants of the Merino–Welsh conjecture*, [extended abstract](https://www.imada.sdu.dk/u/jbj/GT2015/ok.pdf). The abstract reports the product inequality for pathwidth at most three. This also covers some small-width grids, not the unrestricted grid family.
6. **Chen, Jin and Ma (2026)**, *On minimum-size matroid counterexamples to the multiplicative Merino–Welsh inequality*, [arXiv:2610.27706](https://arxiv.org/abs/2610.27706). Section 5, especially Proposition 5.8, uses proper-minor comparisons to give the two-element series/parallel restriction. The local three-spoke proof credits this input; it does not claim the paired-edge restriction as a new result. Its transfer to graphic minimum-edge counterexamples uses the minor-closed property of graphic matroids and dual invariance of the inequality.
7. **Váli (2026)**, *The Merino–Welsh conjecture for sparse and dense graphs*, [arXiv:2611.15008](https://arxiv.org/abs/2611.15008). Recent density bounds for both versions; they do not directly cover large approximately square grids, whose edge/vertex ratio approaches two.
8. **Beke et al. (2024)**, *The Merino–Welsh conjecture is false for matroids*, Advances in Mathematics 446, 109674. Matroid counterexamples do not settle the graph problem.
9. [Paired-edge necessary conditions research log](https://itsdavis.com/solved-conjectures/docs/merino-welsh-research/). Inspected its publicly visible statement and argument. It gives restrictions on paired-edge spanning-tree probabilities, not the three-spoke inequality.
10. Scott Schubr (December 3, 2026), *Subdivisions, parallel bundles and the multiplicative Merino–Welsh ratio*, [public research listing](https://research.luminaryoddities.org/all-research?edition=2&paper=multiplicative-merino-welsh-bounds-for-path-replacements). The indexed abstract concerns bounds and finite reductions for arbitrary edge path/bundle replacements. Its full proof was not audited here; it is a potentially relevant source for specialist follow-up.

## Assessment

The targeted search found no earlier explicit theorem for all rectangular grid sizes and no exact matching three-spoke reduction. The existing asymptotic and restricted-width results partly overlap the grid result. Broader results on path replacements merit comparison before making a priority claim. The manuscripts state the two results with their hypotheses and report the exact scope of formal verification.

## Finite screen method

The package includes a C++ counterexample screen through simple 3-edge-connected cores on six vertices, with every edge either doubled or subdivided once. It reports labeled assignments, including isomorphic repeats. For each subset \(F\) of a core \(H\), the rank \(r(F)\) initializes the three Tutte subset sums. Each pair in the table gives the multiplier for excluding or including that core edge.

| Core-edge replacement | Acyclic count | Totally cyclic count | Tree count |
| --- | --- | --- | --- |
| Parallel pair | \((1,1)\) | \((1,3)\) | \((1,2)\) |
| Two-edge path | \((3,1)\) | \((1,1)\) | \((2,1)\) |

For a connected \(n\)-vertex core, the initial subset coefficients are \((-1)^{|F|-r(F)}\), \((-1)^{n-1-r(F)}\), and the indicator that \(F\) is a spanning tree. For the first sum, Stanley's formula for the acyclic count evaluates the chromatic polynomial at \(-1\) with sign \((-1)^n\). A parallel pair keeps the edge's proper-coloring constraint. Summing over a new midpoint gives a factor of \(-3\) for unequal endpoint colors and \(-2\) for equal colors, yielding the \((3,1)\) row after the extra vertex sign is included. For the second sum, a parallel pair can be oriented in either single direction or in two bidirectional ways. Each chosen bidirectional pair contracts for the remaining strong-orientation test. Expansion of this contraction sum gives a coefficient \(1+2=3\) for every selected core edge of that type. A subdivided edge has to be oriented as a path. For the tree sum, a used parallel pair gives two edge choices and an unused subdivided path gives two ways to attach its midpoint. Distributing the two multipliers per edge evaluates all \(2^{|E(H)|}\) decorations in one subset transform.

The reproduced counts were 64 at order four, 9,984 at order five, and 4,847,616 at order six. The classification uses labeled vertex sets and includes isomorphic repeats.
