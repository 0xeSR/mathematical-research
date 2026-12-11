---
title: "A three-spoke reduction for the multiplicative Merino–Welsh conjecture"
author: Sai Suhas Rangineeni
date: December 11, 2026
geometry: margin=1in
fontsize: 11pt
colorlinks: true
numbersections: true
---

# The reduction

Let \(A,C,\tau\) denote counts of acyclic orientations, totally cyclic orientations, and spanning trees, respectively. Parallel edges are distinct and may form directed cycles of length two. I use the multiplicative form of the graph conjecture originating with Merino and Welsh.

Let \(D\) be any connected loopless bridgeless multigraph with three designated terminals, allowing repeats. Form \(G\) by adding a new vertex \(v\) and connecting it to the three terminals by three paths of length two whose intermediate vertices are new and distinct. Let \(D_\star\) add the three unsubdivided spokes instead. For each pair of spoke indices \(i,j\), let \(D_{ij}\) add only those two unsubdivided spokes. If \(D,D_\star\), and all three \(D_{ij}\) satisfy the multiplicative inequality, then \(A(G)C(G)\ge (10/9)\tau(G)^2>\tau(G)^2\). These five comparison graphs are smaller, connected, loopless, and bridgeless. Each spoke of a substar with at least two spokes lies on a cycle using another spoke and a path in the exterior, or on a digon if the terminals coincide. Exterior edges keep their original cycles. The same argument verifies that \(G\) is bridgeless.

Write \(A_0=A(D)\), \(A_\star=A(D_\star)\), and similarly for the other counts. A path with opposite edge directions relative to traversal gives two choices and creates no directed connection between its endpoints. Classifying an orientation of \(G\) by the set of coherently directed paths gives
\[
 A(G)=32A_0+2\sum_{i<j}A_{ij}+A_\star.
\]
The terms with zero or one coherent path give \(8A_0+24A_0\). Since \(A_{ij}\le4A_0\) and \(A_\star\le8A_0\), it follows that
\[
 A(G)\ge 10A_0+\tfrac52\sum_{i<j}A_{ij}+3A_\star. \tag{4}
\]
A totally cyclic orientation must direct each path coherently, so \(C(G)=C_\star\). Also \(C_\star\ge6C_0\) because every orientation of the three spokes with at least one incoming and one outgoing extends a strongly connected orientation of \(D\). Each totally cyclic orientation of \(D_{ij}\) gives two totally cyclic orientations of \(D_\star\) by adding the third spoke. A resulting orientation is counted at most twice because its incoming and outgoing spokes have sizes one and two, and a counted pair takes one from each. Hence \(C_\star\ge\sum_{i<j}C_{ij}\). In particular,
\[
 C(G)\ge C_0+\tfrac9{20}\sum_{i<j}C_{ij}+\tfrac38 C_\star, \tag{5}
\]
using \(1/6+9/20+3/8=119/120\).

In a spanning tree of \(G\), the set \(J\) of paths used in full is nonempty. Every path outside \(J\) contributes one edge, in either of two ways. Contracting each full path in \(J\) to one spoke and removing the pendent vertices from the other paths gives a spanning tree of the corresponding substar. Equivalently, count each tree of \(D_\star\) according to the set \(J\) of spokes it uses. Its \(2^{3-|J|}\) lifts to \(G\) equal the number of substars indexed by supersets of \(J\). A one-spoke substar contributes exactly \(\tau(D)\). This proves
\[
 \tau(G)=3\tau(D)+\sum_{i<j}\tau(D_{ij})+\tau(D_\star). \tag{6}
\]
The products of the paired coefficients in (4) and (5) are \(10\) for \(D\) and \(9/8\) for the other four graphs. Cauchy–Schwarz and the product inequality on each comparison graph give
\[
 \sqrt{A(G)C(G)}
 \ge \sqrt{10}\,\tau(D)+\sqrt{9/8}\left(\sum_{i<j}\tau(D_{ij})+\tau(D_\star)\right)
 \ge \sqrt{10/9}\,\tau(G).
\]
The second inequality uses (6), \(\sqrt{10}=3\sqrt{10/9}\), and \(9/8\ge10/9\). Squaring gives the factor \(10/9\). Connectedness gives \(\tau(G)>0\), so the ordinary product inequality is strict.

# A forbidden configuration

Suppose a connected loopless bridgeless multigraph counterexample has the fewest edges among such counterexamples and has series classes of size at most two. It cannot contain a degree-three vertex \(v\) incident to three paths \(v-x_i-t_i\), where the \(x_i\) are distinct degree-two vertices and the terminals lie outside \(\{v,x_1,x_2,x_3\}\).

Indeed, the cycle matroid is connected. Its three Tutte evaluations multiply over components, which are each loopless, coloopless, and graphic. If there were more than one component, the inequalities on the smaller components would imply the inequality on the entire graph. Remove \(v\), the \(x_i\), and the six path edges to obtain the exterior \(D\). If \(D\) were disconnected, each component meets a terminal by connectedness of \(G\), and a cycle in \(G\) cannot use edges in multiple such groups because it would revisit \(v\). Each group has edges. This would disconnect the cycle matroid.

If an edge of \(D\) were a bridge of \(D\), one side of its cut would have at most one of the three terminal occurrences. Zero occurrences makes it a bridge of \(G\). One occurrence gives a two-edge cut consisting of the exterior bridge and either edge of that terminal's path. Both cuts are minimal since \(G\) is bridgeless. Thus the exterior bridge belongs to the series class already containing the two path edges, contradicting the size-two bound. Therefore \(D\) is connected, loopless and bridgeless. The five smaller comparison graphs satisfy the product inequality by minimality and the reduction applies.

Noble and Royle showed that series and parallel classes in a minimum-size graph counterexample have sizes two or three. The size-two restriction follows from the proper-minor argument of Chen, Jin and Ma (Section 5, especially Proposition 5.8). For a graphic matroid, the proper minors and components used in comparisons remain graphic. Comparisons made in the dual can be dualized back to graphic minors because the product inequality is dual invariant. A loopless coloopless graphic matroid with a disconnected representative can be represented by identifying one vertex from each component.

# Verification, prior work, and disclosure

Lean 4.33.0 checks the six mixed spoke-direction patterns and the factor \(10/9\) and strictness from the displayed counting identities, count comparisons, and the five smaller product inequalities. The manuscript proves the graph identities and the minimum-counterexample argument. Exact Python checks cover six exteriors with distinct and repeated terminals. The separate C++ screen tests 4,857,664 labeled decorations on small cores and found zero violations.

Related two-terminal and series/parallel reductions appear in the cited work. A targeted literature search through December 11, 2026 found no matching three-spoke reduction. Publication priority remains unconfirmed. The unrestricted conjecture for graphs remains open in the sources checked.

I relied heavily on OpenAI’s GPT-6.2 to write and revise this manuscript, explore proof strategies, check arguments, and prepare verification materials. I directed the research and take responsibility for the manuscript.

# References {.unnumbered}

1. C. Merino and D. J. A. Welsh, “Forests, colourings and acyclic orientations of the square lattice,” *Annals of Combinatorics* **3** (1999), 417–429.
2. S. D. Noble and G. F. Royle, “The Merino–Welsh conjecture holds for series–parallel graphs,” *European Journal of Combinatorics* **38** (2014), 24–35. [arXiv:1303.6416](https://arxiv.org/abs/1303.6416).
3. J. Chen, X. Jin, and T. Ma, “On minimum-size matroid counterexamples to the multiplicative Merino–Welsh inequality,” 2026, §5. [arXiv:2610.27706](https://arxiv.org/abs/2610.27706).
