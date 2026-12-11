---
title: "Acyclic orientations, totally cyclic orientations, and spanning trees of rectangular grids"
author: Sai Suhas Rangineeni
date: December 11, 2026
geometry: margin=1in
fontsize: 11pt
colorlinks: true
numbersections: true
---

Let \(A(G)\) count acyclic orientations, \(C(G)\) count totally cyclic orientations, and \(\tau(G)\) count spanning trees. Write \(G_{r,s}=P_r\square P_s\), with the usual free boundary, where \(P_r\) is the path on \(r\) vertices.

**Theorem.** For every \(r,s\ge 1\) with \(rs>1\),
\[
 A(G_{r,s})>\tau(G_{r,s}).
\]
For every \(r,s\ge 2\),
\[
 A(G_{r,s})C(G_{r,s})>\tau(G_{r,s})^2.
\]
The graph \(G_{1,1}\) has \(A=C=\tau=1\). A longer path has \(C=0\) because it has a bridge.

Conde and Merino explicitly recorded the all-sizes square-grid comparison \(A(G_{n,n})>\tau(G_{n,n})\) as lacking a proof beyond the eventual asymptotic result and small checks. Calkin, Merino, Noble, and Noy proved growth-rate bounds that establish eventual dominance. The argument below applies to every size. A targeted literature search through December 11, 2026 found no earlier proof of these all-size inequalities. Publication priority remains unconfirmed. The multiplicative Merino–Welsh conjecture for arbitrary loopless bridgeless graphs remains open in the sources checked.

# A local orientation bound

For two nonadjacent vertices \(u,w\) of a simple graph \(H\), at least a \(2^{-d}\) fraction of the acyclic orientations of \(H\) have no directed path between \(u\) and \(w\), where \(d=\deg_H(w)\). Fix an acyclic orientation of \(H-w\), and choose a topological ordering. Insert \(w\) immediately after \(u\). Direct each edge at \(w\) forward in the resulting order. The new orientation is acyclic. Because \(u,w\) are consecutive and nonadjacent, a directed path cannot run between them. Each orientation of \(H-w\) extends in at most \(2^d\) ways, which proves the fraction bound.

If one adds a vertex with exactly two neighbors \(u,w\), each old acyclic orientation extends in three ways when one neighbor reaches the other and in four ways when neither does. The two choices making the new vertex a source or sink always work. A mixed choice fails exactly when its two new edges close a directed path in the old graph. Thus, if \(u,w\) are nonadjacent and one has old degree at most two, the orientation count increases by a factor of at least
\[
q=13/4.
\]
More generally, adding a vertex with \(k\) distinct neighbors gives at least \(k+1\) extensions of any old acyclic orientation. A topological ordering of the old orientation lets the new vertex go before all its neighbors, after the first neighbor, and so on.

Apply this to the grid in row order, reading each row from left to right. After the first vertex, the remaining \(r+s-2\) vertices of the first row or column each give a factor of two. Every other vertex has two earlier neighbors. They are nonadjacent, and the left neighbor still has at most two incident edges in the old graph. Writing \(R=r+s\) gives
\[
 A(G_{r,s})\ge 2^{R-2}q^{(r-1)(s-1)}. \tag{1}
\]

# A spanning-tree bound with the boundary term

Set \(b=1+\sqrt 2\). For \(r,s\ge2\), we will prove
\[
 \tau(G_{r,s})<\frac{q^{rs}}{\sqrt r\,b^{R-1}}. \tag{2}
\]


The eigenvalues of the path Laplacian of \(P_r\) are \(2-2\cos(\pi i/r)\), \(0\le i<r\), as follows by substituting the discrete cosine eigenvectors. On a Cartesian product the eigenvalues are pairwise sums. The matrix-tree theorem gives a factor of \(1/(rs)\) times their nonzero product. The factors with one index zero contribute \(rs\), since each path has exactly one spanning tree. Consequently
\[
 \tau(G_{r,s})=
 \prod_{i=1}^{r-1}\prod_{j=1}^{s-1}
       \bigl(4-2\cos(\pi i/r)-2\cos(\pi j/s)\bigr).
\]
Define \(\theta(t)=2\operatorname{arsinh}(\sin(\pi t/2))\) for \(0\le t\le 1\), set \(\theta_i=\theta(i/r)\), and let \(h=\theta(1)\). Then \(\cosh\theta(t)=2-\cos(\pi t)\), and \(e^{h/2}=b\). The Chebyshev identity
\[
 \prod_{j=1}^{k-1}\bigl(2\cosh z-2\cos(\pi j/k)\bigr)
     =\frac{\sinh(kz)}{\sinh z}
\]
follows from the leading coefficient and zeros of \(U_{k-1}\), the Chebyshev polynomial of the second kind. It also holds at \(z=0\) with the quotient interpreted as \(k\). It gives
\[
 \tau(G_{r,s})=\prod_{i=1}^{r-1}\frac{\sinh(s\theta_i)}{\sinh\theta_i}.
\]
Using \(\sinh^2\theta_i=(1-\cos(\pi i/r))(3-\cos(\pi i/r))\), apply the same identity at \(\cosh z=1\) and \(\cosh z=3\) to obtain
\[
 \prod_{i=1}^{r-1}\sinh\theta_i
   =2^{-(r-1)}\sqrt{\frac{r\sinh(rh)}{\sinh h}}.
\]
Since \(\sinh(s\theta_i)<e^{s\theta_i}/2\) and \(\sinh(rh)/\sinh h\ge e^{(r-1)h}\), we get
\[
 \tau(G_{r,s})
 < \frac{\exp\!\left(s\sum_{i=1}^{r-1}\theta_i\right)}{\sqrt r\, b^{r-1}}.
\]
The function \(\theta\) is concave because \(\sin(\pi t/2)\) is nonnegative and concave on this interval, and \(\operatorname{arsinh}\) is increasing and concave on nonnegative arguments. Integration of the straight chords between consecutive values \(\theta(i/r)\) gives
\[
 \sum_{i=1}^{r-1}\theta_i \le r\int_0^1\theta(t)\,dt-h/2.
\]

For an exact bound on the integral, integrate the tangent-line upper bound over each of the four equal subintervals, using its midpoint \(t_j=(2j-1)/8\). This yields \(\int_0^1\theta(t)\,dt\le\frac14\sum_{j=1}^{4}\theta(t_j)\). In the following table, \(L_j<\cos(\pi t_j)\) and \(2-L_j<(B_j+B_j^{-1})/2\).

| \(j\) | \(L_j\) | \(B_j\) |
| --- | --- | --- |
| 1 | \(923/1000\) | \(37/25\) |
| 2 | \(19/50\) | \(29/10\) |
| 3 | \(-48/125\) | \(91/20\) |
| 4 | \(-37/40\) | \(142/25\) |

The cosine bounds follow by squaring the positive cosine values via the half-angle formulas and \(707/500<\sqrt2<283/200\). The other comparisons are rational. As \(B_j>1\), they give \(e^{\theta(t_j)}<B_j\), and
\[
 \prod_{j=1}^4 B_j=\frac{6932653}{62500}
 <\frac{28561}{256}=q^4.
\]
Thus \(\int_0^1\theta(t)\,dt<\log q\), finishing (2).

# The two grid inequalities

Put \(B=29/5 < b^2=3+2\sqrt 2\) and \(I=(r-1)(s-1)\). Squaring (2) and weakening the denominator gives
\[
\tau(G_{r,s})^2 r B^{R-1}<q^{2rs}. \tag{3}
\]
For \(r,s\ge 2\) set \(k=R-4\). By (1),
\[
 A(G_{r,s})^2rB^{R-1}\ge 32B^3(4B)^k q^{2I}
 > q^6(q^2)^kq^{2I}=q^{2rs}.
\]
Here \(32B^3>q^6\) and \(4B>q^2\). Together with (3) this proves \(A(G_{r,s})>\tau(G_{r,s})\). When one side is one and \(rs>1\), the grid is a path, so \(A=2^{rs-1}>1=\tau\).

Under planar duality, \(C(G_{r,s})=A(G_{r,s}^*)\). This follows from the swap of the arguments of the Tutte polynomial. For counting acyclic orientations of the dual, any parallel edges have to agree, so we may replace them with a single edge.

If \(r,s\ge3\), the resulting dual is an \((r-1)\)-by-\((s-1)\) grid of bounded faces, with a vertex for the unbounded face adjacent to every boundary face. Insert the unbounded face first and read the rest in row order. The first bounded face contributes a factor of two. The other \(R-4\) bounded faces in the first row or column have two old neighbors and contribute at least three. The \(R-5\) additional bounded faces on the bottom row or last column have three old neighbors and contribute at least four. Each of the \((r-3)(s-3)\) interior faces contributes at least \(q\) by the local orientation bound. Its left neighbor has old degree at most two, including the case where that neighbor is in the first column and has an edge to the unbounded face in place of an edge to its left. Therefore
\[
 C(G_{r,s})\ge 2\cdot3^{R-4}4^{R-5}q^{(r-3)(s-3)}. \tag{4}
\]
For \(r,s\ge3\), write \(J=(r-3)(s-3)\) and \(k=R-6\). Combining (1) and (4) gives
\[
 A(G_{r,s})C(G_{r,s})rB^{R-1}
 \ge 3456B^5(24B)^kq^{I+J}
 >q^{14}(q^4)^kq^{I+J}=q^{2rs},
\]
using \(r\ge3\), \(3456B^5>q^{14}\), and \(24B>q^4\). By (3) the product inequality follows. The estimates also give
\[
 \frac{A(G_{r,s})C(G_{r,s})}{\tau(G_{r,s})^2}
 >\frac{3456 B^5}{q^{14}}\left(\frac{24B}{q^4}\right)^{r+s-6}.
\]

For the ladder \(G_{2,s}\) with \(s\ge2\), the simplified dual consists of a path on \(s-1\) bounded faces and an exterior vertex adjacent to each face. After the exterior vertex and the first bounded face are inserted, each subsequent face has two adjacent old neighbors and gives exactly three extensions. Hence \(C(G_{2,s})=2\cdot3^{s-2}\). The Chebyshev identity with \(\cosh z=2\) gives
\[
\tau(G_{2,s})=\frac{\sinh(sz)}{\sinh z}<\frac{(2+\sqrt 3)^s}{2\sqrt 3},
\qquad
12\tau(G_{2,s})^2<14^s,
\]
since \((2+\sqrt 3)^2=7+4\sqrt 3<14\). By (1), \(AC\ge 8q(6q)^{s-2}\), so \(12AC>14^s\) using \(96q>14^2\) and \(6q>14\). Transposing the grid covers the other ladder case.

# Verification and disclosure

Lean 4.33.0 checks the rational midpoint certificates, their cosine bounds, the radical comparisons, the scalar orientation-extension factor, and the all-index deductions for general rectangles, ladders, and paths. The Lean theorems use the relevant graph-count and analytic bounds as hypotheses. The manuscript supplies the grid and dual orientation bounds, the matrix-tree calculation, and the integral estimate. The companion supplement lists the Lean theorem names and assumptions. The displayed quantitative ratio for \(r,s\ge3\) follows from the manuscript estimates.

The Python checker evaluated exact Laplacian cofactors for 45 rectangular sizes with both sides between two and ten, up to transposition. For seven sizes it also independently enumerated directed orientations, evaluated the rank-subset Tutte sum, and checked the planar-dual identities.

I relied heavily on OpenAI’s GPT-6.2 to write and revise this manuscript, explore proof strategies, check arguments, and prepare verification materials. I directed the research and take responsibility for the manuscript.

# References {.unnumbered}

1. C. Merino and D. J. A. Welsh, “Forests, colourings and acyclic orientations of the square lattice,” *Annals of Combinatorics* **3** (1999), 417–429.
2. R. Conde and C. Merino, “Comparing the number of acyclic and totally cyclic orientations with the number of spanning trees of a graph,” July 9, 2009, §2. [Manuscript](https://www.matem.unam.mx/~merino/online_papers/conjecture_5.pdf).
3. N. Calkin, C. Merino, S. D. Noble, and M. Noy, “Improved bounds for the number of forests and acyclic orientations in the square lattice,” *Electronic Journal of Combinatorics* **10** (2003), R4. [Journal record](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v10i1r4).
4. B. Váli, “The Merino–Welsh conjecture for sparse and dense graphs,” 2026. [arXiv:2611.15008](https://arxiv.org/abs/2611.15008).
