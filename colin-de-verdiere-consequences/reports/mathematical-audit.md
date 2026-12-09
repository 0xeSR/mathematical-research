# Independent audit of three consequences of the 2026 Colin de Verdière construction

This audit checks the mathematical deductions and matches the two theorem statements to the cited preprint.

The [repository README](../README.md) links the Lean verification of the conditional deductions.

## 1. Precisely identified source inputs

The external construction is OpenAI, *A counterexample to the Colin de Verdière chromatic conjecture*, 23 September 2026, 131 pages.

- [Pinned primary PDF](https://raw.githubusercontent.com/openai/math/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-counterexample-to-the-Colin-de-Verdiere-chromatic-conjecture-September-23-2026/paper.pdf)
- [Primary repository directory](https://github.com/openai/math/tree/main/preprints/A-counterexample-to-the-Colin-de-Verdiere-chromatic-conjecture-September-23-2026)
- SHA-256 of downloaded primary PDF: `97677c7a183884f099bff03396dacf857ae723f03aa9485819bfb1c52273d4be`.

Theorem 1.2, on printed page 5, supplies a fixed constant $a_*>0$. For every $\beta>0$, arbitrarily large orders $m$ admit a graph $H$ with $\alpha(H)\le2$ satisfying:

1. Every matching of size at least $m/20$, partitioned into classes of size at most $a_*m$, has conflicting edges in different classes.
2. Every matching and vertex set both of size at least $\beta m$ have a conflicting edge–vertex pair.
3. Any two vertex sets of size at least $\beta m$ have a cross hole.

A hole means two **distinct** nonadjacent vertices. The source explicitly allows the two sets in condition 3 to overlap.

Theorem 3.1, on printed page 15, says that for every $a\in(0,1]$, some $\beta_0(a)>0$ and $m_0(a)$ make those three conditions, with class bound $am$, imply
$$
\mu(H[K_s])+1<\frac{ms}{2}
$$
for every integer $s\ge s_0(H,a,\beta)$, whenever $0<\beta\le\beta_0(a)$ and $m\ge m_0(a)$. Here $H[K_s]$ is the uniform clique blow-up.

These statements, including their parameter order and the overlap clause, were checked against the primary PDF, not just a transcription.

## 2. Parameter order and density consequence

Set $a=\min\{a_*,1\}$. A partition with class sizes at most $am$ also has class sizes at most $a_*m$, so the first source condition remains available. Choose
$$
0<\beta\le\min\{\beta_0(a),1/32\}.
$$
Next choose a source graph $H$ with $m\ge m_0(a)$. Finally choose an **even** integer $s\ge s_0(H,a,\beta)$ large enough that $n=ms\ge64$, and put
$$
G=H[K_s],\qquad F=\overline G.
$$
The evenness of $s$ makes $n$ even. The construction permits arbitrarily large such $s$ after $H$ is fixed. The restrictions on $n$ below can therefore always be met.

Condition 3 applied twice to a clique in $H$ proves
$$
\omega(H)<\beta m.
$$
Indeed, a clique of size at least $\beta m$, used as both vertex sets, would have no cross hole. Hence
$$
\omega(G)=s\omega(H)<\beta n,
\qquad \alpha(G)\le2.
$$
For any vertex $v$, its nonneighbors in $G$ form a clique: two nonadjacent nonneighbors, together with $v$, would be an independent triple. Consequently
$$
\Delta(F)\le\omega(G)<\beta n,
\qquad
e(F)<\frac{\beta n^2}{2},
\qquad
e(G)>\frac{(1-\beta)n^2}{2}-\frac n2.
\tag{1}
$$
Independently, Theorem 3.1 gives
$$
\mu(G)<\frac n2-1.
\tag{2}
$$

## 3. A self-contained Strong Arnold Property dimension bound

For every finite graph $J$ on $N$ vertices,
$$
\frac{\mu(J)(\mu(J)+1)}2\le N+e(J).
\tag{3}
$$

To prove this, let $A$ be an admissible Colin de Verdière matrix for $J$, with kernel dimension $r$, and let $U$ be an $N\times r$ matrix whose columns form a basis of $\ker A$. For a symmetric $r\times r$ matrix $Z$, set $X=UZU^T$. Then $AX=0$.

Consider the linear map that sends $Z$ to the $N$ diagonal entries of $X$ and to one entry $X_{ij}$ for each unordered edge $ij$ of $J$. If this image vanishes, the Strong Arnold Property gives $X=0$. Since $U$ has full column rank, it has a left inverse $L$, and $Z=LXL^T=0$. The map is therefore injective. Its domain has dimension $r(r+1)/2$ and its target has dimension $N+e(J)$. Maximizing over the admissible matrices proves (3). Neither a sign convention beyond the stated definition nor a separate edge-bound theorem is needed.

Applying (3) to $F$, using (1), yields
$$
\mu(F)\le\sqrt{2n+2e(F)}<\sqrt{2n+\beta n^2}.
\tag{4}
$$

## 4. Consequence A: the graph-complement conjecture for $\mu$

The conjecture of Kotlov, Lovász and Vempala asserts
$$
\mu(G)+\mu(\overline G)\ge |V(G)|-2.
$$
This is the conjecture for the original Colin de Verdière invariant $\mu$. It must not be confused with analogous conjectures for unrestricted maximum nullity, minimum rank, or the positive semidefinite parameter $\nu$.

The chosen parameters give $2/n+\beta\le1/16$. Equations (2) and (4) therefore give
$$
\mu(G)+\mu(\overline G)
<\frac n2-1+\frac n4
=\frac{3n}{4}-1
<n-2.
$$
This provides arbitrarily large counterexamples, assuming the two external source theorems.

More strongly, for every $\varepsilon>0$, choose
$$
0<\beta\le\min\{\beta_0(a),\varepsilon^2/2\},
\qquad n\ge4/\varepsilon^2.
$$
The same construction then has
$$
\mu(G)+\mu(\overline G)<(1/2+\varepsilon)n.
\tag{5}
$$
No claim that the constant $1/2$ is optimal follows from this argument.

**Conjecture references.** The exact inequality and attribution appear as Conjecture 7, printed page 3, in Rose McCarty, *The Extremal Function and Colin de Verdière Graph Parameter*, Electronic Journal of Combinatorics 25(2) (2018), #P2.32: [primary PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v25i2p32/pdf/). The original reference is A. Kotlov, L. Lovász and S. Vempala, *The Colin de Verdière number and sphere representations of a graph*, Combinatorica 17 (1997), 483–521, [DOI](https://doi.org/10.1007/BF01195002).

## 5. Consequence B: the proposed extremal edge bound

The extremal conjecture states that $\mu(G)\le t$ and $n\ge t$ imply
$$
e(G)\le tn-\binom{t+1}{2}.
$$
It is Conjecture 4, printed page 2, in McCarty's primary PDF. That paper attributes the question to Nevo and independently to Tait, Problem 1 of [arXiv:1703.09732](https://arxiv.org/abs/1703.09732).

Put $t=n/2$, an integer because $s$ was chosen even. Equation (2) certainly implies $\mu(G)\le t$, and $n\ge t$. The proposed upper bound is
$$
tn-\binom{t+1}{2}=\frac{3n^2}{8}-\frac n4.
$$
But (1) gives
$$
e(G)-\left(tn-\binom{t+1}{2}\right)
>\frac{1-4\beta}{8}n^2-\frac n4
\ge\frac7{64}n^2-\frac n4>0.
\tag{6}
$$
Thus the same family violates this conjecture by a quadratic number of edges. Choosing $t$ larger than $\mu(G)$ is legitimate: the conjecture quantifies over every such integer $t$.

## 6. Consequence C: Nevo's generic stress-freeness conjecture

Nevo's Conjecture 1.5 states that if $\mu(G)\le k$, then $G$ is generically $k$-stress free. It appears on printed page 2 of [the author's primary PDF](https://pi.math.cornell.edu/~eranevo/homepage/minor12.pdf), *On Embeddability and Stresses of Graphs*, dated 2 January 2007; published as *Embeddability and stresses of graphs*, Combinatorica 27(4) (2007), 465–472. The source also explicitly explains its implication for the preceding edge bound.

Here is a direct verification of the required rigidity argument. Put $k=n/2$. Then $k$ is a positive integer, $\mu(G)\le k$, and $n\ge k+1$. A generic placement $p:V(G)\to\mathbb R^k$ affinely spans $\mathbb R^k$. Its equilibrium matrix $R$ has $kn$ rows and one column for each edge. A stress is a vector $w\in\ker R$, expressing the equilibrium equations
$$
\sum_{u:uv\in E(G)}w_{uv}(p(v)-p(u))=0
\quad\text{for each }v.
$$
For every translation vector $b$ and skew-symmetric $k\times k$ matrix $B$, the vertex velocities $b+Bp(v)$ lie in the left kernel of $R$. These motions form a space of dimension
$$
k+\frac{k(k-1)}2=\binom{k+1}{2}.
$$
They are independent because affine spanning makes the map $(b,B)\mapsto(b+Bp(v))_v$ injective. Therefore
$$
\operatorname{rank}R\le kn-\binom{k+1}{2}.
$$
Equation (6) now gives
$$
\dim\ker R=e(G)-\operatorname{rank}R
>\frac7{64}n^2-\frac n4>0.
$$
Thus every generic placement has a nonzero stress although $\mu(G)\le k$. This refutes Nevo's conjecture under the same external inputs. It is a third consequence of one construction, not an independent construction.

## 7. Verification scope

The short deductions above have been independently checked for the ordering of their quantifiers, integer parity, threshold inequalities, the definition of a hole, the Strong Arnold Property, and the rigidity rank bound. They do not use an assumed product inequality for graph invariants or an unproved extension of a connected-matching construction.

The 131-page upstream argument for Theorems 1.2 and 3.1 has not been independently reconstructed here. No full Lean formalization of that companion paper is asserted, and a conditional formalization of these deductions would not remove that dependency. The existence statement supplies a counterexample family, not a small explicitly tabulated adjacency matrix.


## 8. Focused challenge of the upstream matrix obstruction

A further reading inspected the full proof of Theorem 3.1 on printed pages 19–24, the linear-algebra lemmas on pages 16–19, and the finite-tree and common-bag arguments in Section 2, pages 7–14. No concrete error was found in those inspected arguments. The checks most relevant to the present deductions were:

- **Order of quantifiers.** The proof fixes $a,\beta,m,H$, then assumes an unbounded sequence of violating integers $s$. It takes only subsequences of that sequence. Constants in the tree-based operator bounds depend on the fixed number of label and edge-type blocks, not their growing dimensions. Its conclusion is that only finitely many integers $s$ can violate the rank bound. Restricting the eventual choice to even integers is therefore valid.
- **Use of G3.** Labels with a negative clique-block direction form a clique: two nonadjacent labels would provide orthogonal negative directions, contradicting the ambient negative index of one. Two disjoint $q$-sets in such a clique would violate G3, giving fewer than $2q$ discarded labels. G3 also supplies the tree-bag lemma through separated families of at least $q=\lceil\beta m\rceil$ labels. These applications require no stronger property than the stated G3.
- **Signs and normalization.** For each retained positive definite clique block, its inverse square root is entrywise nonnegative with positive diagonal. Normalization therefore preserves zero cross blocks on holes and strict negativity on graph edges. The first normalized Gram matrix is $I-B$ with $B\ge0$, zero diagonal, and negative index at most one. The second normalization likewise has nonpositive cross entries because the matched coordinate groups are disjoint, even when their base labels overlap.
- **Uniform bounds with overlapping subspaces.** The finite-tree principle explicitly permits overlapping positive subspaces. Its hyperbolic normalization estimate bounds the Gram matrix of any orthonormal bases using the number of blocks and a common distance bound. This addresses the potentially unbounded inverse square roots in the second normalization.
- **Final strict rank gain.** The proof retains at least $(1/2-3\tau^2)ms-o(ms)$ matched pairs and obtains at least $c\,ms/3-o(ms)$ candidate pairs. Its spectral and cross-Gram estimates produce
  $$
  \liminf_{s\to\infty}\frac{\operatorname{rank}M_s}{ms}
  \ge\frac12+\frac c9-64\tau-\frac{275}{49}\tau^2
  \ge\frac12+\frac c{12},
  $$
  using $\tau\le1/8$ and $\tau\le c/2340$. This contradicts the assumed bound $\operatorname{rank}M_s\le ms/2+1$.
- **Ordinary $\mu$.** The obstruction covers every real symmetric well-signed matrix with exactly one negative eigenvalue; all matrices defining ordinary $\mu$ belong to this class. Rank–nullity consequently gives the claimed strict corank bound. The source separately establishes nonemptiness of the admissible class by a small edge-supported perturbation of an invertible diagonal matrix with one negative entry.

Sections 4–16 of the preprint supply the external base-graph construction.
