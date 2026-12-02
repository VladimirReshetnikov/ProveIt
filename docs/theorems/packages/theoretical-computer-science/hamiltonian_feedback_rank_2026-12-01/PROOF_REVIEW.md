# Independent mathematical and verification review

Date: 1 December 2026. Repository snapshot: `fb9efe1678db6a9ceede3563b54f7865100fa959`.

This review was prepared in parallel with the main proof. It checks the proposed reduction under the user's stipulated acceptance of the source theorems. It is not a claim of independent human peer review or a machine-checked proof.

## Result reviewed

For a supplied rational decomposition

\[
A=S+UV^{\mathsf T},\qquad U,V\in\mathbb Q^{n\times r},
\]

let \(G_S\) be the **simple undirected off-diagonal support graph**: \(\{i,j\}\) is one edge when \(i\ne j\) and at least one of \(S_{ij},S_{ji}\) is nonzero. Let \(\beta=|E(G_S)|-n+c(G_S)\), counting isolated vertices in \(c(G_S)\). The target deterministic bit bound is

\[
L^{O(1)}2^{O\left(\beta/\sqrt{\log(2+\beta)}+r\log(2+n/r)\right)},
\]

with the rank contribution zero when \(r=0\). The imported clique-contraction theorem is the only nonclassical algorithmic input to the acceleration. The algebraic cancellation, rank expansion, finite routing compression, and bit accounting are reductions to that input.

## Main proof issues and their resolution

### 1. The support parameter must combine opposite directions

A bidirected tree has \(\beta=0\), although its directed multigraph has many two-edge circuits. Counting opposite arcs as parallel undirected edges would lose the intended theorem. Boundary bonds therefore carry a constant alphabet that records both directed sparse-arc states. Self-loops are local; for \(n\ge2\) the diagonal may also be discarded because it never enters the Hamiltonian-cycle polynomial.

The rank-truncated determinant expansion adds at most \(r\) mandatory artificial arcs. Protecting their endpoints and the distinguished red root suffices. These arcs are retained explicitly, even when they have the same endpoints as sparse arcs; their IDs and mandatory status are not merged with a sparse alternative. An alternative structural count can augment \(G_S\) by their unordered pairs, increasing cycle rank by at most \(r\).

### 2. Suppressed corridors need return routes

An eliminated path can contain a blue excursion that enters from a terminal and returns to the same terminal. It can support two such excursions, one at each terminal. A transfer table that retains only routes from one terminal to the other is incorrect.

The final routing summary retains the selected boundary arcs and the bijection from incoming blue stubs to outgoing blue stubs. With at most two undirected boundary bonds, there are at most two incoming and two outgoing selected blue stubs. All return routes are therefore represented with a constant-size state space. Blue cycles wholly internal to the eliminated piece contribute one factor \(-1\) each. A route meeting the boundary is not counted as a closed cycle until the global routing permutation closes it.

In particular, a blue two-cycle in the compressed multigraph may represent a long original cycle passing through two different corridors. It must not be reclassified as an original local dimer after suppression. The generic routing construction avoids that ambiguity.

### 3. Polynomial-time compression at large-degree vertices

The phrase "finite-state tree dynamic programming" alone would not justify polynomial time for a vertex of unbounded degree. The required extra fact is the capacity bound: in a valid original configuration each vertex has at most one selected incoming and one selected outgoing arc, and its selected arcs have a common red or blue color.

Consequently at most two incident child bonds can be nonempty. A bond carrying both directions uses both capacities. One may enumerate the at most quadratic number of nonempty-bond choices, or merge children sequentially while retaining only the two binary capacities, the vertex color, and a constant-size blue routing relation. Thus long trees and corridors are compressed in polynomial bit time. Their table entries can be large, but their bit lengths remain polynomial in the original input length; the accelerated contraction can evaluate them modulo small primes.

### 4. Global signs remain local enough for the clique solver

Let the objects of the remaining blue permutation be the selected directed boundary darts. At the head of a dart \(d\), the local routing sends it to an outgoing dart \(b=\pi(d)\). Group objects by the group containing their heads. Give the permutation arc \(d\to b\) the ID of its target dart \(b\).

The source group of this permutation arc is the group of \(\operatorname{head}(d)=\operatorname{tail}(b)\); the target group is the group of \(\operatorname{head}(b)\). Both can be read from \(b\). The outgoing local reordering uses the local router. The incoming local reordering only needs the target darts entering its group and the groups of their tails; it does not need an unavailable remote predecessor.

The block-transpose identity therefore gives

\[
\operatorname{sgn}(\pi)=
(-1)^{\sum_{i<i',\,j>j'}h_{ij}h_{i'j'}}\prod_i a_i b_i,
\]

where \(h_{ij}\) is the parity of the number of selected darts from group \(i\) to group \(j\). Finally

\[
(-1)^{\#\text{blue cycles}}=(-1)^{\#\text{selected darts}}\operatorname{sgn}(\pi).
\]

One factor \(-1\) per selected dart is local. The only global record is the quadratic-size matrix of group-pair parities, just as required by the accelerated grouped contraction.

### 5. Rank and cycle-rank costs stay separate

The compressed routing network has \(O(\beta+r+1)\) bonds and retained vertices. For \(f(t)=t/\sqrt{\log(2+t)}\),

\[
f(\beta+r)=O(f(\beta)+r).
\]

To see this, split into \(r\le\beta\), when monotonicity gives \(f(\beta+r)\le2f(\beta)\), and \(r>\beta\), when \(f(\beta+r)\le2r\). The extra \(r\) is absorbed by \(r\log(2+n/r)\) after reducing to \(r\le n\). A supplied factorization with more columns may be compressed by rational linear algebra in polynomial input time, keeping \(S\) unchanged.

The enumeration of blue endpoint sets and the factorial-functional interpolation have polynomial dependence on \(D(n,r)=\binom{n+r}{r}\), producing the stated rank term. No assumption that \(r\) is constant is needed.

## Corollaries reviewed

For every entry, multiaffinity gives

\[
\frac{\partial\operatorname{HC}}{\partial A_{ij}}(A)
=\operatorname{HC}(A+e_i e_j^{\mathsf T})-\operatorname{HC}(A).
\]

The perturbation increases the supplied rank by at most one and leaves \(G_S\) unchanged. Multiplying the derivative by \(A_{ij}\) gives the total weight of cycles using that arc. All entries require only polynomially many evaluations. The ratio

\[
\frac{D(n,r+1)}{D(n,r)}=\frac{n+r+1}{r+1}
\]

is polynomial in the input dimensions, so the final complexity class is unchanged.

For start weights \(a\) and end weights \(b\), the matrix

\[
\begin{pmatrix}A&b\\a^{\mathsf T}&0\end{pmatrix}
\]

counts every Hamiltonian path once after inserting a dummy vertex. Its sparse part is \(\operatorname{diag}(S,0)\), with the same cycle rank, and its dense part has rank at most \(r+2\). The binomial ratio

\[
\frac{D(n+1,r+2)}{D(n,r)}
=\frac{(n+r+3)(n+r+2)(n+r+1)}{(r+2)(r+1)(n+1)}
\]

is again polynomial. These are exact algebraic identities for signed rational weights. Interpreting normalized arc masses as probabilities additionally requires nonnegative weights and a positive total weight. No uniform-sampling theorem is asserted.

## Review of the executable checks

`verify.py` uses exact rational arithmetic and independent exhaustive definitions. Its checked identities include the original Hamiltonian sum, signed determinant/permanent filter, factorial functional, rank-truncated expansion, full colored-arc sum, and compressed routing-table sum.

The recorded run includes 48 algebra cases and 185 full-gas/kernel comparisons, including every loopless directed support on three vertices with and without a prescribed nontrivial artificial arc. Fixtures cover negative rational weights, empty support, rank zero, artificial loops, coincident sparse/artificial arcs, isolated components, and an unrooted cycle requiring an anchor.

The review found two coverage gaps and they were addressed:

1. A named whole-graph corridor fixture could not actually select blue returns at both ends because one end was the red root and the other was occupied by an artificial loop. A separate routing-signature test now forces both returns and checks their exact coefficient, \(-84\), before the terminal cycle signs are applied.
2. Directly counting cycles of the reduced core permutation did not check the new block-local dart sign. Forty additional exact checks now verify the dart permutation, its block-transpose sign, the tail-local incoming factor, and the cycle-parity identity.

Twelve further exact checks cover the rank-one derivative and dummy-vertex path identities. All recorded checks pass. The executable is an exhaustive reference backend; it does not implement or benchmark the imported fast clique solver. The finite tests do not establish asymptotic running times or replace the mathematical proof of the routing kernel.

## Novelty and prior-work audit

The strongest direct evidence of a new contribution is the explicit open question in the pinned source package:

- [ProveIt: sparse-plus-low-rank Hamiltonian-cycle paper](https://github.com/VladimirReshetnikov/ProveIt/blob/fb9efe1678db6a9ceede3563b54f7865100fa959/docs/theorems/packages/sparse_lowrank_hamiltonian/main.tex). Its research question (1) asks whether support size can be replaced by a cycle-rank or feedback-edge parameter while retaining the low-rank term. The current kernel is directed at precisely that missing step.
- [Vaibhav Tulsyan, Counting Hamiltonian cycles in sparse graphs in subexponential time, assuming the new #SAT algorithms](https://hexagonmath.org/2610.00672v1), 31 October 2026. This supplies prior sparse Hamiltonicity work from internal tensor-contraction inputs. The sparse case alone is therefore not a novelty claim.
- [Baitian Li, Counting Perfect Matchings and Hamiltonian Cycles Faster](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.138), ICALP 2026. This establishes a general exact-counting bound of \(2^{n-\Omega(\sqrt n)}\); the present result concerns a structured matrix class and does not supersede that theorem on arbitrary dense inputs.
- [Bodlaender, Cygan, Kratsch and Nederlof, Solving weighted and counting variants of connectivity problems parameterized by treewidth deterministically in single exponential time](https://arxiv.org/abs/1211.1505). This is established background for determinant-based connectivity counting and exponential dependence on graph width. No novelty is claimed for these general methods.

Public searches included “Hamiltonian cycle counting sparse low rank feedback edge number cyclomatic number matrix rank algorithm”, “Hamiltonian cycles complement graph feedback edge set low rank counting algorithm”, and the exact phrase “sparse-plus-low-rank” with “Hamiltonian”. They did not locate the combined \(f(\beta)+r\log(2+n/r)\) bound beyond the source material being extended. This is a limited novelty audit, not a certification of global priority.

## Final assessment

The reviewed construction resolves the source paper's stated cycle-rank extension question under its accepted contraction theorem. The technically essential new step is the constant-state routing compression that preserves blue-cycle signs and still supports the groupwise sign factorization. The parameter definition, high-degree processing, artificial-arc treatment, sign bookkeeping, rank overhead, and exact bit model all have explicit resolutions. No counterexample or unresolved logical obstruction was identified in this review. The theorem remains a new mathematical reduction supported by exact finite checks; it has not been independently formalized in Lean or another proof assistant.

## Final draft audit

The final theorem explicitly assumes \(n\ge 1\) and an input encoding with the vertex labels or row delimiters represented, so \(L\ge n\). These conventions close the root-selection and sparse-input-length edge cases. Rank compression by exact rational linear algebra preserves the sparse part and has polynomial bit cost. Denominator clearing, the integer evaluation bound, Chinese remainder reconstruction, and simplex-grid interpolation all use polynomial-length integers under this explicit encoding.

The group-partition argument permits parallel bonds and loops: an off-diagonal cluster pair is represented symmetrically, its contribution to a specified unordered pair of distinct final groups is counted once, and loops remain internal to their group. The degree bounds count loop incidences twice. Neither multiplicity nor internal loops changes the stated crossing-pair variance bound.

The added pendant-tree formula is division-free and respects both color and capacity. Its truncated bivariate product aggregates red occupancies; its separate sum selects at most one blue return. Closing that return contributes exactly one minus sign locally and leaves no residual dart cycle to sign again. Zero pendant coefficients therefore cause no exceptional case. Artificial incidences are included in the external capacities, and root and forced-color restrictions are retained.

The added unconditional bound follows by exhaustive enumeration of the \(O(\beta+r+1)\)-bond constant-alphabet kernel. Absorbing \(2^{O(r)}\) into \(D(n,r)^{O(1)}\) yields \(L^{O(1)}2^{O(\beta)}D(n,r)^{O(1)}\) without the imported clique theorem. Consequently the fixed-rank forest corollary is unconditional; only the improvement from \(\beta\) to \(\beta/\sqrt{\log(\beta+2)}\) uses that premise. No further correction was identified in the final draft.
