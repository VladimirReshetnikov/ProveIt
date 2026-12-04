# Independent prior-art and construction review

Date: 3 December 2026.

## Finding

No one of the 45 catalogued designs reviewed states the combined RangeInverse interface: additive interval rectangles in a dense nonsingular matrix, arbitrary retained-version branching, inverse entry access, and inverse bilinear responses between two intervals with cost independent of their lengths.

This negative finding has a limited scope. A basis change and a general dynamic matrix-formula compiler can already imply related reductions. The defensible contribution is the explicit interface, direct dimension-preserving transport, correctness and complexity accounting, and atomic scalar-backend adapter. It is not a claim to invent matrix congruence, sparse rank-one maintenance, the Sherman-Morrison identity, or dynamic algebraic formula compilation.

## Internal repository overlap

The 45 design READMEs were individually read; their paths and returned blob SHAs are in `design_catalog_manifest.json`. Full inverse papers were read for BranchWood, BranchInverse, and midpoint inverse forests, and the RankLens full paper was inspected. These are the most important overlaps.

### BranchWood

Path: `docs/design/linear-algebra/branchwood_persistent_matrix_inverse/paper.tex`.

Blob: `241d0c4ac9a9879bc7b0ddd64129b30b1e70af32`.

This supplies the compact persistent inverse backend, including its own global branching amortization. RangeInverse inherits it rather than reproving or improving its scalar inverse exponent. Its actual model allows adaptive parents, but the metadata arena is sequential and retains all accepted backend versions. The extra internal versions created by the adapter must be counted.

### BranchInverse

Path: `docs/design/linear-algebra/BranchInverse_research/paper.tex`.

Blob: `a3e35652d8ad94f0f45610b01677b7b98cf0697d`.

The application to branching weighted spanning-tree counts explicitly states that the entire proof extends to an update delta*x*y^T when x and y each have at most two nonzero entries. It gathers a constant number of rows and columns per update and preserves its bounds. Thus a native bounded-support rank-one inverse backend is already an internal precedent. The RangeInverse black-box adapter is useful when the supplied backend exposes only scalar entry changes; it is not needed for every possible backend.

### Midpoint inverse forests, BranchRank, and RankLens

These already provide multiple-scale inverse maintenance, singular/rank-sensitive interfaces, dynamic matching-size applications, and sparse hypothetical-edit queries. RangeInverse should not be presented as a new dynamic-rank or matching algorithm. Its operation family is geometrically dense input changes with sparse boundary descriptions.

### Other families

Range joins, historical Gram products, interval maps, and tree inference were checked for overlap. They manipulate other objects or ask different queries. An interval map's range update is not an inverse update to a matrix. Conversely, merely introducing a new RangeInverse name does not strengthen the evidence for historical priority.

## Targeted public search

The following representative searches were issued, with primary papers opened or returned when relevant:

- `"matrix inverse" "rectangle" "updates" data structure`
- `"dynamic matrix inverse" "submatrix" updates`
- `"matrix inverse" "range updates" difference`
- `"matrix inversion" "range" "difference matrix" data structure`
- `"dynamic matrix" "rectangle update"`
- `"matrix inverse" "submatrix updates"`
- `"dynamic inverse" "range" "rank-one"`
- `"matrix inverse" "interval" "data structure" updates`
- `"dynamic matrix formulas" "inverse" van den Brand 2021`
- `"dynamic" "matrix inverse" "basis" "updates"`
- `"dynamic matrix inverse" "structured" "rank-one" rectangle interval`

Key primary sources:

- [FOCS 2019 dynamic matrix inverse](https://arxiv.org/abs/1905.05067).
- [SOSA 2021 matrix-formula compiler](https://arxiv.org/abs/2010.13888).
- [ICALP 2024 bit complexity of dynamic matrix formulas](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2024.10).

The FOCS paper's scope is entry/column updates, and it explicitly distinguishes general rank-one updates as another interface. The SOSA framework already shows how to maintain rational matrix formulas through a larger inverse. In particular, after writing A=S*X*S^T with fixed prefix matrix S, the formula (S*X*S^T)^(-1) is in that framework. RangeInverse's direct identity gives a simpler representation and sparse readouts, but does not establish an asymptotic separation from every such compiled algorithm.

The scan did not identify an earlier paper spelling out the same complete rectangle-update persistent API. Searches are not an exhaustive bibliography, patent search, or proof of novelty. No global optimality or first-publication claim is warranted.

## Verified algebra and implementation obligations

Let D be the lower bidiagonal first-difference matrix, with diagonal 1 and subdiagonal -1. For an interval [l,r], D*1_[l,r] is e_l-e_(r+1), omitting the second term at the right boundary. For B=D*A*D^T:

    det(B)=det(A)
    A^(-1)=D^T*B^(-1)*D
    x^T*A^(-1)*y=(D*x)^T*B^(-1)*(D*y).

An interval-rectangle update therefore changes at most four entries of B, and either a point inverse entry or a bilinear interval response needs at most four entries of B^(-1). These are elementary identities; the useful design fact is simultaneous support control on the update side and on the inverse query side.

For two different transforms B=P*A*Q^T, the query is (Q*x)^T*B^(-1)*(P*y). The transforms swap sides in the inverse; omitting that swap would be an error. In this generality det(A)=det(B)/(det(P)*det(Q)).

The tree difference operator (D_T*x)_v=x_v-x_parent(v) sends a full rooted-subtree indicator to e_v. However D_T*e_v has support 1+number_of_children(v). A point inverse query in this tree representation is therefore degree-sensitive; it is not uniformly a four-read query unless the degree is bounded. Flattening to preorder intervals remains an alternative.

A fixed-dimensional grid tensor product of differences sends a box indicator to at most 2^d corner entries. Dependence on d must remain explicit; a claim of constant cost is valid only for fixed d.

### Atomic scalar-update adapter

The desired endpoints can be nonsingular even if a naive sequence of four corner edits passes through a singular matrix. That is a real correctness issue for an entry-update inverse backend.

For m scalar changes with total E, let E_j be the first j changes. The two-leg path

    B -> B + lambda*E_1 -> ... -> B + lambda*E
      -> B + E_1 + lambda*(E-E_1) -> ... -> B + E

uses at most 2m scalar changes. For each first-leg intermediate, its determinant polynomial in lambda is nonzero at lambda=0. For each second-leg intermediate, it is nonzero at lambda=1. If every change lies on a fixed r by c support block, each polynomial has degree at most d=min(r,c). Hence at most 2md field elements are forbidden, and any fixed list of 2md+1 distinct scalars contains a valid choice. Without a sharper support description, d<=m gives the generic 2m^2+1 bound for a constant-size patch.

For a rectangle the sharper bound used in the final construction is seventeen candidates: there are at most eight intermediate states, and every state changes at most two rows, so each determinant polynomial has degree at most two. At most sixteen parameter values are forbidden. The reference code correctly uses the seventeen distinct values 0,...,16 in prime fields p>=17.

For a rectangle, all intermediates are supported on the same R by C block, |R|,|C|<=2. Read K=(B^(-1))_(C,R) once. Then every determinant ratio is det(I+K*F(lambda)) for a 2 by 2 local matrix F. Thus candidate search uses at most four backend inverse-entry reads total and constant local arithmetic. It should not publish speculative backend versions for unsuccessful candidates.

The candidate scalars must be distinct in the working field. Integer literals 0,...,16 are not distinct in characteristic below seventeen. The rectangle theorem may assume a field with at least seventeen elements and an explicit list of distinct elements, use a fixed constant-degree extension of a smaller field, or use a native bounded-support update backend. A finite-field extension preserves nonsingularity of matrices over the original field. For a general m-entry patch, 2m^2+1 distinct scalars suffice; the final paper states the stronger 2md+1 count when r and c are known.

A public logical operation is committed only after its endpoint check and detour plan succeed. At most eight internal accepted versions are then created. Old handles remain valid, failure publishes no new public version, and all internal nodes are included in complexity and memory accounting.

## Comparison claims that are supported

- Dense explicit Sherman-Morrison inverse snapshots use quadratic arithmetic work and quadratic retained matrix storage per rank-one update. RangeInverse with BranchWood has strictly smaller update and per-update storage exponents, while its inverse queries are slower than dense constant-time entry access.
- Expanding a large rectangle into individual original-coordinate cell edits incurs work proportional to its area in that representation. RangeInverse reduces the logical update to a constant number of transformed entry edits.
- The imported backend's scalar inverse exponent is unchanged; no stronger record for ordinary scalar dynamic inversion follows.
- The bounds count exact arithmetic. Large-rational bit growth, floating-point accuracy, hardware crossover points, and a production nine-language implementation do not follow from those bounds.
- The reference code's use of dense exact inversion or another simple backend can verify the compiler's semantics and call counts, but cannot benchmark the imported asymptotically fast multiplication algorithms.

## Dependency boundary

The rectangular exponent is taken from the pinned OpenAI 379 Lean-scope catalog file stated in `SOURCES.md`, under the user-supplied premise. The full all-field statement is not replaced by a characteristic-zero theorem from another webpage. BranchWood is likewise used as an imported theorem with its exact listed interface and resource bounds. The RangeInverse argument is responsible for the transport, atomic routing, and preservation of the backend hypotheses.

## Final manuscript and structural checks

The manuscript was checked against the source boundaries above. Its seventeen-candidate rectangle specialization, worst-case versus amortized operation labels, crossed transforms for unequal P and Q, hypothetical-batch determinant/readout formulas, and accounting for hidden retained versions agree with the reviewed algebra and source statements. This is an independent technical review, not a claim of formal verification or external peer review.

`check_generalizations.py` independently implements exact matrix operations over F_101 and checks the tree, tensor-grid, polynomial-profile, and unequal-transform extensions. It imports neither the main adapter nor a fast inverse backend. The recorded run in `generalizations.json` and `generalizations.txt` passes 157 tree cases, 10 grids, 30 polynomial-transform cases, and 7 unequal-transform cases. It includes high-degree tree and four-dimensional grid examples that attain the stated parameter dependence. These are targeted checks of algebra and support bounds, not runtime evidence for the imported asymptotic kernels.

