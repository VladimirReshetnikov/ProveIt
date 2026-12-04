# Related work and the novelty boundary

Literature check: 3 December 2026. Bibliography keys below match `paper/references.bib`.

## The specific contribution

SchurPatch is a proposed fully persistent oracle for local modifications of a fixed symmetric positive definite matrix whose off-diagonal sparsity graph is a connected tree. The baseline is preprocessed to answer an inverse-entry query in constant time. A version differs from the baseline at only k symmetric matrix positions, counting one off-diagonal symmetric pair as one position. An edit changes a constant number of positions and must leave the resulting matrix positive definite. In the electrical specialization, the baseline is a fixed positive weighted tree, and k counts the current edges whose conductances differ from that baseline.

The proposed bounds are O((k+1)^2) arithmetic operations and fresh words per effective edit, O(log(k+2)) time for an arbitrary inverse-entry query, and O(1) time to retain or fork a version. The update bound may equivalently use the maximum of the old and new support sizes, which differ by only a constant for one edit. In the electrical specialization, effective resistance, unit-demand voltages, and transfer currents use a constant number of inverse-entry queries. The parameter is the current deviation support: restoring an entry to its baseline value removes it from that support even after a long history of previous edits.

The contribution is the combination of a changing O(k)-vertex separator core, a logarithmic locator for arbitrary query vertices, and an expand/update/shrink procedure for the stored core inverse. The core is enlarged before an edit and reduced after it; the resulting immutable version is an ordinary finite value. No potential is reused across branches.

The construction uses established Schur-complement identities, low-rank inverse updates, Gaussian conditional independence, tree compression, and persistence. It claims no new matrix inversion identity, new principle of Kron reduction, new LCA algorithm, or universal superiority to every known dynamic matrix or graph oracle. The literature search did not identify the same complete exact, branchable, current-support contract. That negative search does not establish first publication or an optimal bound for the abstract problem.

## Established ingredients

**Persistence.** Driscoll, Sarnak, Sleator, and Tarjan establish the standard distinction between partial and full persistence and systematic techniques for persistent linked structures [dsst1989]. SchurPatch uses full persistence in this conventional sense: any retained version can be queried or edited. Its dense O(k^2)-word core arrays are freshly allocated when changed, so its space bound follows directly from the implementation rather than from a new persistence transformation.

**LCA and tree navigation.** Bender and Farach-Colton give linear-preprocessing, constant-query LCA algorithms [bender2000]. SchurPatch can use this standard interface; the simpler Euler-tour sparse-table implementation uses O(n log n) preprocessing and storage while retaining O(1) LCA queries. Neither preprocessing route is a contribution of this work. The snapshot-specific searches are predecessor/successor queries over only the O(k) core vertices, rather than searches through all n baseline vertices.

**Small electrical cores.** Koutis, Miller, and Peng use greedy elimination of degree-one and degree-two vertices in their Laplacian solver [kmp2011, Section 4]. Their discussion records the classical fact that a graph with n-1+j edges reduces to O(j) vertices and edges under these eliminations. Thus reducing a tree with a few extra edges to a small electrical core is established prior art. SchurPatch retains all active perturbation endpoints and their LCA closure, including a permanent root, so the same underlying tree-reduction principle is present explicitly.

**Schur complements and electrical equivalence.** Dörfler and Bullo study Kron reduction through the Schur complement of a graph Laplacian, including its algebraic, resistive, topological, and sensitivity properties [dorfler2013]. SchurPatch's exact elimination and effective-resistance preservation belong to this theory. In particular, eliminating irrelevant tree paths is not an approximation, and retaining a principal submatrix of an inverse after removing core vertices is the familiar inverse-of-Schur-complement identity.

**Low-rank updates.** The inverse-update mechanism is classical [sherman1950]. A conductance edit is rank one after grounding, and a symmetric edit supported on two matrix coordinates has rank at most two. SchurPatch applies these formulas to a current O(k)-vertex core; it does not improve dense low-rank algebra itself. The gain comes from the size and accessibility of the maintained core.

**Gaussian tree structure.** Exact local inference on singly connected Gaussian graphical models is established; Weiss and Freeman discuss this setting as the foundation for their analysis of Gaussian belief propagation on arbitrary topologies [weiss2001]. In SchurPatch's general SPD case, every eliminated tree component touches at most two retained vertices. If J is that one- or two-vertex boundary, the conditional coefficient row is

    h_x[J] = K0[x,J] (K0[J,J])^(-1),   K0 = A0^(-1).

Only a 1-by-1 or 2-by-2 system is solved once J has been located. For an arbitrary SPD precision matrix these coefficients may be signed and need not sum to one. The convex resistance-length interpolation formula belongs specifically to the electrical case. The archive proves its baseline kernel and update formulas directly; it does not infer a dynamic covariance-oracle theorem from the belief-propagation citation.

## Closest resistance-query structures

| Primary source | Relevant established result or design | Relation to SchurPatch |
|---|---|---|
| Liao, Pan, Li, and Wang, **TreeIndex** [treeindex2025] | Exact resistance labels on a graph decomposition: O(n h_G) labels, O(n h_G^2 d_max) construction, and O(h_G) single-pair query, with the paper's decomposition-height and degree parameters. Theorem 2.2 states a general harmonic/Schur decomposition of resistance and attributes it to their earlier work. | The closest exact-query antecedent found. Section 4.4 explicitly treats the algorithm as static and identifies efficient updates as a difficult extension. It does not state the current-support persistent bounds used here. |
| Durfee, Gao, Goranci, and Peng [durfee2018] | A dynamic Schur-complement representation for approximate all-pairs effective resistance in an unweighted undirected multigraph, with expected amortized sublinear update/query bounds against an oblivious adversary. | Establishes dynamic terminal resistance sparsifiers. The graph model is substantially broader; the result is approximate and not a fully persistent sparse-deviation oracle. |
| Liao, Li, Li, and Wang [liao2025dynamic] | Dynamic resistance indexing by maintaining random-walk and loop-erased-walk samples. The representation supports approximation through maintained samples instead of storing only numerical harmonic and Schur matrices. | A direct dynamic indexing antecedent. It does not provide the exact arithmetic, tree-baseline, current-support contract proposed here. |
| Liao, Xing, Li, and Wang, **Tree+DAG** [treedag2026] | Decomposes a tree-like periphery and a dense core, using deterministic Cholesky-based treatment of the periphery and a sampled approximation for the core. | A close conceptual precedent for a core/periphery resistance index. Its sampled core and static index formulation differ from SchurPatch's exact adaptive core inverse. |

These comparisons concern the stated models and operations. They do not imply that the broader approximate methods are inferior in their intended regimes. A dense or frequently changing graph may have k comparable to n or larger, where SchurPatch's quadratic dependence on k loses its intended advantage. Likewise, a graph with small treewidth can have many edges relative to every fixed tree, so small treewidth and small current deviation support are different parameters.

## Which asymptotic comparison is proved here?

Two useful comparator implementations follow directly from standard matrix formulas:

1. **Dense all-vertex inverse.** Store the complete n-by-n inverse. A constant-rank edit explicitly updates O(n^2) entries, and an inverse-entry query costs O(1). This has faster queries than SchurPatch but more expensive sparse-regime updates and per-version storage.
2. **Straightforward Woodbury correction.** Keep a dense correction of dimension O(k) over the perturbation coordinates, together with the baseline inverse oracle. Computing an arbitrary requested correction by explicit vector construction and dense quadratic/bilinear evaluation costs O(k^2), while a constant-size edit can maintain the correction in O(k^2) arithmetic work. SchurPatch replaces that dense query evaluation with sparse boundary coordinates and an O(log(k+2)) locator.

These are bounds for specified representations and algorithms, not lower bounds for all possible competitors. The second comparison isolates the intended improvement: a query need not pay for every active perturbation. With a constant number of boundary coefficients it reads only a constant number of entries from the O(k^2)-word core inverse.

The contribution also differs from statically materializing boundary coordinates for every one of the n baseline vertices. That route can make attachment lookup constant-time, but changing the active core may require changing an n-sized directory. SchurPatch computes an attachment from a small per-version directory instead. This is a tradeoff between shared baseline preprocessing, version size, query time, and update time.

## Scope qualifications

- Arithmetic-operation bounds assume exact field arithmetic. They do not treat arbitrarily large rational numbers as constant-cost bit strings; denominator and numerator growth must be accounted for in a bit-complexity analysis.
- The fixed baseline matrix and its kernel preprocessing are shared by all versions. Changing that baseline is outside the local-edit contract.
- A generic SPD update is admitted only when it preserves positive definiteness. Electrical updates must satisfy the corresponding conductance/connectivity contract stated in the paper.
- Forking a version is O(1), but storing many changed versions accumulates their fresh O(k^2) core storage. One live version's space is not the storage of an entire retained history.
- Building a state through an admissible sequence of k local changes costs O(k^3) by the simple implementation. This does not contradict the per-edit bound; a faster bulk constructor would be a separate result.
- No claim is made that the O(k^2) update bound is optimal. It is the cost of explicitly maintaining the dense core inverse.

## Verified primary reference list

1. **[dsst1989]** James R. Driscoll, Neil Sarnak, Daniel D. Sleator, and Robert E. Tarjan. *Making Data Structures Persistent*. Journal of Computer and System Sciences 38(1), 86-124, 1989. [Author-hosted paper](https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf). DOI: [10.1016/0022-0000(89)90034-2](https://doi.org/10.1016/0022-0000(89)90034-2).

2. **[bender2000]** Michael A. Bender and Martín Farach-Colton. *The LCA Problem Revisited*. LATIN 2000, Lecture Notes in Computer Science 1776, 88-94, 2000. DOI and publisher link: [10.1007/10719839_9](https://doi.org/10.1007/10719839_9).

3. **[kmp2011]** Ioannis Koutis, Gary L. Miller, and Richard Peng. *A Nearly-m log n Time Solver for SDD Linear Systems*. FOCS 2011 paper; [arXiv:1102.4842](https://arxiv.org/abs/1102.4842), version 4, 2011. [Full text](https://arxiv.org/pdf/1102.4842).

4. **[dorfler2013]** Florian Dörfler and Francesco Bullo. *Kron Reduction of Graphs With Applications to Electrical Networks*. IEEE Transactions on Circuits and Systems I: Regular Papers 60(1), 150-163, 2013. [Author-hosted paper](https://motion.me.ucsb.edu/pdf/2011d-db.pdf). DOI: [10.1109/TCSI.2012.2215780](https://doi.org/10.1109/TCSI.2012.2215780).

5. **[treeindex2025]** Meihao Liao, Yueyang Pan, Rong-Hua Li, and Guoren Wang. *Efficient Exact Resistance Distance Computation on Small-Treewidth Graphs: A Labelling Approach*. [arXiv:2509.05129](https://arxiv.org/abs/2509.05129), 2025; the arXiv record states acceptance at SIGMOD 2026. [Full HTML text](https://arxiv.org/html/2509.05129v1).

6. **[durfee2018]** David Durfee, Yu Gao, Gramoz Goranci, and Richard Peng. *Fully Dynamic Effective Resistances*. [arXiv:1804.04038](https://arxiv.org/abs/1804.04038), 2018.

7. **[liao2025dynamic]** Meihao Liao, Cheng Li, Rong-Hua Li, and Guoren Wang. *Efficient Index Maintenance for Effective Resistance Computation on Evolving Graphs*. Proceedings of the ACM on Management of Data 3(1), article 36, 1-27, 2025. DOI: [10.1145/3709686](https://doi.org/10.1145/3709686). [Author-hosted paper](https://ronghuali.github.io/PaperFiles/Efficient%20Index%20Maintenance%20for%20Effective%20Resistance%20Computation%20on%20Evolving%20Graphs.pdf).

8. **[treedag2026]** Meihao Liao, Bao Xing, Rong-Hua Li, and Guoren Wang. *Tree+DAG: An Efficient Index for Resistance Distance Computation on Core-Periphery Graphs*. Proceedings of the ACM on Management of Data 4(4), article 291, 1-27, September 2026. DOI: [10.1145/3837129](https://doi.org/10.1145/3837129). The publication date follows the primary PDF; some secondary indexes use a later conference year.

9. **[weiss2001]** Yair Weiss and William T. Freeman. *Correctness of Belief Propagation in Gaussian Graphical Models of Arbitrary Topology*. Neural Computation 13(10), 2173-2200, 2001. DOI: [10.1162/089976601750541769](https://doi.org/10.1162/089976601750541769). [Author publication listing](https://people.csail.mit.edu/billf/selectedPublications.html).

10. **[sherman1950]** Jack Sherman and Winifred J. Morrison. *Adjustment of an Inverse Matrix Corresponding to a Change in One Element of a Given Matrix*. The Annals of Mathematical Statistics 21(1), 124-127, 1950. DOI and publisher link: [10.1214/aoms/1177729893](https://doi.org/10.1214/aoms/1177729893).

The check used the cited primary papers, author-hosted copies, publication records, and targeted searches for exact dynamic resistance, small cycle-rank or feedback-edge oracles, tree covariance updates, and core/periphery resistance indexes. It is a focused related-work check, not an exhaustive bibliographic survey.
