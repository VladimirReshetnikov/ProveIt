# Source and novelty audit

Research date: December 1, 2026 (America/Los_Angeles).

## What this audit establishes

This is a targeted comparison with the supplied theorem collection and selected primary literature. It records sources actually consulted and separates the present derivations from their established ingredients. It is not a comprehensive literature review, independent verification of every source theorem, or certification of historical priority.

The exact finite-power tree formula, the residue-dependent polynomial prefactor, the resulting strict catalytic endpoint, and the explicit sparse equal-flattening family were not found in the inspected catalog entries or targeted searches. The appropriate claim is that these are new derivations relative to the sources examined. Whether any equivalent statement already appears elsewhere remains open to further bibliographic review.

The user's requested assumption that the supplied source results are correct is retained. The finite-power tree theorem and its elementary asymptotic and catalytic consequences have proofs in the accompanying manuscript that do not require the recent Euclidean-spectrum theorem. The identification of the path's optimal dual functional with a Euclidean placement does use that theorem. The minimal tree-edge spectrum consequence also uses the classical subrank duality stated by Christandl, Vrana, and Zuiddam.

## Repository snapshots and actual coverage

The ProveIt snapshot used for the final comparison is commit [6ee205ce2636c248ea890be0ad3e5148d2a14417](https://github.com/VladimirReshetnikov/ProveIt/tree/6ee205ce2636c248ea890be0ad3e5148d2a14417/docs/theorems). Its [README](https://github.com/VladimirReshetnikov/ProveIt/blob/6ee205ce2636c248ea890be0ad3e5148d2a14417/docs/theorems/README.md) describes 150 packages and 1,110 extracted theorem, proposition, and corollary statements. The complete [RESULTS.md](https://github.com/VladimirReshetnikov/ProveIt/blob/6ee205ce2636c248ea890be0ad3e5148d2a14417/docs/theorems/RESULTS.md) was obtained and searched for relevant tensor terminology; selected matching entries were then read. Downloading this index does not mean that all 150 packages' proofs were reviewed.

The repository changed during the research session from an initial 144-package, 1,042-statement snapshot. The six newly appearing packages were checked by their catalog headings and targeted term searches. Their subjects were Hurwitz dessins, nilpotent representation gaps, prime-splitting fluctuations, collision laws, elliptic rank fluctuations, numerical-range trace formulas, matrix currents, and observation budgets on trees. None supplied a matching subrank statement. The three tensor packages compared below had identical source blob hashes in both inventories.

The recursive directory inventories for both the packages and the web catalog were obtained. The [web catalog README](https://github.com/VladimirReshetnikov/ProveIt/blob/6ee205ce2636c248ea890be0ad3e5148d2a14417/docs/theorems/web/README.md) lists, among its contents, 375 OpenAI families and 730 OpenAI statement files. The entire web corpus was not read. The seven statement files in [family 379](https://github.com/VladimirReshetnikov/ProveIt/tree/6ee205ce2636c248ea890be0ad3e5148d2a14417/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its) were consulted, with detailed attention to entry 379.1.

The web catalog pins the relevant upstream OpenAI work to commit [3344da59991ed94f9ba711217b29c1d760badfa6](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026). This is the reproducible upstream version used in the source manifest.

The manifest in sources.json records exact repository paths, immutable commit URLs, available blob hashes, and the scope of each consultation. No third-party manuscript full text is reproduced in this audit.

## The supplied sources most relevant to the results

### Euclidean geometry in the asymptotic spectrum of tensors

[Catalog entry 379.1](https://github.com/VladimirReshetnikov/ProveIt/blob/6ee205ce2636c248ea890be0ad3e5148d2a14417/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.1-euclidean-geometry-in-the-asymptotic.md) supplies the statements used here: Euclidean wire prices, the mean-width price of a common diagonal label, compatible spectral points, and their direct-sum and tensor-product behavior. The relevant upstream source locations are [build/intro.tex](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex) and [build/ew.tex](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/ew.tex). These are prior results, not contributions of this package. The present application places the vertices of a path on a line whose successive gaps are the variables in the convex dual formula.

### The exact asymptotic sum formula for matrix multiplication

The full source of [asymptotic_sum_formula/paper/paper.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/6ee205ce2636c248ea890be0ad3e5148d2a14417/docs/theorems/packages/asymptotic_sum_formula/paper/paper.tex) was consulted. It evaluates rectangular asymptotic rank and the asymptotic rank of direct sums of matrix-multiplication tensors by a curved-simplex optimization. This is a close methodological antecedent involving direct sums and spectral optimization. Its stated invariant is asymptotic rank; no finite-power tree subrank or partition-rank equality was found.

### Partially transposed rank allocation

The full source of [partial_transpose_rank/paper.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/6ee205ce2636c248ea890be0ad3e5148d2a14417/docs/theorems/packages/partial_transpose_rank/paper.tex) was consulted. Its main results concern decomposition into permitted flattening types, rank-budget frontiers, and Euclidean sign-vector obstructions. They do not state the full-direct-sum tree extraction formula developed here.

### Simultaneous crossing decompositions

The catalog statements and main source of [simultaneous_crossing_law_2026-11-30/paper.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/6ee205ce2636c248ea890be0ad3e5148d2a14417/docs/theorems/packages/simultaneous_crossing_law_2026-11-30/paper.tex) were consulted. Its results concern simultaneous crossing decompositions and weighted flattening-rank costs. The included section files were not all read. No matching tree subrank formula was located in the statements examined.

A case-insensitive search of the complete latest RESULTS.md found no occurrence of “subrank.” This is useful evidence about the index's stated results, not proof that the concept cannot occur elsewhere in the repository.

## Established ingredients and close external work

### Naslund: diagonal partition rank

Eric Naslund, *The Partition Rank of a Tensor and k-Right Corners in* \(\mathbb F_q^n\), Journal of Combinatorial Theory, Series A 174 (2020), 105190; [arXiv:1701.04475v3](https://arxiv.org/html/1701.04475v3), [DOI](https://doi.org/10.1016/j.jcta.2019.105190).

Lemma 11 states that a diagonal tensor with h nonzero diagonal entries has partition rank h over any field. This was read in the primary HTML text. It is the essential established upper-bound ingredient in the manuscript's sandwich argument. The definitions of partition rank and this diagonal lemma are credited to Naslund.

### Strassen duality as stated by Christandl–Vrana–Zuiddam

Matthias Christandl, Péter Vrana, and Jeroen Zuiddam, *Universal Points in the Asymptotic Spectrum of Tensors*, STOC 2018, 289–296; [primary PDF](https://ir.cwi.nl/pub/27873/27873.pdf), [DOI](https://doi.org/10.1145/3188745.3188766).

Section 1.2, Theorem 1.1, and the subrank consequence on printed pages 290–291 were read. They state Strassen's classical spectral duality and the formula expressing asymptotic subrank as a minimum over global spectral points. This is the additional imported ingredient in the minimal tree-edge spectrum deduction.

### Vrana–Christandl: product networks and minimum cuts

Péter Vrana and Matthias Christandl, *Entanglement Distillation from Greenberger-Horne-Zeilinger Shares*, Communications in Mathematical Physics 352 (2017), 621–627; [arXiv:1603.03964v2](https://arxiv.org/html/1603.03964v2), [DOI](https://doi.org/10.1007/s00220-017-2861-6).

Theorem 1 gives the optimal asymptotic SLOCC extraction rate for a product of hyperedge GHZ resources in terms of the minimum bipartite log rank. The final discussion extends the setting to nonuniform local alphabet sizes. The theorem and its discussion were read. Thus the product-network minimum-cut principle is established prior work. The present finite theorem concerns coherent full direct sums of tree networks and obtains equality at every tensor power.

### Derksen–Makam–Zuiddam: subrank is not generally additive

Harm Derksen, Visu Makam, and Jeroen Zuiddam, *Subrank and Optimal Reduction of Scalar Multiplications to Generic Tensors*; [arXiv:2205.15168v2](https://arxiv.org/abs/2205.15168v2), [journal version](https://doi.org/10.1112/jlms.12963).

The abstract, introduction, and nonadditivity result in Section 5 were consulted. Generic tensors provide large separations between subrank and several rank parameters, and subrank is not additive under arbitrary direct sums. Consequently neither “subrank differs from flattening data” nor “direct sums can increase extraction” is a new general phenomenon. The manuscript proves a special exact equality for tree blocks rather than assuming additivity.

### Chen and coauthors: powers imply catalytic conversion

Lin Chen, Eric Chitambar, Runyao Duan, Zhengfeng Ji, and Andreas Winter, *Tensor Rank and Stochastic Entanglement Catalysis for Multipartite Pure States*, Physical Review Letters 105 (2010), 200501; [arXiv:1003.3059v3](https://arxiv.org/abs/1003.3059v3), [primary PDF](https://arxiv.org/pdf/1003.3059), [DOI](https://doi.org/10.1103/PhysRevLett.105.200501).

Lemma 9 and Theorem 10 were read. They establish that a successful conversion of equal tensor powers yields a catalytic conversion, using a direct sum of intermediate products. The manuscript's positive catalytic construction is this established argument, specialized to a diagonal target and written algebraically over any field. The proposed refinement is the strict exclusion of the critical endpoint for the particular switch family.

### Shekhar–Elkouss: flagged mixed Bell networks

Shashank Shekhar and David Elkouss, *An Entanglement Monotone for GHZ Distillation*, [arXiv:2611.37558v1](https://arxiv.org/abs/2611.37558v1), November 27, 2026; [consulted PDF](https://borowiecki.dev/pdf/2611.37558).

Section 7, especially Theorem 7.1 and the AB/BC example in Section 7.2, was read. It evaluates GHZ distillation from locally flagged classical mixtures of Bell networks using average edge supplies and fractional spanning-tree capacity. Complementary disconnected configurations already exhibit pooling activation there. The present objects are coherent pure tensors with a full local direct-sum label; the allowed maps are arbitrary local linear restrictions with exact output. They should not be interpreted as the same classical mixtures or as deterministic LOCC capacity statements.

### Additional context consulted

Matthias Christandl's review, [*The tensor as an informational resource*](https://academic.oup.com/pnasnexus/article/3/9/pgae254/7701292), PNAS Nexus 3 (2024), pgae254, was consulted for graph tensors, direct sums, and tensor resource language. These frameworks and the use of type blocks are established.

Huanyi Zhou's preprint, [*Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds*](https://hub.valency.io/works/W_h3r52dg7), version 3, November 14, 2026, was consulted for its weighted-graph discussion and Appendix B. That appendix states the graph-product minimum-cut subrank law over every field. Its treatment of partial direct sums does not supply the finite full-direct-sum tree formula identified here. The full preprint was not independently audited.

### Vrana–Zuiddam: noncrossing spectral functionals

Péter Vrana and Jeroen Zuiddam, [*The asymptotic spectrum of tensors is connected*](https://arxiv.org/html/2611.34664v1), arXiv:2611.34664v1, November 25, 2026.

Theorem 1.9/6.8 and Corollary 6.15 provide global complex spectral points for noncrossing cuts and evaluate them on graph tensors. Taking the cuts obtained by deleting tree edges already realizes every tree-edge simplex point over the complex numbers. This implication is our inference from those statements. The all-field singleton-cut interpolation theorem in Section 4.8 was also consulted. The abstract of [Botero and coauthors' earlier related paper](https://arxiv.org/abs/2604.18283v2) was read as an additional pointer, without a full proof audit.

## Precise separation of the proposed contributions

Let \(G_T(q_j)\) be a product of wires on a common finite tree T, and let
\(X=\bigoplus_j a_jG_T(q_j)\), with every direct-sum label present at every party.

1. **Exact finite-power formula.** For every n and every field, the manuscript proves
   \[
   Q(X^{\otimes n})=\operatorname{PR}(X^{\otimes n})
   =\sum_{n_1+\cdots+n_s=n}
     \binom{n}{n_1,\ldots,n_s}
     \prod_j a_j^{n_j}\,
     \min_{e\in E(T)}\prod_jq_{je}^{n_j}.
   \]
   This is the central exact statement being proposed. The lower and upper bounds agree separately on every sequence block, so it does not require general subrank additivity. Entropy maximization and its convex dual are consequences of this formula. A product-network asymptotic minimum-cut theorem alone does not state the finite equality.

2. **Sharp polynomial prefactor and delayed activation.** For the uniform edge switch
   \(X_{T,q}=\bigoplus_{e\in E(T)}W_e(q)\), with m edges, m at least two, and q at least two, the proposed analysis refines the exponential rate \(m q^{1/m}\) to a positive residue-dependent constant times
   \[
   (m q^{1/m})^n n^{-(m-1)/2}
   \]
   as \(n\) tends to infinity in each residue class modulo m. The exact formula also specifies the first power at which the wire dimensions improve the yield beyond the direct-sum label contribution. The searched sources did not provide these finite-power values or this prefactor for the full-direct-sum family. Standard multinomial estimates and Stirling's formula are ingredients, not new methods.

3. **Strict catalytic endpoint.** For every positive integer s, the manuscript proposes the exact value
   \[
   Q_{\mathrm{cat}}(X_{T,q}^{\otimes s})
   =\left\lceil(mq^{1/m})^s\right\rceil-1.
   \]
   The point requiring an extra proof is exclusion of equality when the exponential limit is an integer. The vanishing normalized partition rank supplied by the prefactor excludes that endpoint even for an arbitrary fixed nonzero finite catalyst. The existence of catalysts below the endpoint uses the established powers-to-catalyst construction. No claim of a new general catalytic construction is made.

4. **An explicit sparse family with identical flattenings at every power.** The manuscript gives two 0/1 tensors in the same \((q+1)\times(2q)\times(q+1)\) space, each with exactly \(2q\) nonzero coefficients. Their three bipartition ranks are \((q+1,2q,q+1)\), and therefore match at every tensor power. One has \(Q(Y^{\otimes n})=(q+1)^n\); the other is the two-edge switch, with the exact finite formula and asymptotic subrank \(2\sqrt q\). The specific contribution is this sparse, characteristic-independent, exactly evaluable pair and its asymptotic and catalytic consequences. The broad fact that flattening ranks are insufficient to characterize tensor extraction is prior knowledge.

5. **A uniform all-field deduction of the minimal tree-edge spectrum.** The manuscript shows that the coordinatewise minimal attainable vectors \((\log_2 F(W_e(2)))_{e\in E}\), with F ranging over global spectral points, form exactly the edge simplex. The proof combines the new finite formula with classical subrank duality. The complex-field existence statement is already a consequence of the noncrossing-functional work above, so the package presents a uniform all-field derivation and explicit boundary characterization rather than claiming a first complex spectral realization. This theorem does not prescribe all nonedge distances or classify the entire spectrum.

The proposed results are presented with complete mathematical proofs and computational checks in the accompanying files. This audit does not replace proof checking and makes no claim that targeted search establishes publication priority.

## Search record and limits

Searches used two web search systems and included these combinations:

- tensor subrank, direct sum, EPR;
- tensor subrank, tree;
- GHZ, direct sum, graph, distillation;
- subrank, direct sums of matrices;
- subrank, edge, switch;
- subrank, partition rank, tree;
- asymptotic subrank, locally orthogonal;
- subrank, direct sum, entropy, graph tensors;
- partition rank, direct sum, tree tensor;
- GHZ, coherent switch, entanglement tree;
- asymptotic subrank, minimum cut, sum;
- catalytic subrank;
- tensor catalysis subrank;
- GHZ catalyst SLOCC direct sum;
- subrank polynomial catalytic.
- asymptotic spectrum tree tensors edge simplex;
- spectral points tree wire;
- quantum functionals bipartitions.

The search found the close antecedents listed above but did not locate the proposed exact finite formula, its switch prefactor, the strict endpoint evaluation, or the displayed sparse pair. Terminology varies across algebraic complexity and quantum information; relevant work may use different language or may not be indexed. A stronger novelty claim would require a broader review and subject-expert assessment.

