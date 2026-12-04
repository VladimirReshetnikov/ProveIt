# Source review and contribution boundary

Research date: December 3, 2026.

## Scope

The proposed contribution is a concrete persistent likelihood-pair index with an executable coordinate sampler and bounds in the number of distinct normalized pair states. The searched literature did not reveal this complete interface. This is not a certification of worldwide novelty. The component techniques have clear prior art.

The proven comparisons concern explicit scanning, the supplied RatioBridge's contiguous occurrence representation, and a separate threshold pass through a compiled graph. They do not establish a lower bound against every possible weighted-diagram implementation.

## Repository evidence

### Durable7

Repository revision: `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`.

Reviewed sources included the README, data-structure and frontier catalogs, and proposals for checkpoint/delta and ancestry structures. The repository already contains persistent maps and sets, range actions, structural difference, exact dirty-run tracking, contextual sequences, and authenticated synchronization.

- [Repository](https://github.com/VladimirReshetnikov/Durable7)
- [Pinned README](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/README.md)

No repository files were changed.

### ProveIt design catalog and RatioBridge

Reviewed catalog README blob: `02afdd22b2b1ce6e70eab0427bafba0fcc719ad3`.

Repository head read during the review: `943cd274e3ec138f558a95716d32e98b5759ccf2`.

Relevant source:

`docs/design/persistent-distributions/RatioBridge_2026-12-03/paper/ratio_bridge.tex`

Source blob: `3d78b1aab63aead915bbd91ef1d3a4f15b7c57cf`.

- [Design catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/design)
- [RatioBridge source](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/persistent-distributions/RatioBridge_2026-12-03/paper/ratio_bridge.tex)

RatioBridge already supports proportional interval quotients, all-threshold hockey-stick queries, and threshold residual sampling. Its paper explicitly treats pointer identity as a sufficient proportionality certificate and bounds preparation by the actual synchronization traversal or edit history. It coalesces contiguous proportional occurrences. LikelihoodDAG's comparison is about shared normalized states across scattered occurrences, not the first availability of those probability operations.

The catalog review also covered its distribution, persistent-collection, string, sequence, and sparse-deviation families. No repository files were changed.

## Established ingredients

| Ingredient | Primary source | Relevance |
| --- | --- | --- |
| Normalized operation cache and weighted sharing | Sanner and McAllester, IJCAI 2005 | Same-node shortcuts and relative-scale caching are inherited. |
| Canonical weighted normalization | Fargier, Marquis, Schmidt, IJCAI 2013 | Canonical weighted cores are established. |
| Conditional probability graphs | Jaeger, 2004 | Probability-normalized graph representation and inference predate this proposal. |
| Likelihood sufficient statistic / binary risk | Reid and Williamson, JMLR 2011 | Statistical meanings and Bayes identities are inherited. |
| Whole hockey-stick curve | Doroshenko et al., PoPETs 2022 | The threshold spectrum is an established statistical object. |
| Reverse edge and path probabilities | Bengio et al., JMLR 2023 | Backward probabilities proportional to incoming flow are established. |
| Linear-preparation alias tables | Vose, 1991 | Constant structural cost per incoming-edge draw. |
| Compilation reused for exact sampling | WAPS, TACAS 2019; DPSampler, IJCAI 2022 | The general compile-and-sample architecture is established. |

### Bibliographic details and verified locations

1. **Scott Sanner and David McAllester.** *Affine Algebraic Decision Diagrams (AADDs) and their Application to Structured Probabilistic Inference.* IJCAI 2005, pp. 1384–1389. [Official paper](https://ijcai.org/proceedings/2005/181). Section 4.2 and Table 1 normalize Apply-cache keys; Theorem 5.2 gives exponential advantages over ordinary ADDs. The proposal's parameter `lambda=a/(a+b)` is a convenient reparameterization of relative scale, not a new general caching principle.

2. **Hélène Fargier, Pierre Marquis, Nicolas Schmidt.** *Semiring Labelled Decision Diagrams, Revisited: Canonicity and Spatial Efficiency Issues.* IJCAI 2013, pp. 884–889. [Official paper](https://ijcai.org/proceedings/2013/136). Canonical multiplicative weighted diagrams are part of the inherited foundation.

3. **Manfred Jaeger.** *Probabilistic Decision Graphs—Combining Verification and AI Techniques for Probabilistic Inference.* IJUFKS 12, 19–42, 2004. [Author's conference precursor](https://people.cs.aau.dk/~jaeger/publications/PGM02.pdf). Supports the probability-graph background.

4. **Mark D. Reid and Robert C. Williamson.** *Information, Divergence and Risk for Binary Experiments.* JMLR 12, 731–817, 2011. [Official paper](https://www.jmlr.org/papers/v12/reid11a.html). Relates likelihood-based risk, ROC curves, and divergences.

5. **Vadym Doroshenko, Badih Ghazi, Pritish Kamath, Ravi Kumar, Pasin Manurangsi.** *Connect the Dots: Tighter Discrete Approximations of Privacy Loss Distributions.* PoPETs 2022(4), 552–570. [Publisher](https://petsymposium.org/popets/2022/popets-2022-0122.php). Sections 2.1 and 2.4 cover the whole hockey-stick curve and likelihood/privacy-loss distribution. The present index is exact for the supplied finite pair; it does not establish a differential-privacy guarantee for a whole mechanism.

6. **Yoshua Bengio, Salem Lahlou, Tristan Deleu, Edward J. Hu, Mo Tiwari, Emmanuel Bengio.** *GFlowNet Foundations.* JMLR 24(210), 1–55, 2023. [Official paper](https://jmlr.org/papers/v24/22-0364.html). Definition 12, equations (16)–(17), and Proposition 16 give forward/backward flow probabilities and path factorization. The reverse identity used here is that known conditional-flow construction. No training is used: all flows are computed exactly.

7. **Michael D. Vose.** *A Linear Algorithm for Generating Random Numbers with a Given Distribution.* IEEE TSE 17(9), 972–975, 1991. [DOI](https://doi.org/10.1109/32.92917). Exact rational versions of its alias tables support the structural sampling bound.

8. **Rahul Gupta, Shubham Sharma, Subhajit Roy, Kuldeep S. Meel.** *WAPS: Weighted and Projected Sampling.* TACAS 2019, LNCS 11427, 59–76. [Author PDF](https://www.cs.toronto.edu/~meel/Papers/tacas19.pdf). Section 4 separates compilation, annotation, and sampling, including reuse for conditioned sampling.

9. **Jeffrey M. Dudek, Aditya A. Shrotri, Moshe Y. Vardi.** *DPSampler: Exact Weighted Sampling Using Dynamic Programming.* IJCAI 2022, 1795–1803. [Official paper](https://ijcai.org/proceedings/2022/250). Exact sampling on a compiled tree of ADDs is another relevant baseline.

## Nearby work and remaining review limits

Google's `dp_accounting/pld/pld_pmf.py` implements the upper-suffix minus threshold-times-lower-suffix identity. The GitHub connector review recorded file blob `152557e04a456be32d7755094017f6109bf31b85` at [the original source](https://github.com/google/differential-privacy/blob/main/python/dp_accounting/dp_accounting/pld/pld_pmf.py). This is a file hash, not a repository commit. The inspected routine does not retain a map to original outcomes.

Oakley, Holtzen, and Oprea's [2024 weighted-model-counting privacy work](https://arxiv.org/html/2402.16982v1) computes likelihood-ratio maxima with compact representative assignments; the inspected algorithm does not specify this residual sampler. [Holtzen, Millstein, and Van den Broeck](https://proceedings.mlr.press/v115/holtzen20a.html) study orbit-based inference and sampling, showing that sampling a quotient class and lifting it is a broader established idea.

A recent related preprint is **Bhattacharyya, Cormode, Fu, and Meel, Total Variation Distance Estimation through Domain Reduction**, [arXiv:2609.18707](https://arxiv.org/abs/2609.18707). Its primary indexed abstract and [author publication page](https://www.dcs.warwick.ac.uk/~u2470130/publications/) describe relative approximation for mixtures of product distributions and structured circuits. Full direct arXiv retrieval was unavailable in this session; the paper makes no detailed comparison against that preprint. It should be checked before a publication submission.

Searches covered decision diagrams, likelihood ratios, hockey-stick/privacy-loss distributions, threshold and residual sampling, reverse DAG paths, weighted automata, probabilistic circuits, and lifted sampling. A finite search cannot rule out equivalent combinations under other terminology.

## The precise proposed advance

Threshold reweighting is constant inside each terminal class. Therefore one set of reverse conditional tables works at every threshold. The compiled normalized pair graph supplies both the likelihood masses and the original-coordinate occurrence information. Combining that observation with the persistent interface yields the stated `S`-sensitive construction, space, and query bounds.

This is a mathematically proved specialized design with a tested reference implementation. Its worldwide novelty remains unverified.

