# Sources and research boundary

Research date: December 3, 2026, America/Los_Angeles.

## Repository sources actually reviewed

### Durable7

Repository snapshot:
[`6ca5902dba08d1b8eab5892274f8fcdf875ca73c`](https://github.com/VladimirReshetnikov/Durable7/tree/6ca5902dba08d1b8eab5892274f8fcdf875ca73c).

| File | Content blob | Relevance |
|---|---|---|
| [README](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/README.md) | `a8e25464f331843ffff78c4a2b03df86ef592d43` | Existing collection families, persistence and complexity contracts. |
| [Data-structure catalog](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/reference/data-structure-catalog.md) | `722fa3500e69f793480a4fc5226ca3a2f52b6a11` | Review of current operations and interfaces. |
| [Contextual-rank sequence](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/contextual-rank-sequence-2026-07-25.md) | `55220a73e840bffd9de21289b8291d5318ded809` | Existing lifted sequence summaries. |
| [Persistent run-delta vector](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/persistent-run-delta-vector-2026-07-29.md) | `af121d80f3432e6e53004e7b21c0701d9fd4363f` | Existing exact change/run indexes; distinct from ordered distribution comparison. |
| [Historical next-structures proposal](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/new-data-structures-2026-07-09.md) | `e52a1f2a97d530d85fd2e32f9784f03e9e98cf82` | Prior design directions and explicit baseline distinctions. |

### ProveIt

Repository snapshot:
[`080019946c7fbda1ad0ad6fb81b1fda2da331afd`](https://github.com/VladimirReshetnikov/ProveIt/tree/080019946c7fbda1ad0ad6fb81b1fda2da331afd).

| File | Content blob | Relevance |
|---|---|---|
| [Design index](https://github.com/VladimirReshetnikov/ProveIt/blob/080019946c7fbda1ad0ad6fb81b1fda2da331afd/docs/design/README.md) | `052af65a6fed7b58908d6641b34c78d415743edf` | Full index reviewed to avoid duplicating existing design families. |
| [RatioBridge paper](https://github.com/VladimirReshetnikov/ProveIt/blob/080019946c7fbda1ad0ad6fb81b1fda2da331afd/docs/design/persistent-collections/RatioBridge_2026-12-03/paper/ratio_bridge.tex) | `3d78b1aab63aead915bbd91ef1d3a4f15b7c57cf` | Closest predecessor: scalar/core handles, proportional frontier, edit-boundary bound, separable divergences and coupling. |
| [ScaleSampleTree paper](https://github.com/VladimirReshetnikov/ProveIt/blob/080019946c7fbda1ad0ad6fb81b1fda2da331afd/docs/design/persistent-collections/scale_sample_tree/paper/scale_sample_tree_paper.tex) | `a31fc51a735f5c88f49aad1e2f1c5af0e13de00e` | Prior persistent interval scaling and weighted sampling. |

The design-index review included its descriptions of APFT, SpineFingerTree,
AffineMerge, RatioBridge, MonotonePSQ, ScaleSampleTree, tree overlays, sparse
deviation indexes, and string-equivalence structures. Only the listed papers
and files were read in full; the package does not claim an audit of every
implementation in either repository.

## Primary external references

1. **Driscoll, Sarnak, Sleator and Tarjan (1989), Making Data Structures Persistent.**
   [Author PDF](https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf),
   [DOI](https://doi.org/10.1016/0022-0000(89)90034-2).
   Standard persistence background. Path copying is reused, not claimed as new.

2. **S. S. Vallander/Vallender (1973/1974), Calculation of the Wasserstein distance between probability distributions on the line.**
   [Primary record](https://www.mathnet.ru/eng/tvp4387),
   [DOI](https://doi.org/10.1137/1118101).
   Establishes W1 as the integral of absolute CDF difference. The paper supplies
   a self-contained finite-support proof as well.

3. **dos Reis, Flach, Matwin and Batista (KDD 2016), Fast Unsupervised Online Drift Detection Using Incremental Kolmogorov–Smirnov Test.**
   [Proceedings PDF](https://www.kdd.org/kdd2016/papers/files/rpp0427-dos-reisA.pdf),
   [DOI](https://doi.org/10.1145/2939672.2939836).
   A changing maintained sample pair supports logarithmic updates with high
   probability and constant-time KS reads. CDFBridge does not improve that
   maintained-pair read; its pair is selected from retained versions at query time.

4. **Gushchin and Borzykh (2017), Integrated quantile functions: properties and applications.**
   [Primary full text](https://www.vmsta.org/journal/VMSTA/article/99/text),
   [DOI](https://doi.org/10.15559/17-VMSTA88).
   Integrated distributions, stop-loss transforms, and stochastic-order context.

5. **SciPy developers, official `scipy.stats.wasserstein_distance` documentation.**
   [Documentation](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.wasserstein_distance.html).
   Weighted discrete W1 and the CDF formula. For the presorted common-support
   model, the paper compares against a linear scan, not repeated sorting.

## Novelty assessment

The proposed contribution is an exact ordered extension of proportional
sharing: spatial prefix moments and a carry-aware query for W1, CDF losses,
integrated-CDF extrema and stochastic orders. The strict-crossing count is
needed to preserve the predecessor's edit-sensitive asymptotic query bound.
This is more than applying a separable scalar kernel to a likelihood quotient:
the geometry and cumulative incoming mass affect every region's answer.

Targeted primary-source searches covered exact/dynamic/one-dimensional
Wasserstein and earth-mover distance, versioned distribution comparisons,
structural sharing, dynamic KS and stochastic-order algorithms. They did
not locate this complete interface and bound. This is not a proof of global
priority. The paper claims a scoped design and explicitly named asymptotic
separations, and does not claim universal superiority over all transport indexes.

No external implementation is copied into this package. No recent unproved
theorem from the wider ProveIt theorem collection is used as an assumption.
