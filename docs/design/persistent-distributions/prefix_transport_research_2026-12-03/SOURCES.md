# Sources and provenance

Prepared 3 December 2026. Repository files were inspected through the GitHub
connector. Public research sources were checked through web retrieval.
All implementation code in this package was written for this deliverable.
No external code package or imported exponent theorem is needed to run it.

## Pinned repository review

### Durable7

Revision: `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`.

- [README](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/README.md),
  blob `a8e25464f331843ffff78c4a2b03df86ef592d43`.
- [Frontier structure catalog](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/reference/frontier-structure-catalog.md).
- Relevant proposals reviewed for exact checkpoint deltas, contextual rank,
  lazy range actions, and monotone-action heaps.

Purpose: identify existing public operations, persistence contracts, and
possible overlap. The reviewed library is already broad; generic path
copying or a lazy tagged tree is not claimed as a new invention here.

### ProveIt

Revision: `0798ded600282085b8aa3df6e00bdca9f4d20da2`.

- [Design catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/0798ded600282085b8aa3df6e00bdca9f4d20da2/docs/design/README.md),
  blob `21da2d82f304b25d439a339e3768e3dfb88fe77c`.
- [ScaleSampleTree](https://github.com/VladimirReshetnikov/ProveIt/tree/0798ded600282085b8aa3df6e00bdca9f4d20da2/docs/design/persistent-collections/scale_sample_tree),
  README blob `abcacb5332031e81ce3d373038c479ab6c92c86a`.
- [Cactus transport sensitivity](https://github.com/VladimirReshetnikov/ProveIt/tree/0798ded600282085b8aa3df6e00bdca9f4d20da2/docs/design/transport-networks/cactus_transport_sensitivity),
  README blob `e8990c93426b68460193c5faf5e7e25d69cba80b`.

The catalog was examined across its families, including persistent
collections, cross-version inner products, range joins, string indexes,
tree inference, and transport networks. PrefixTransport does not import
their conditional fast-multiplication assumptions. ScaleSampleTree supplies
a close update workload; cactus sensitivity supplies nearby exact transport
work with a different sparse-balance scenario contract.

### Nearby unpublished workspace artifact

**RatioBridge: Edit-Sensitive Comparison and Maximal Coupling of Persistent
Discrete Distributions**, research draft prepared for Vladimir Reshetnikov,
3 December 2026.

Its implementation documentation was available in the research workspace.
No public URL was verified, and no copy is redistributed here.

| Reviewed item | SHA-256 |
|---|---|
| `RatioBridge/code/README.md` | `861799fb69e1ddcea6b692b2ff1d423646d91df8517c50f4e55ffa3ba9f10a40` |
| `RatioBridge/code/ratio_bridge.py` | `3130933eb4e647166be05ce608e1adf67b361702385dfc08445816975dd5f01e` |

The reviewed interface includes shared proportional blocks, pointwise
likelihood ratios, total variation, maximal categorical coupling, and a
likelihood spectrum. PrefixTransport credits this close representation.
Its new target is order-sensitive cumulative geometry and compact transport
dual certificates; evaluating a different pointwise f-divergence does not
recover these quantities.

## Primary mathematical and algorithmic references

1. **S. S. Vallender (1974)**, *Calculation of the Wasserstein Distance Between
   Probability Distributions on the Line*, Theory of Probability and Its
   Applications 18(4), 784–786, DOI
   [10.1137/1118101](https://doi.org/10.1137/1118101).
   [Publisher/author metadata and abstract](https://www.mathnet.ru/eng/tvp4387).
   Supports the classical W1/CDF-L1 identity; the package gives its own finite
   proof. Russian original appeared in 1973; the English version is 1974.

2. **G. J. Székely and M. L. Rizzo (2013)**, *Energy statistics: A class of
   statistics based on distances*, Journal of Statistical Planning and
   Inference 143(8), 1249–1272.
   [Article](https://www.sciencedirect.com/science/article/pii/S0378375813000633).
   [Author-hosted copy inspected](https://pages.stat.wisc.edu/~wahba/stat860/pdf4/Energy/JSPI5102.pdf).
   Equation in Section 2 gives twice integrated squared CDF difference as
   `2 E|X-Y| - E|X-X'| - E|Y-Y'|`. The paper explicitly fixes the squared
   energy convention.

3. **J. R. Driscoll, N. Sarnak, D. D. Sleator, and R. E. Tarjan (1989)**,
   *Making Data Structures Persistent*, JCSS 38(1), 86–124.
   [Author-hosted paper](https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf).
   Persistence and path copying are prior techniques, not this paper's novelty.

4. **D. dos Reis, P. Flach, S. Matwin, and G. Batista (2016)**,
   *Fast Unsupervised Online Drift Detection Using Incremental
   Kolmogorov–Smirnov Test*, KDD 2016, 1545–1554, DOI
   [10.1145/2939672.2939836](https://doi.org/10.1145/2939672.2939836).
   [Official conference PDF](https://www.kdd.org/kdd2016/papers/files/rpp0427-dos-reisA.pdf).
   Gives logarithmic updates with high probability and a constant-time
   maintained statistic. Sections 3.2 and 3.4 state the fixed sample-size
   ratio restriction. This prevents any claim here to the first fast dynamic
   KS structure; the interfaces differ.

5. **SciPy official documentation**:
   [wasserstein_distance](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.wasserstein_distance.html)
   and [energy_distance](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.energy_distance.html).
   Supports the weighted atomic-distribution interpretation and the
   distinction between squared CDF distance, energy distance, and the ordinary
   distribution-free Cramér–von Mises criterion. Our comparator charges only
   an already sorted CDF scan, not general-purpose sorting overhead.

## Additional primary sources screened

- Ramdas, García Trillos, and Cuturi, *On Wasserstein Two-Sample Testing and
  Related Families of Nonparametric Tests*, Entropy 19(2), 47 (2017):
  <https://www.mdpi.com/1099-4300/19/2/47>.
- Driemel, Monemizadeh, Oh, Staals, and Woodruff, *Range Counting Oracles for
  Geometric Problems*, SoCG 2025:
  <https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2025.42>.
  The approximation/range-oracle input contract differs from exact sharing.
- Searches also examined dynamic and streaming transport, compressed
  histograms, exact one-dimensional EMD, persistent Wasserstein structures,
  and interval reweighting. Results about persistence diagrams were
  distinguished from persistence of data structures.

## Novelty status

The reviewed sources did not yield the same combination of exact arbitrary
retained-pair queries, range multiplication, independent normalization, and
the edit-sensitive bound. Search absence is not proof of first publication.
The deliverable establishes the construction, its proofs, and its
asymptotic improvement over a named linear-scan comparator. It does not
assert a universal dynamic-OT lower bound or complete priority search.
