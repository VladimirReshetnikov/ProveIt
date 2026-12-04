# Sources and research provenance

Accessed December 3, 2026 (America/Los_Angeles). GitHub sources were read through the selected GitHub connection. Public papers were checked against author/publisher sources. No repository was modified.

## Supplied repositories

- [Durable7](https://github.com/VladimirReshetnikov/Durable7), inspected commit `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`. Relevant documents: root README; `docs/reference/frontier-structure-catalog.md`; range-update sequence, monotone-action heap, priority search queue, and checkpoint-differential proposals. These rule out claiming ordinary lazy actions or persistence as new.
- [ProveIt design catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/design), inspected README blob `28f99c6a4526a74f2fb099c7f0b8f2bd24cbb64f`. Repository head observed during work: `6b7d45bcbdb627e157ccb140e7a5ea60baadcc60`. The catalog covers many overlapping designs; no theorem imported from it is needed by the new proofs.
- [MonotonePSQ](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/design/persistent-collections/monotone_psq), inspected paper blob `a3b7c04f2fa6d3e7b4694b66fe0f9e83727f999b`. It already provides lazy range-priority transforms and supplied-threshold extraction. TurnoverTree adds an explicitly maintained cardinality boundary and final-turnover-sensitive repair.
- [Persistent distributions](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/design/persistent-distributions): ScaleSampleTree and RefreshTree address independent samples. This artifact's sample is a fixed-cardinality subset under successive PPS.

## Primary published sources

1. Frederickson (1993), **An Optimal Algorithm for Selection in a Min-Heap**. [DOI](https://doi.org/10.1006/inco.1993.1030).
2. Kaplan, Kozma, Zamir, Zwick (2019), **Selection from Heaps, Row-Sorted Matrices, and X+Y Using Soft Heaps**. [Publisher and open PDF](https://drops.dagstuhl.de/entities/document/10.4230/OASIcs.SOSA.2019.5). Supplies the O(q) implicit binary-heap selection primitive, not a TurnoverTree-specific routine.
3. Cohen, Cormode, Duffield, Lund (2016), **On the Tradeoff between Stability and Fit**. [DOI](https://doi.org/10.1145/2963103), [author manuscript](https://wrap.warwick.ac.uk/id/eprint/133208/1/WRAP-on-tradeoff-stability-fit-Cormode-2014.pdf). Section 5.1 gives the known in/out heap top-k maintenance mechanism.
4. Sheng, Tao (2012), **Dynamic Top-K Range Reporting in External Memory**. [Author PDF](https://www.cse.cuhk.edu.hk/~taoyf/paper/pods12-topk.pdf). Includes the classical RAM priority-search-tree plus heap-selection baseline. Do not interpret this work as a first top-k range-reporting data structure.
5. Rahul, Tao (2022), **Generic Techniques for Building Top-k Structures**. [DOI](https://doi.org/10.1145/3546074), [author PDF](https://www.cse.cuhk.edu.hk/~taoyf/paper/talg22.pdf). General top-k/reporting reductions are established.
6. Yi, Yu, Yang, Xia, Chen (2003), **Efficient Maintenance of Materialized Top-k Views**. [Author PDF](https://cse.hkust.edu.hk/~yike/topk/icde03.pdf). Prior work on maintaining ranked views under point updates.
7. Efraimidis, Spirakis (2006), **Weighted Random Sampling with a Reservoir**. [DOI](https://doi.org/10.1016/j.ipl.2005.11.003). Established random-priority weighted reservoirs.
8. Cohen, Kaplan, Sen (2009), **Coordinated Weighted Sampling for Estimating Aggregates Over Multiple Weight Assignments**. [Primary PDF](https://www.vldb.org/pvldb/vol2/vldb09-93.pdf). Establishes coordinated random priorities across assignments.
9. Shi, Zhao, Peng, Li, Phillips (2021), **At-the-time and Back-in-time Persistent Sketches**. [Author PDF](https://users.cs.utah.edu/~benwei/assets/papers/ATTP_sigmod21.pdf). Temporal persistent sketches and sampling; distinguish arbitrary branching and interval score actions.
10. Huebschle-Schneider, Sanders, **Parallel Weighted Random Sampling**. [DOI](https://doi.org/10.1145/3549934). Efficient fresh sampling prevents claiming a blanket improvement over fresh sampling methods.

## Search boundaries

The targeted search also considered range-add top-K implementations, persistent reservoirs, conditional-Poisson sampling, survey sample coordination, and generic top-k transformations. The unused conditional-Poisson direction was deliberately abandoned: its law differs from successive PPS and product-tree samplers are already known.

No exact match to the full fixed-universe, branching-persistent, affine-range-action, maintained-cardinality, final-turnover-sensitive contract was located. This is a limited search result, not a certificate of historical novelty. The proposed proofs are self-contained except for standard linear selection, lazy trees, and the explicitly cited heap-selection primitive. The new tanh sensitivity proof was independently checked algebraically and against exact finite probability calculations.
