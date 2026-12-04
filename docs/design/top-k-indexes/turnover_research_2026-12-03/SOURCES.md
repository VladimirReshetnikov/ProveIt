# Source provenance and bibliography

Reviewed on December 3, 2026. Repository material is pinned below so later changes do not alter the comparison. These sources motivated or delimit the construction; no third-party source code is copied into this package.

## Repository snapshots

**Durable7:** revision `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`.

- [Data-structure catalog](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/reference/data-structure-catalog.md) and [book source](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/book/durable7-data-structures.tex): establish the existing persistent collections, keyed priority-search queue, and sequence interfaces.
- [Monotone-action heap proposal](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/persistent-monotone-action-heap-2026-07-29.md) and [Python implementation](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/Python/src/durable7/finger_tree/persistent_monotone_action_heap.py): whole-heap monotone priority actions are existing functionality.
- [Range-update sequence implementation](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/Python/src/durable7/finger_tree/range_update_sequence.py): existing logarithmic lazy interval actions; lazy propagation itself is not the proposed contribution.

**ProveIt:** revision `90e8198f511d06df13e8215d95d75074c280bbe0`.

- [Design catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/90e8198f511d06df13e8215d95d75074c280bbe0/docs/design/README.md): inventory used to avoid repeating recent designs. Its entries are research proposals, not repository-certified formal proofs.
- [MonotonePSQ paper](https://github.com/VladimirReshetnikov/ProveIt/blob/90e8198f511d06df13e8215d95d75074c280bbe0/docs/design/persistent-collections/monotone_psq/paper/monotone_psq_paper.tex): the closest primitive-level antecedent, combining key-range priority actions and cached extrema/threshold extraction. It does not state this maintained-size selection transaction contract.
- [ScaleSampleTree](https://github.com/VladimirReshetnikov/ProveIt/blob/90e8198f511d06df13e8215d95d75074c280bbe0/docs/design/persistent-distributions/scale_sample_tree/paper/scale_sample_tree_paper.tex) and [RefreshTree](https://github.com/VladimirReshetnikov/ProveIt/blob/90e8198f511d06df13e8215d95d75074c280bbe0/docs/design/persistent-distributions/RefreshTree_research_2026-12-03/paper/refreshtree.tex): distinguish weighted draws and independent sample-pool refresh from maintaining one fixed-size sample without replacement.

## Primary literature

1. **Driscoll, Sarnak, Sleator, Tarjan (1989), “Making Data Structures Persistent.”** [Author-hosted paper](https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf). Supports the established persistence background; persistence and path copying are not new claims.

2. **Hinze (2001), “A Simple Implementation Technique for Priority Search Queues.”** [Author technical report](https://www.cs.ox.ac.uk/people/ralf.hinze/publications/UU-CS-2001-09.pdf). Antecedent for combining keyed search with priority access.

3. **Blum, Floyd, Pratt, Rivest, Tarjan (1973), “Time Bounds for Selection.”** [Author-hosted paper](https://people.csail.mit.edu/rivest/pubs/BFPRT73.pdf). Supplies deterministic linear selection, used in the optional dense repair; the selection algorithm is not new.

4. **Efraimidis and Spirakis (2006), “Weighted Random Sampling with a Reservoir.”** [DOI](https://doi.org/10.1016/j.ipl.2005.11.003); [author project](https://utopia.duth.gr/~pefraimi/projects/WRS/). Establishes weighted random-key reservoirs, equivalent to the exponential ranking used here.

5. **Cohen and Kaplan (2007), “Summarizing Data Using Bottom-k Sketches.”** [Author paper](https://www.cs.tau.ac.il/~haimk/papers/p225-cohen.pdf). Earlier bottom-k construction already distinguishes examined candidates from actual sketch changes.

6. **Cohen, Kaplan, Sen (2009), “Coordinated Weighted Sampling for Estimating Aggregates Over Multiple Weight Assignments.”** [PVLDB paper](https://www.vldb.org/pvldb/vol2/vldb09-93.pdf). Explicit antecedent for exponential ranks and shared seeds across weight versions. Its Poisson-sketch overlap theorem must not be transferred indiscriminately to fixed-size samples.

7. **Zhang, Jiang, Wang (2023), “Efficient Dynamic Weighted Set Sampling and Its Extension.”** [PVLDB paper](https://www.vldb.org/pvldb/vol17/p15-wang.pdf). Strong comparator for point-updated independent weighted draws and range sampling. Turnover does not universally dominate these different interfaces.

8. **Matei and Smith (2022 author manuscript), “Sample Coordination Methods and Systems for Establishment Surveys.”** [Institutional manuscript](https://libra.unine.ch/server/api/core/bitstreams/54d13142-a2b1-4aff-a6ce-43d0e65d5302/content). Provides permanent-random-number and overlap-bound background. Single-group optimality here instantiates the classical coordinatewise overlap principle.

9. **Lorberbom, Johnson, Maddison, Tarlow, Hazan (2021), “Learning Generalized Gumbel-max Causal Mechanisms.”** [NeurIPS paper](https://papers.nips.cc/paper_files/paper/2021/file/e143c01e314f7b950daca31188cb5d0f-Paper.pdf). Shows shared-noise categorical coupling is not generally maximal; relevant to the paper's arbitrary-reweighting counterexample.

10. **Braverman, Ostrovsky, Vorsanger (2015), “Weighted Sampling Without Replacement from Data Streams.”** [Author preprint](https://arxiv.org/abs/1506.01747). Identifies precise-real assumptions in weighted-key sampling and gives a different exact streaming reduction.

11. **Karney (2016), “Sampling Exactly from the Normal Distribution.”** [Author preprint](https://arxiv.org/abs/1303.6257). Reviews exact exponential generation and partially revealed random digits. Lazy random-digit refinement is established methodology.

## Precise novelty boundary

The proposed contribution is the combined persistent interface: atomic bulk score changes, a searchable selected-set handle, final entering/exiting IDs, and work governed by final membership turnover, together with the stated sampling consequences. Two-partition selection, lazy actions, balanced trees, common exponential ranks, sample coordination, and linear selection are established ingredients.

The reviewed sources did not establish a prior publication of exactly this complete contract. That is a bounded search outcome, not historical-priority certification. The package claims neither dominance over every known top-k structure nor general optimality of shared-clock coupling. No unverified fast-algebra result from ProveIt's theorem catalog is assumed.

