# Source audit and novelty boundary

Research date: December 3, 2026. Sources were read through the GitHub connector
and primary-source web retrieval. This file records the scope of the comparison;
it is not an exhaustive priority search.

## User-supplied repositories

### Durable7

- Repository: https://github.com/VladimirReshetnikov/Durable7
- Observed HEAD: `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`
- Reviewed README, field-guide/catalog/proposal material, the contextual-rank
  proposal, range-update-sequence contracts, checkpoint-differential structures,
  and the ancestry/action/connection-forest frontier.
- Closest specific proposal:
  https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/contextual-rank-sequence-2026-07-25.md
  (blob `55220a73e840bffd9de21289b8291d5318ded809`).
- That proposal already contains exactly the additive-transducer composition
  law used here. Its functions are tabulated over a finite state set. The new
  proposed contribution is a compact continuum-state profile product.

### ProveIt designs

- Catalog: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/design
- Observed main commit: `ee3521721a93ea71262701c27cd68c9d843c6c65`
- Catalog blob: `c20483f5482ed46d5b13567a32c853e5e90758b4`.
- Reviewed the design catalog covering the persistent-collection, range-query,
  linear-algebra, transport, tree-inference, string-index, and convex-regression
  families to avoid restating an existing proposal.
- Closest representation paper examined:
  https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/convex-regression/fenchel-tree/paper/fenchel-tree.tex
  (blob `7c51c273df400d2083c33791a9811a8d5701204e`).
- Its persistent transformed function representation is acknowledged as prior
  repository work. The current operation is a special nonconvex accumulated-cost
  splice, not convex conjugation, general pointwise addition, or optimization.

## Primary literature

| Source | Relation to this paper |
| --- | --- |
| Papadantonakis, Kapre, Chan, DeHon, **Pipelining Saturated Accumulation**, FPT 2005. https://nachiket.github.io/publications/sat-accum_fpt-2005.pdf | Associative reformulation of saturated state accumulation is established. It is not claimed as new. |
| Agarwal, Phillips, Sadri, **Lipschitz Unimodal and Isotonic Regression on Paths and Trees**, author manuscript 2010. https://www.cs.toronto.edu/~sadri/publications/regression.pdf | Affine Composition Trees support logarithmic operations on transformed piecewise-linear graphs. This is the closest representation substrate. |
| Baum, Dibbelt, Pajor, Wagner, **Energy-Optimal Routes for Electric Vehicles**, 2013. https://publikationen.bibliothek.kit.edu/1000035824/2686831 | Composes battery/resource profiles. Fixed-path consumption telescopes to initial minus terminal charge; independent weighted cumulative costs can be more complex. |
| Vidal, Crainic, Gendreau, Prins, **A Hybrid Genetic Algorithm with Adaptive Diversity Management for a Large Class of Vehicle Routing Problems with Time Windows**, CIRRELT-2011-61. https://www.cirrelt.ca/documentstravail/cirrelt-2011-61.pdf | Appendix A has constant-size duration/time-warp summaries and constant-time concatenation for special uniform accumulated costs. We do not claim every clipping-cost profile requires linear complexity. |
| Vidal, Crainic, Gendreau, Prins, **A Unified Solution Framework for Multi-Attribute Vehicle Routing Problems**, CIRRELT-2013-22. https://www.cirrelt.ca/documentstravail/cirrelt-2013-22.pdf | General timing-cost profiles, linear list implementations, and logarithmic scalar concatenation evaluation in convex cases. Different control/optimization problem and output contract. |
| Blelloch, Ferizovic, Sun, **Just Join for Parallel Ordered Sets**, SPAA 2016. https://www.cs.cmu.edu/~blelloch/papers/BFS16.pdf | Standard balanced-tree split/join framework and logarithmic structural bounds. |
| Driscoll, Sarnak, Sleator, Tarjan, **Making Data Structures Persistent**, JCSS 1989. https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf | Persistence is an established technique. The current implementation uses immutable path copying. |
| Hinze, Paterson, **Finger Trees: A Simple General-Purpose Data Structure**, JFP 2006. https://www.staff.city.ac.uk/~ross/papers/FingerTree.html | Measured persistent sequences are established. We do not claim faster native deque operations. |

## Claims that the evidence supports

The paper proves a restricted but useful operation contract: positive-gain scalar
clipping with the stated independently weighted accumulated costs. Its new
candidate mechanism is the affine active-cost invariant and resulting
logarithmic **complete-profile** splice. A persistent outer sequence then gives
the reported edit/query tradeoff.

The improvements are explicitly compared with replay, finite-state tabulation,
and flat complete-profile reconstruction. No universal lower bound is claimed.
No exact prior-art match was found in the targeted review. Historical priority
remains unestablished; the package should be read as a rigorously specified and
tested research proposal, not an announcement of a peer-reviewed breakthrough.
