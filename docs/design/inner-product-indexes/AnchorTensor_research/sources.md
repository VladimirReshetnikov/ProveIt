# Source and dependency ledger

Inspected on 2026-12-03 using the GitHub connector and targeted public literature search. Branch links refer to the main branch as read during this task. The source repositories were not modified.

## ProveIt

- [Main theorem index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) (directory listing reported blob `6e1afa1421fe849fd38574fa8abcfa3d1cf7848d`): filtered the CS package inventory for algorithms, persistent structures and matrix queries. Did not read every package in the catalog.
- [Web theorem catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) (listing blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`): vendor index and scope.
- [Anthropic fine-grained statements](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md): read the statements AF-F01–AF-F23. AF-F14 is the principal black-box input; AF-F12 and AF-F16 are used for extensions and parameter refinements. No new verification of the imported result is undertaken. The catalog identifies the Anthropic snapshot as `487d55985d80f85f6b749248c513ec43eae38336`.
- [OpenAI family index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/README.md): read CS family entries including 107, 120, 130, 378, 379 and 380. None is needed for the proof. The catalog identifies the OpenAI snapshot as `3344da59991ed94f9ba711217b29c1d760badfa6`.
- [Hexagon complexity catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex) (listing blob `ae5b0eff3dfa8c66ec0da52249b22a640444242e`): inspected its section inventory, not a full survey.
- [Design inventory](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/README.md) (listing blob `3e373f34d0a6dd33faf867cbe6995d57e5fd90b3`): read the overview of BranchInverse, BranchWood, midpoint inverse forests, dynamic pseudoinverse, hot-endpoint snapshots, Landmark Gram, compressed weighted intersection, BranchGram, Mosaic Gram, quantile/range quantile, BranchConv and PSCI.
- [BranchGram manuscript](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/BranchGram/paper.tex): read the midpoint-promotion, pending-row/slab construction, batch and prior-work passages. This is the source of the midpoint covering policy and the motivation for avoiding explicit frontiers. AnchorTensor does not claim to solve the pairwise pending-row problem. The design directory listing reported tree `e8395f45d870bd669e3f173db23afc2f9cce841c`.
- [Landmark Gram README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/landmark_gram_index/README.md): reviewed two-version Gram bounds and explicit-table comparison.
- [Mosaic Gram README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/persistent_mosaic_gram_2026-12-03/README.md), blob `b3f2e115e8ff1dd4c01a83020dddde1693c5de0a`: reviewed fixed dictionary, affine edits and interval queries.
- [The static complexity of fully persistent sparse products](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/persistent_triangle_research): read README and manuscript abstract/main theorem/model passages (README blob `f9b81f6e26129ded9a8ae2f5733096378aa72842`, TeX blob `1692636e81854ec0bdc317f1c8acbf4ff18827d6`). Static/fixed-history problem, not fully online multiway correlation.
- [Compressed weighted intersection](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/design/compressed_weighted_intersection_research): read design inventory description, not full paper. Fixed X,Y with a dynamic weight vector; different interface from arbitrary historical versions at every argument.

## Durable7

- [README](https://github.com/VladimirReshetnikov/Durable7/blob/main/README.md), listing blob `a8e25464f331843ffff78c4a2b03df86ef592d43`. Read the immutable snapshot contract, data-structure catalog overview and complexity audit discussion. No full source-code or nine-language port review undertaken. The reference is a standalone prototype, not integrated into Durable7.

## External work

- Alman and Vassilevska Williams, [Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs](https://arxiv.org/abs/2610.06783), October 5, 2026; [HTML](https://arxiv.org/html/2610.06783v1), especially the static data structure section, Theorem 30, Corollary 26 and parameter discussion. Imported claims are accepted, as requested. The numerical inequalities of the AF-F16 choices are independently certified by the included Python program.
- Driscoll, Sarnak, Sleator, Tarjan, Making data structures persistent, JCSS 38(1), 86–124 (1989), standard persistence background.
- Culpepper and Moffat, [Efficient set intersection for inverted indexing](https://jsc.github.io/publications/cm10-tois-final.pdf), ACM TOIS 29(1), 2010. Multiway postings intersection; different input and cost tradeoffs.
- Kopelowitz, Pettie, Porat, [Dynamic set intersection](https://web.eecs.umich.edu/~pettie/papers/DynamicSetIntersection.pdf), WADS 2015. Ephemeral two-set query and update tradeoffs.
- Kopelowitz and Vassilevska Williams, [Towards optimal set-disjointness and set-intersection data structures](https://doi.org/10.4230/LIPIcs.ICALP.2020.74), ICALP 2020. Two-set tradeoffs.
- Targeted searches for multiway/k-set intersection, counting and persistence also surfaced k-set intersection in direct-access join-query research. No exhaustive priority search was performed; we do not assert no earlier related construction exists.

## Proof status

The new newest-anchor compiler, exact correction and complexity accounting are supplied as written mathematical arguments. The midpoint policy is taken from BranchGram and reproved. All numerical speedups are conditional on the assumed oracle theorems. Tests only exercise exact substitute backends at small dimensions. No new Lean formalization, high-performance oracle implementation, benchmark, or universal lower bound is claimed. One later attempt to retrieve additional file metadata returned a 404; all source passages listed above had already been retrieved successfully, and missing blob IDs are left unspecified.
