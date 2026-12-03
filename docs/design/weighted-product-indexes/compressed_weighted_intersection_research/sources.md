# Sources and scope of review

Inspected on 3 December 2026. GitHub paths below are relative to the named repository's `main` branch. Hashes identify retrieved Git blob contents, not repository commits. The selection was focused on online data structures, persistence, and fast algebraic entry queries; it was not an exhaustive reading of all catalogued results.

## ProveIt

Repository: https://github.com/VladimirReshetnikov/ProveIt

| Path | Blob SHA | Role |
|---|---|---|
| `docs/theorems/README.md` | `f899b9363c19f6536bd95c0d1d66e40dbb6a55f9` | Main catalog and relevant package discovery |
| `docs/theorems/web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Web catalog organization |
| `docs/theorems/web/hexagon_complexity_catalog.tex` | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | Complexity result survey |
| `docs/theorems/proveit_consequential_results.tex` | `1459c915461003159f8c65c12ff3cb9b8cddb1` | Consequential result survey |
| `docs/theorems/web/openai/theoretical-computer-science/README.md` | `40b5c60b1e36e1288be84d5cc0bc0a0b2b353067` | OpenAI CS result selection |
| `docs/theorems/web/anthropic/theoretical-computer-science/README.md` | `4b39cb1ef1806326b8ec8d324486c8da2443a9a1` | Anthropic CS result selection |
| `docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md` | `d7324932a038d53bf3eb03702dede6b15c693127` | AF-F03, AF-F12, AF-F14–F16: primary imported input |
| `docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/107.1-an-upper-bound-of-9-4-for-the-matrix.md` | `a724fc011f4ff461bb242f47c2955148c99787ce` | Alternative algebraic direction considered, not needed |
| `docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/exact_rectangular_matrix_exponents/exact_rectangular_matrix_exponents.tex` | `6096ecba029f3947a73e111daf87ddf713a3b4f8` | Rectangular-exponent context, not a hypothesis |
| `docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/persistent_triangle_research/README.md` | `f9b81f6e26129ded9a8ae2f5733096378aa72842` | Distinguish fixed supplied histories and online branching |
| `docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/persistent_triangle_research/sources.md` | `950d0d895f4cbbff88fb82444ed0de933c5ddbd9` | Related-work leads |
| `docs/theorems/packages/theoretical-computer-science/arithmetic-complexity-of-matrix-functions/proveit_asymptotic_complexity_2026-12-01_2/witness_index/paper.tex` | `74400c874bc0beb40f9464c41a4244fcbc504b9c` | Section on dynamic weights in a fixed support envelope; distinguish capped witness reporting from dense exact scalar queries |

Direct static theorem source: Josh Alman and Virginia Vassilevska Williams, *Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*, arXiv:2610.06783v1, 5 October 2026. https://arxiv.org/html/2610.06783v1 . Theorems 24 and 30, Corollaries 26 and 31 support the general, concrete, and certified refined tradeoffs. The supplied static results are assumed correct; the paper does not depend on the claimed exact rectangular exponent law or on a permanent lower bound.

## Durable7

Repository: https://github.com/VladimirReshetnikov/Durable7

| Path | Blob SHA | Role |
|---|---|---|
| `README.md` | `a8e25464f331843ffff78c4a2b03df86ef592d43` | Persistence contracts and scope |
| `docs/reference/data-structure-catalog.md` | `722fa3500e69f793480a4fc5226ca3a2f52b6a11` | Existing structures and operation contracts |
| `docs/proposals/persistent-delta-map-2026-07-25.md` | `171799490e05223e887d2cf17876c6c352a0f5d4` | Exact net-change checkpoint maps |
| `docs/proposals/persistent-run-delta-vector-2026-07-29.md` | `af121d80f3432e6e53004e7b21c0701d9fd4363f` | Branchable checkpoint design and cancellation |
| `docs/reviews/complexity-parity-remediation-status-2026-08-07.md` | `7dae54272629d7ca517850f1cdf9510d9f3069db` | Shared memoization, persistent replay and accounting cautions |

## Related literature and comparison boundary

- Driscoll, Sarnak, Sleator, Tarjan, *Making data structures persistent*, JCSS 38 (1989), 86–124. https://www.cs.cmu.edu/~sleator/papers/Persistence.htm — persistence and path copying are classical.
- Coppersmith, *Rapid multiplication of rectangular matrices*, SIAM J. Comput. 11(3), 467–471 (1982). Dense-table baseline is granted fast thin rectangular refresh, so the comparison is not against a naive O(N^2 D) rebuild.
- Kopelowitz, Pettie, Porat, *Dynamic set intersection*, WADS 2015. https://web.eecs.umich.edu/~pettie/papers/DynamicSetIntersection.pdf — related dynamic intersection/reporting problem.
- van den Brand, Song, Zhou, *Algorithm and hardness for dynamic attention maintenance in large language models*, arXiv:2304.02207 (2023). https://arxiv.org/abs/2304.02207 — related buffered algebraic updates.

The targeted search was for dynamic weighted intersections, dynamic linear readouts, dynamic matrix-vector products, and persistent batching. The specific fixed-factor, shared-diagonal, fully persistent online ADT is analyzed in the paper. The comparison is strictly against the explicit dense checkpoint/buffer strategy, including its fast refresh and persistence accounting, not against every possible existing algorithm. No first-publication priority, global optimality, or independent formal verification is asserted. The previous ProveIt work on fixed histories and on capped witnesses is explicitly distinguished in the manuscript. No repository was modified.
