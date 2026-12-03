# Source and dependency ledger

Inspected December 3, 2026 through the GitHub connection. The primary imported statement is an assumption of the research, as requested; no independent audit of the OpenAI or ProveIt proof is implied. Blob SHAs below identify file contents, not repository commit IDs.

## ProveIt catalog, including web

- [`docs/theorems/README.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `3fc49f68cb0b21a621c63723ffae29fcd0d97249`: theorem catalog and CS categories, source status.
- [`docs/theorems/web/README.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`: imported source catalog.
- [`379.6-the-matrix-multiplication-exponent-is.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md), blob `03bd503e376165221cec01f6d41f6672a0232268`: square exponent and tensor geometry source.
- [`379/lean.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md), blob `c2802f8ff071abfd34153f02e615880af1e6e360`: rectangular formula and formalization links. Upstream commit `3344da59991ed94f9ba711217b29c1d760badfa6`, declaration `OAI.LinearAlgebra.SpectralBooks.rectangular_exponent`; [pinned comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean#L121-L131).
- [`exact_rectangular_matrix_exponents.tex`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/exact_rectangular_matrix_exponents/exact_rectangular_matrix_exponents.tex), blob `6096ecba029f3947a73e111daf87ddf713a3b4f8`: explicit formula for all rectangular exponents. Its conventional all-pairs dominance problem is not the same as this paper's versioned range problem.
- [`fine-grained-algorithms/statements.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md), blob `d7324932a038d53bf3eb03702dede6b15c693127`: AF-F14 thin matrix entry oracle reviewed; not used in proof because its asymmetry requirement does not fit the chosen shape.
- [`docs/design`](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/design): design survey; [`BranchWood`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/matrix-inverses/branchwood_persistent_matrix_inverse/paper.tex) supplies the midpoint marking method (credited explicitly).
- [Durable7 README](https://github.com/VladimirReshetnikov/Durable7/blob/main/README.md): immutable version semantics, range queries, complexity parity, specialized indexes; inspiration, not an implemented integration.

## Related literature

- Duraj, Kleiner, Polak, Vassilevska Williams, *Equivalences between Triangle and Range Query Problems*, SODA 2020. [DOI](https://doi.org/10.1137/1.9781611975994.3), [arXiv](https://arxiv.org/abs/1908.11819). Especially Section 5: static block pair indexes and fast products.
- Ben-Eliezer and Even, *Range Queries for Permutation Pattern Matching: Separations, Equivalences, and Applications*, 2026. [arXiv](https://arxiv.org/abs/2610.25467). Related static pattern queries.
- Driscoll, Sarnak, Sleator, Tarjan, *Making Data Structures Persistent*, JCSS 1989. [DOI](https://doi.org/10.1016/0022-0000(89)90034-2).

The new claim concerns patch-sensitive signed table correction and version-sensitive query bounds, not the novelty of static block summaries or canonical interning. Prior-art review is targeted rather than exhaustive.
