# Source provenance

Inspected December 3, 2026 via the GitHub repository connector. ProveIt `main` snapshot: [59a4cc9c90760b50ea9a2111c855f2fe4c355044](https://github.com/VladimirReshetnikov/ProveIt/tree/59a4cc9c90760b50ea9a2111c855f2fe4c355044/docs/theorems). The survey was targeted to CS results; it was not an audit of every theorem or a replay of upstream proofs.

| Repository-relative path (within `docs/theorems/`) | Git blob SHA | Use |
|---|---|---|
| `README.md` | `f899b9363c19f6536bd95c0d1d66e40dbb6a55f9` | Package catalog |
| `web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Vendor catalog, scope and pinned upstream revisions |
| `web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md` | `d7324932a038d53bf3eb03702dede6b15c693127` | AF-F03/F12/F14: primary static oracle, and general parameter transfer |
| `web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md` | `03bd503e376165221cec01f6d41f6672a0232268` | Square and dual exponents; related comparator only |
| `packages/theoretical-computer-science/fast-matrix-algorithms/exact_rectangular_matrix_exponents/exact_rectangular_matrix_exponents.tex` | `6096ecba029f3947a73e111daf87ddf713a3b4f8` | Rectangular exponent upper bound for explicit-product comparator only |
| `packages/theoretical-computer-science/arithmetic-complexity-of-matrix-functions/proveit_asymptotic_complexity_2026-12-01_2/witness_index/paper.tex` | `74400c874bc0beb40f9464c41a4244fcbc504b9c` | Distinguish capped witness reporting under fixed support from changing operands and arbitrary signed sums |

Also inspected the package `packages/theoretical-computer-science/fast-matrix-algorithms/persistent_triangle_research/paper.tex` (offline cross-version product compiler; modular execution technique for the comparator). The paper includes clickable pinned URLs to these packages.

Primary published source: Josh Alman and Virginia Vassilevska Williams, [Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs](https://arxiv.org/abs/2610.06783v1), Theorems 3, 24 and Corollary 26. Upstream formalization index linked by ProveIt: [anthropics/formal-math](https://github.com/anthropics/formal-math/tree/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp).

Optional additional premise found in the literature search: R. Majdoddin, [arXiv:2610.17420v1](https://arxiv.org/html/2610.17420v1), Corollary 9.1. This is not required for the catalog-only result. It is used to give stronger concrete parameter substitutions, without asserting independent verification or catalog membership.

Related literature (comparison only): [Dynamic Set Intersection](https://arxiv.org/abs/1407.6755); [Dynamic Matrix Inverse](https://arxiv.org/abs/1905.05067); [Algorithm and Hardness for Dynamic Attention Maintenance](https://proceedings.mlr.press/v235/van-den-brand24a.html).

The source catalog explicitly distinguishes research claims from independently verified results. In accordance with the task, the paper treats the named inputs as premises; it proves its own dynamic reductions and accounts for their costs separately. No formal Lean proof or independent verification of the imported static index is claimed.
