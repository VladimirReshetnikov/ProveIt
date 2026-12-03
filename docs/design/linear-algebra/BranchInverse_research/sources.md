# Sources and proof audit

Inspected through GitHub on 3 December 2026. Blob IDs identify the retrieved text where available; `main` links may change. The paper's bibliography also gives public literature references.

| Source | Role |
| --- | --- |
| [Main ProveIt theorem collection](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems) | Survey and selection |
| [Web catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), [complexity catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex) | Survey of CS results |
| [OpenAI result 379.6](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md), blob `03bd503e376165221cec01f6d41f6672a0232268` | Square exponent 9/4, lower endpoint 1/2 of dual exponent; sufficient for interpolation, not the stronger rectangular law |
| [Local exact rectangular exponents paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/exact_rectangular_matrix_exponents/exact_rectangular_matrix_exponents.tex), blob `6096ecba029f3947a73e111daf87ddf713a3b4f8` | Stronger balanced rectangular upper bound and ordinary amortized dynamic inverse baseline |
| [Persistent sparse products](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/persistent_triangle_research), paper blob `1692636e81854ec0bdc317f1c8acbf4ff18827d6` | Related but fixed-history/offline model |
| [Anthropic fine-grained algorithms](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md), blob `d7324932a038d53bf3eb03702dede6b15c693127` | Thin-product static index, not a hypothesis |
| [Durable7](https://github.com/VladimirReshetnikov/Durable7), README blob `a8e25464f331843ffff78c4a2b03df86ef592d43` | Persistent collection design inspiration |
| [Durable7 catalog](https://github.com/VladimirReshetnikov/Durable7/blob/main/docs/reference/data-structure-catalog.md), blob `722fa3500e69f793480a4fc5226ca3a2f52b6a11` | Existing collection scope |
| [Ancestral slice queue proposal](https://github.com/VladimirReshetnikov/Durable7/blob/main/docs/proposals/ancestral-slice-queue-2026-07-25.md), blob `6e789d980ee83071fadb8c6914a5e36a6ffd2b3e` | Manager-backed ancestry and immutable handles |
| [van den Brand, Nanongkai, Saranurak, FOCS 2019](https://arxiv.org/abs/1905.05067), Figure 1 | Historical ephemeral inverse update/query bounds; not a reoptimized contemporary baseline |
| [Driscoll et al., 1989](https://doi.org/10.1016/0022-0000(89)90034-2) | Classical persistence background |

## Audit

- Imported claims: the fast multiplication exponent upper bounds, used as requested; no lower bounds are needed.
- Proved in manuscript: midpoint checkpoint scheduling, bounded ready-ancestor distance, disjoint charging, preservation of trailing LDU factors under rebasing, bordered updates, query identities, memory accounting and worst-case time reduction.
- Kernel realization: fixed bilinear recursion, fixed extension if required, bounded workspace; resumable triangular inversion explicitly included in the general kernel hypothesis.
- Tested: correctness in small prime fields, branching, chain, replay, singular rejection, ready checkpoint equality, scheduling invariants. Tests run with a classical kernel, not an implementation of the recent fast algorithms.
- Limitations: no machine-checked proof; no global novelty or optimality certification; only fixed-field arithmetic; all versions retained; not yet integrated into Durable7. One optional run-delta proposal path was inaccessible (404), but no proof relies on that proposal.
