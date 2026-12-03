# Source inspection and status

Sources were inspected on 3 December 2026 through the GitHub connector. Content object SHAs below refer to individual retrieved files (not necessarily one common repository commit); upstream snapshot commits are those reported in the ProveIt web index. The full multi-megabyte catalogue was not read line by line. The local CS package index, web vendor/category index, Hexagon complexity-catalog LaTeX overview, selected theorem statements, and directly related local paper were examined. No external PDF proof replay was necessary for the assumptions used here.

| Source | Object SHA or upstream pin | Role |
|---|---|---|
| [ProveIt theorem index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) | `f899b9363c19f6536bd95c0d1d66e40dbb6a55f9` | CS package selection and overlap check |
| [Web catalogue index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Coverage, assumptions and vendor pins |
| [Hexagon complexity catalogue, source](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex) | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | Survey overview, not used as a hypothesis |
| [Anthropic AF-F03/F12/F14](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md) | `d7324932a038d53bf3eb03702dede6b15c693127`; upstream `487d55985d80f85f6b749248c513ec43eae38336` | AF-F14 supplies the concrete bounds; AF-F12 supplies the general tradeoff |
| [OpenAI TCS family index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/README.md), [107.1](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/107.1-an-upper-bound-of-9-4-for-the-matrix.md) | 107.1 `a724fc011f4ff461bb242f47c2955148c99787ce`; upstream `3344da59991ed94f9ba711217b29c1d760badfa6` | Inspected, not a hypothesis of LGI |
| [The static complexity of fully persistent sparse products](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/persistent_triangle_research/paper.tex) | `1692636e81854ec0bdc317f1c8acbf4ff18827d6` | Closest prior catalogue package; fixed-history online queries, not future assignments |
| [Durable7 README](https://github.com/VladimirReshetnikov/Durable7/blob/main/README.md) | `a8e25464f331843ffff78c4a2b03df86ef592d43` | Architecture inspiration |
| [Durable7 data-structure catalog](https://github.com/VladimirReshetnikov/Durable7/blob/main/docs/reference/data-structure-catalog.md) | `722fa3500e69f793480a4fc5226ca3a2f52b6a11` | Existing families and porting boundary |
| [Persistent ancestral connection forest](https://github.com/VladimirReshetnikov/Durable7/blob/main/docs/proposals/persistent-ancestral-connection-forest-2026-07-29.md) | `da968bbb3aa8dcfe0c59d7efa4cf1a9d5e2284eb` | Branch-valid metadata, same-model comparisons |
| [Persistent run-delta vector](https://github.com/VladimirReshetnikov/Durable7/blob/main/docs/proposals/persistent-run-delta-vector-2026-07-29.md) | `af121d80f3432e6e53004e7b21c0701d9fd4363f` | Fixed-dimensional checkpoint-relative history |

## Exact imported hypotheses

- **AF-F14 (Corollary 26):** for `L >= D^18`, polynomially bounded integer entries, a static product of an `L × D` matrix with a `D × L` matrix admits deterministic word-operation preprocessing and space `O(L² / D^0.063)` and single-entry query time `O(D^0.437)`.
- **AF-F12 (Theorem 24):** for fixed `ε < log(4)/(5 log(10))` and `β>0`, with `D <= L^ε`, there exists `γ>0` such that preprocessing and space are `O(L² log²(D)/D^γ)`, and queries cost `O(D^β log D)`.

These are taken as correct per the request. No independent verification of the imported proofs or implementation of their full algorithms is claimed. The new compiler requires only an oracle satisfying these contracts. The integer magnitude and word-model hypotheses are retained.

## Related public literature and novelty limits

- Driscoll, Sarnak, Sleator, Tarjan (1989), [Making data structures persistent](https://doi.org/10.1016/0022-0000(89)90034-2): standard persistence background, not a novel component.
- Kopelowitz, Pettie, Porat (2015), [Dynamic Set Intersection](https://arxiv.org/abs/1407.6755): related ephemeral mutable-set queries with different semantics and resource parameters.
- The local persistent sparse-product paper already establishes a static compilation and supports adaptive queries after fixed-history preprocessing. LGI specializes to one vector per version and handles online branching updates, using an explicitly different mechanism. It does not supersede the more general two-matrix sparse offline result.

A targeted web search used persistent dot/inner product, version-tree set intersection, dynamic set intersection, and persistence terminology. No claim of exhaustive prior-art search or publication priority is made. The comparisons to raw-residual explicit landmark tables are proved in a deliberately restricted model, not asserted as lower bounds for arbitrary data structures. The direct AF-F14 comparison is to a known construction's bound, not an optimality claim. The reference tests substitute exact dense and scan oracles; the numerical performance improvements are theoretical, conditional on the assumed oracle.
