# Source inspection and attribution

Read through the connected GitHub repository interface on 2026-12-03. The primary repository paths below are on `main`. The blob IDs identify the particular files inspected; the main branch can change. This is a targeted research review, not an exhaustive verification of every result in the repositories. All supplied mathematical claims used as premises are accepted as requested.

| Inspected file or directory | Blob ID (for files) | Role |
|---|---|---|
| [ProveIt theorem README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) | not retained | Surveyed the theoretical-CS index and fast-matrix-algorithm packages |
| [web README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) | not retained | Source vendors, scope, pinned commits and formalization caveats |
| [OpenAI theoretical-CS index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/README.md) | `40b5c60b1e36e1288be84d5cc0bc0a0b2b353067` | Identified 107, 378 and 379 among other families |
| [OpenAI 379.6](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md) | `03bd503e376165221cec01f6d41f6672a0232268` | Square exponent 9/4 over every field, formal arithmetic model |
| [OpenAI 379.1](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.1-euclidean-geometry-in-the-asymptotic.md) | `f6a58c284d1bd7de5a938ce2659547c8286bfc15` | Selected geometry and tensor-price passages reviewed; not needed directly |
| [Exact rectangular exponents](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/exact_rectangular_matrix_exponents/exact_rectangular_matrix_exponents.tex) | `6096ecba029f3947a73e111daf87ddf713a3b4f8` | Imported A04 and `prop:rect-law`, balanced exponent R(h,d); central conditional premise |
| [Anthropic fine-grained statements](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md) | `d7324932a038d53bf3eb03702dede6b15c693127` | AF-F03, AF-F14–17 reviewed; not imported into proof |
| [Hexagon complexity catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex) | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | Selected CS entries and scope inspected |
| [Design index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/README.md) | `7b713e602ef9df5500ed63ce1969ea09c8d093d2` | Surveyed the existing data structure families |
| [ForkJoin (Euler tape)](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/range-query-indexes/ForkJoin_research/paper.tex) | `87c66a3a04c4912fb02729b429fbda7f21cbd077` | Closest predecessor: Euler tape and sparse Gram exponent for multiplicity-product joins; explicitly excludes multiset intersection |
| [ForkJoin (compressed)](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/range-query-indexes/forkjoin_research_2026-12-03/paper.tex) | `983064095026a8385c96e867b32e80ebb6094309` | Compressed pair counts and version corrections; different bag semantics |
| [Static persistent sparse products](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/persistent_triangle_research/README.md) | `f9b81f6e26129ded9a8ae2f5733096378aa72842` | Related static compiler |
| [Landmark Gram index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/inner-product-indexes/landmark_gram_index/paper.tex) | `9b5d428bfd190f57b73e472debf70fa686d8235c` | Cross-version aligned inner products; not range thresholds |
| [Weighted threshold products](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/weighted_threshold_research/README.md) | `a757bd2715b8045404233a327e490dc6af88d33c` | Static weighted comparison products; not the present threshold-of-multiplicity query |
| [Quantile product](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/quantile-indexes/quantile_product_research/README.md) | `63e702414a02068ca3fccb5585ed6c30cd7db383` | Static selected-entry quantiles, different problem |
| [Durable7 README](https://github.com/VladimirReshetnikov/Durable7/blob/main/README.md) | `a8e25464f331843ffff78c4a2b03df86ef592d43` | Persistence contract and library scope |

## External literature consulted

- Gagie, Navarro, Puglisi (2012), [New algorithms on wavelet trees and applications to information retrieval](https://doi.org/10.1016/j.tcs.2011.12.002); range intersection reporting and alternation-sensitive comparisons.
- Kaplan, Rubin, Sharir, Verbin, [Efficient Colored Orthogonal Range Counting](https://doi.org/10.1137/070684483); related single-range distinct-color counting.
- Chan, He, Nekrich (2020), [Further Results on Colored Range Searching](https://doi.org/10.4230/LIPIcs.SoCG.2020.28); colored reporting and counting.
- Driscoll, Sarnak, Sleator, Tarjan (1989), Making Data Structures Persistent, JCSS 38, 86–124 (standard reference).

## What is new and what is not claimed

The predecessor-layer difference, its local changes, multidimensional history compiler, and exact sealed-ancestor correction together handle independent range-frequency predicates. The Gram cache and rectangular sparse Gram balance reuse standard ideas and the earlier ForkJoin design. The unconditional and conditional bounds are established as upper bounds, not optimality claims. The cited comparisons are with enumeration/scan baselines and the elementary real-time compiler, not a claim to have beaten every published specialized range intersection index. The code is an executable correctness specification, not an implementation of the imported fast matrix kernels or a fully time-sliced runtime.
