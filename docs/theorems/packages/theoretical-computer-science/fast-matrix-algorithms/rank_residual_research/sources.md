# Source inventory

Retrieved through the GitHub connector, 3 December 2026. Paths below are relative to https://github.com/VladimirReshetnikov/ProveIt/blob/main/ unless otherwise indicated. The source repository was not modified. The paper's bibliography contains clickable links.

| Path | Git blob SHA | Role |
|---|---|---|
| `docs/theorems/README.md` | `2be7fed86049642565e6cf6de3edf3e0537fade4` | Main index |
| `docs/theorems/RESULTS.md` | `589b7d2213a9dbc2666c6f8ceb1c19c9a7eff5ed` | Aggregate statements, including asymptotic sum formula, low-rank products, folded correction and verification |
| `docs/theorems/web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Web catalog index |
| `docs/theorems/web/hexagon_complexity_catalog.tex` | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | External complexity results overview |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md` | `c2802f8ff071abfd34153f02e615880af1e6e360` | Exact exponent source link |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md` | `03bd503e376165221cec01f6d41f6672a0232268` | Square exponent statement |
| `docs/theorems/packages/theoretical-computer-science/low_rank_product_research/paper.tex` | `28f73b191375b02a4053d3173ac3993efda5d6e6` | Height-specialized rank condensers and rank-adaptive chain products |
| `docs/theorems/packages/theoretical-computer-science/folded_rank_correction/paper.tex` | `cc16c20e1ec4d5b620bededff93ba00e62d069cf` | Earlier correction upper bound; open questions motivating this extension |

## Imported mathematical premise

[OpenAI, ExactExponent.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean), pinned commit `3344da59991ed94f9ba711217b29c1d760badfa6`, blob `c0a1bc6519c86e87e9672b3cdf7b8e766acd3a37`, theorem `OAI.LinearAlgebra.SpectralBooks.rectangular_exponent`. For sorted nonnegative weights x>=y>=z, the formal exponent is x+y+max((x+y)z-xy,0)^2/(4xyz), with correction zero if z=0. The paper accepts this statement as requested; no independent kernel replay was conducted.

## Scope of comparison

A targeted external search included [output-sparse multiplication](https://drops.dagstuhl.de/storage/00lipics/lipics-vol392-approx-random2026/html/LIPIcs.APPROX-RANDOM.2026.40/LIPIcs.APPROX-RANDOM.2026.40.html) and [average-case error correction](https://eccc.weizmann.ac.il/report/2025/031/), which concern different promises. This is not an exhaustive literature review. The earlier folded correction result works deterministically on unrestricted real/complex inputs; the new sharper deterministic law is for integer inputs under unit-cost exact rational arithmetic. The web catalog, source papers, and the new derivations have not been independently peer-reviewed in this task.
