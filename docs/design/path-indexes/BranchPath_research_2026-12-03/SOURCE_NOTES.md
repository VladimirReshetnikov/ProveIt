# Source audit and dependency ledger

Retrieved via the GitHub connector on 2026-12-03, using `main` where applicable. The paths below identify the reviewed portions of ProveIt; this was a targeted review, not an audit of the full 393-package inventory.

| Source | Role in the design |
|---|---|
| [Theorems README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) | Screened theoretical CS package headings and research categories. Blob `3fc49f68cb0b21a621c63723ffae29fcd0d97249`. |
| [RESULTS.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/RESULTS.md) | Filtered CS and algorithm-related text; not read exhaustively. Blob `17af71c22f03f09803cec72dd2a700befc6b1423`. |
| [Web README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) | Vendor and catalog inventory. Blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`. |
| [Hexagon complexity catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex) | Primary premise C11. Blob `ae5b0eff3dfa8c66ec0da52249b22a640444242e`. |
| [Anthropic fine-grained README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/README.md) | Model and source context. |
| [Anthropic statements](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md) | AF-F11 alternate integer premise; AF-F18/19 model limitations reviewed. Blob `d7324932a038d53bf3eb03702dede6b15c693127`. |
| [Anthropic Lean index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/lean.md) | AF-F11 running-time declarations; no Lean replay. Blob `8ccd3fef6af117b181a395f2884aa0703aa3a41c`. |
| [Design index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/README.md) | All listed design families screened for overlap. Blob `1c442da87d45ce75f53455ffe648380698676a8e`. |
| [BranchGram](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/inner-product-indexes/BranchGram/paper.tex) | Selected persistence and midpoint-promotion proof passages reviewed. Blob `bea33365ee36f325ab5fe017001f8f40bb9fa2e6`. |
| [BranchWood](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/linear-algebra/branchwood_persistent_matrix_inverse/paper.tex) | Selected checkpoint-independent inverse difference passages reviewed. Blob `241d0c4ac9a9879bc7b0ddd64129b30b1e70af32`. |
| [Durable7 README](https://github.com/VladimirReshetnikov/Durable7/blob/main/README.md) | Persistent arena semantics, directed graph, and connection forest; no production implementation made. Blob `a8e25464f331843ffff78c4a2b03df86ef592d43`. |

The exact rectangular matrix exponent packages were considered as alternative directions; attempted `paper.tex` paths returned 404, so no claim relies on those files. The design instead depends on the directly verified min-plus statements listed above.

## Primary external statements

- [Yilin Liu, Faster deterministic min-plus matrix multiplication, 30 Nov 2026](https://hexagonmath.org/pdf/2611.01425v1), Theorem 1.1 (first PDF page visually inspected): O(s^2.991627) deterministic worst-case time for finite real inputs, exact addition/subtraction/comparison at unit cost, auxiliary integers/index accesses bit-charged. No formal proof replay. Accepted according to the requested premise. This yields delta=0.008373 and the headline bound.
- [Alman–Vassilevska Williams, Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs](https://arxiv.org/abs/2610.06783v1), Theorem 22 as recorded in AF-F11; polynomially bounded integers, deterministic word RAM, delta=7/12000. [Lean source](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec3/Theorem22.lean) is linked by the catalog. Alternate premise only.
- [Górkiewicz–Karczmarz, ICALP 2025](https://doi.org/10.4230/LIPIcs.ICALP.2025.93), Section 1.1: classical quadratic incremental exact APSP baseline; approximate phased endpoint approach in Section 5.
- [Karczmarz–Sankowski, Fully Dynamic Shortest Paths in Sparse Digraphs](https://arxiv.org/abs/2408.14406): exact sparse fully dynamic comparison, not directly comparable to monotone dense full persistence.
- [Saha et al., Fine-Grained Optimality of Partially Dynamic Shortest Paths and More](https://arxiv.org/abs/2407.09651): conditional lower bounds under Min-Weight 4-Clique. The manuscript explains why the imported subcubic min-plus premise falsifies the usual dense form of that hypothesis.

## Proven here vs assumed

The rank-one formula, telescoping tropical differences, depth-grid scheduling, output-tile budget, partial-job storage, finite sentinel encoding, and historical threshold query are proved in the manuscript. Only the static square min-plus speedup is imported. The conventional cubic square kernel provides an unconditional correctness/space result without an exponent saving on updates. The new construction has not been peer-reviewed or formally verified. The literature check establishes a documented improvement over the conventional explicit APSP baseline, not priority over every possible existing oracle.
