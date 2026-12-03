# Source and dependency audit

Inspected on 2026-12-02, using the GitHub connector, without modifying the repository. Files were retrieved on `main`; their blob identifiers are recorded to identify the actual content read. The whole repository was not exhaustively read or independently verified.

## ProveIt main theorem directory

Repository: https://github.com/VladimirReshetnikov/ProveIt

- [docs/theorems/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `b43307411e817128f5c7392ef6c8108268ddf312`. Inspected package listings (number theory, theoretical computer science and other categories) and selected the deletion population package after reviewing competing package summaries.
- [docs/theorems/packages/theoretical-computer-science/deletion_population_research/paper.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/deletion_population_research/paper.tex), blob `64e06cd5a47e79c2fdd808720873a9d752826729`. Direct source, particularly the theorem labeled `thm:learn` in Section 7 and parity-testing theorem `thm:exact`. The previous bounds are for TV estimation on the product of two known finite-output seed laws with grouped observations. Its lower bound is `(162 eps^2)^(-1) J_b^(-k)`; upper is `ceil(3(1+2/J_b)^k/eps^2)`. We retain its definitions of `h` and `J_b`. Our upper-bound refinement uses the exact third score moment and uniform reference measure; our new lower bound uses a many-hypothesis Gaussian packing rather than the single parity alternative. We also derive a bounded sign packing for fixed accuracy.
- Reviewed READMEs of the four-cycle, rank-error verification, stochastic matching, and tensor coarsening packages before selecting this topic. This is a targeted survey, not an assertion of exhaustive absence of similar results elsewhere in ProveIt.

## Web catalog

- [docs/theorems/web/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`. Read layout, coverage, source snapshots and caveats; directory indexes Anthropic, OpenAI, AxiomMath and separate Hexagon catalogs.
- Inspected [OpenAI index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/README.md), its TCS index, and [family 122 overview](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/122-quantitative-trace-reconstruction/README.md), blob `b52c9b4e805ac5ed5795604417698b58d173d03e`.
- [122.3 — Quantitative lower bounds for trace reconstruction](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/122-quantitative-trace-reconstruction/122.3-quantitative-lower-bounds-for-trace.md), blob `d5d60863dfa67df330a15cda0b6967fe209f4f8d`. Premise: for any fixed `s>0`, `0<c<1/(4 log 2)`, eventually `T_{q,s}(L) >= L^(c log(q^3 log L))` when `L` tends to infinity and `q^3 log L` tends to infinity. This is used only to obtain a growing pair of hard seed laws. The hard-pair extraction is included explicitly in the note, as is the constant-length-overhead symmetrization.
- [122.1 — Uniform quasipolynomial-time trace reconstruction](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/122-quantitative-trace-reconstruction/122.1-uniform-quasipolynomial-time-trace.md), blob `2dcd770e4ad51c5553d43d14fab74d775e66b832`. Used only in the contextual large-group observation, not in the new minimax law. Fixed rational deletion probability gives a uniform quasipolynomial budget and runtime.
- The OpenAI catalog pins the source at commit [`3344da59991ed94f9ba711217b29c1d760badfa6`](https://github.com/openai/math/commit/3344da59991ed94f9ba711217b29c1d760badfa6). Neither upstream proofs nor their Lean files were independently built or verified in this work. The user explicitly asked to assume correctness of catalogued claims.

## External literature screen

Targeted web searches for noisy population recovery, full-distribution total variation estimation on the hypercube, binary erasure channels, and inverse-channel Fourier methods were performed. Two closely related established references are:

- A. De, R. O'Donnell, R. A. Servedio, [Sharp Bounds for Population Recovery](https://www.theoryofcomputing.org/articles/v016a006/), Theory of Computing 16 (2020), article 6, DOI `10.4086/toc.2020.v016a006`. The classic objective is simultaneous coordinatewise (`l_infinity`) accuracy, which differs from the total-variation objective here.
- Y. Polyanskiy, A. T. Suresh, Y. Wu, [Sample complexity of population recovery](https://proceedings.mlr.press/v65/polyanskiy17a.html), COLT 2017, PMLR 65. Also concerns coordinatewise accuracy. The note does not claim to improve its rates.
- M. Ledoux, *The Concentration of Measure Phenomenon*, AMS, 2001: standard Gaussian Lipschitz concentration. T. Cover and J. Thomas, *Elements of Information Theory*, 2nd ed., 2006: Fano's inequality. These are standard external mathematical tools, not new research assumptions.

No exhaustive literature review or priority certification was possible. The explicit improvement is relative to the identified ProveIt theorem, and the new mathematical arguments are presented in full. The high-accuracy limitation and the boundary-observation limitation are material and are stated in the manuscript.
