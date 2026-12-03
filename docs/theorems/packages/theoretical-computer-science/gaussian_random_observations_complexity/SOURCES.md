# Source record

GitHub connector inspection, December 2, 2026. Repository: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems

## Catalogues inspected

Paths relative to `docs/theorems/`, with observed Git blob IDs:

| Path | Blob ID |
|---|---|
| README.md | 41cf162efb52bcd1da054634aa3538b260762a34 |
| web/README.md | 7c6887e3d6f9ab18c41c51a935a7d66ac425dd01 |
| web/hexagon_complexity_catalog.tex | ae5b0eff3dfa8c66ec0da52249b22a640444242e |
| highlights.tex | df99e0cd7062de5c9cf5b19486d402d9ecc33d3e |
| web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.3-circuit-lower-bounds-for-hamiltonian.md | a96dc83692307ec16a3f01b75e42f55440d3d06b |
| web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md | c2802f8ff071abfd34153f02e615880af1e6e360 |
| web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/statements.md | 9fe17b4108f523032e234f928483f233a8d5b1f3 |

The root README reported 307 research packages, including 133 theoretical computer science packages. The web README reported a December 1 snapshot of the Anthropic, OpenAI and AxiomMath releases and two Hexagon surveys dated December 2. Both the main and web catalogs were screened, with targeted reading of complexity material. This was not a line-by-line audit of all packages, their proofs, or the full RESULTS.md index.

## Imported mathematical premise (only external nonstandard theorem used)

OpenAI, *Circuit lower bounds for Hamiltonian cycle and the permanent*, November 24, 2026, source commit `3344da59991ed94f9ba711217b29c1d760badfa6`.

- ProveIt statement entry: https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.3-circuit-lower-bounds-for-hamiltonian.md
- `thm:main`: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex#L22-L32
- `cor:sparse-support`: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/comparison.tex#L298-L307

The exact premise used is the real-field specialization of the degree-component border bound, exp(c(log n)^2/(log log n)^2), on directed supports of indegree and outdegree at most three. The catalog records the exact superpolynomial version as formalized, and explicitly distinguishes the stronger quantitative border statement as not fully formalized. The user requested assumption of the claims' correctness. No independent proof or Lean build is asserted. Anthropic AF-V01 and AF-V02 were also examined, but they are not used in this proof.

## Related catalog packages examined for overlap

Paths relative to `docs/theorems/packages/theoretical-computer-science/`:

| Summary | Blob ID | Distinction |
|---|---|---|
| stationary_variance_complexity_2026-12-02/README.md | f2cc24173ac2b854cef8a0e7d22ffd47bb7863d6 | Lyapunov stationary variance; sharp matrix multiplication exponent, not random mask averaging |
| sparse_gaussian_9_8/README.txt | 1a40da28d730a5f6a355c7dbd3138ebd8d2a3f86 | Determinant and selected inverse entries of a fixed precision matrix, not the average over random principal submatrices |
| gaussian_inference_research/README.md | 1d57b3b4494c922078d0f357a8e18ae330e0645d | Near-Gaussian non-Gaussian perturbations, not an exactly Gaussian distribution under independent observations |
| robust_border_complexity/README.md | d7c4551b85817e868095a69683c4fe2dc090b344 | Finite-precision test-set lower bounds, not the present conditional variance or entropy functional |

A targeted public literature search used combinations of “expected inverse principal submatrix”, “random vertex deletion”, “Gaussian conditional variance”, “independent erasures”, “expected log determinant”, and “arithmetic circuit lower bounds”. The retrieved neighboring Gaussian sampling, regression and graph-deletion results did not establish the precise fixed-probability, subcubic, leaf, near-identity smooth-circuit theorem. This limited search is not a certification of novelty or priority.
