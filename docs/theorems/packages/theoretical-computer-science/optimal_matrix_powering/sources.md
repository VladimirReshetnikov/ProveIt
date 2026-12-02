# Source audit — 2026-12-02

Repository: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems

GitHub directory listings and targeted relevant excerpts were inspected from both the main and `web` subtrees. The audit was focused on matrix multiplication, powers, tensor spectra and polynomial multiplication, not an exhaustive proof audit of every package.

| Inspected path | Git blob SHA |
|---|---|
| docs/theorems/README.md | 123c68ad4a35b49324b9fd1e2d44631d88462370 |
| docs/theorems/highlights.tex | df99e0cd7062de5c9cf5b19486d402d9ecc33d3e |
| docs/theorems/proveit_consequential_results.tex | 8f89e5fe43d43304005b49fb100c017b1e54eee7 |
| docs/theorems/web/README.md | 7c6887e3d6f9ab18c41c51a935a7d66ac425dd01 |
| docs/theorems/web/hexagon_catalog.tex | 84d8803d9dfe222bf84535cf7d153ce71ee63067 |
| docs/theorems/web/hexagon_complexity_catalog.tex | ae5b0eff3dfa8c66ec0da52249b22a640444242e |
| docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md | 03bd503e376165221cec01f6d41f6672a0232268 |
| docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.4-the-logarithmic-exponent-of-finite.md | fc13d1e4f44df4700e55339fa6f79122024ff9f9 |
| docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md | c2802f8ff071abfd34153f02e615880af1e6e360 |

## Mathematical inputs

- Entry 379.6, theorem `thm:square`, corollary `cor:tight`: exponent 9/4, upper bound with arbitrary positive epsilon, and geometric border rank at least m^(9/4). Source: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/intro.tex
- Entry 379.4, theorem `thm:conv`: formal polynomial multiplication cost O_epsilon(d(1+log d)^(1/2+epsilon)). Source: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/build/packing.tex
- Neiger, Pernet, Villard (2024), Corollary 5.2 and subsequent discussion: deterministic Frobenius decomposition and matrix powering, https://arxiv.org/abs/2402.07345. This is prior art for the upper bound's central strategy.
- Strassen (1973), degree method for arithmetic circuits; D. Grigoriev's survey, Theorem 4.1, https://logic.pdmi.ras.ru/~grigorev/pub/survey.pdf; the report gives the graph-degree argument including inseparability.
- Chudnovsky and Chudnovsky (1987), linear multiplicative complexity of polynomial multiplication over fixed finite fields, https://doi.org/10.1073/pnas.84.7.1739.

The repository claims are treated as hypotheses as instructed. The catalogued formalization scope was read; no Lean code was executed or verified in this task. The new proof is not a formal Lean proof. No changes were made to the repository.
