# Source audit

Accessed December 1, 2026. GitHub blob hashes identify the versions of the text actually inspected through the GitHub connector; they are not claimed to be commit hashes. The proof uses the theorem statements as assumptions, not a fresh verification of their analytic proofs.

| Input | Primary declaration | Git blob SHA |
|---|---|---|
| P: power saving for prime-intersective polynomials at prime arguments | [Family 182, introduction, main theorem](https://github.com/openai/math/blob/main/preprints/A-Power-Saving-for-Polynomial-Differences-at-Prime-Arguments-October-5-2026/build/sections/introduction.tex) | `84b0c227d9054a710de57ec9785b08d0206dbd61` |
| S: quasipolynomial progression-free density bound | [Family 159, introduction, main theorem](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex) | `f68b7a6a7c0e0a9a864de51b12aa8d952d05104b` |
| E: ERH for totally real and CM fields | [main.lean](https://github.com/AxiomMath/erh-totally-real/blob/main/main.lean), `LiteratureERH.totallyReal_poleRemovedZeta`, `LiteratureERH.cm_poleRemovedZeta` | `1c51bd49311f6a23690c9d8a4d2de4bff6c333cc` |
| E: axiom boundary | [README.md](https://github.com/AxiomMath/erh-totally-real/blob/main/README.md) | `45d32957cf2ea12564176713cbfa745dd514d4a5` |
| P: narrower Lean scope | [lean/docs/182.md](https://github.com/openai/math/blob/main/lean/docs/182.md) | `a45c46f701d1428a9006f9082fa583f7093af5db` |
| S: narrower Lean scope | [lean/docs/159.md](https://github.com/openai/math/blob/main/lean/docs/159.md) | `66ef29e1f3a887a47889812669e9b736c4294b94` |
| Surveyed, not used | [Anthropic catalogue](https://github.com/anthropics/formal-math/blob/main/README.md) | `3f0629d9ea71b866bfb52913c78a0309cddea0b1` |

Classical input: Grenié and Molteni, *An explicit Chebotarev density theorem under GRH*, J. Number Theory 200 (2019), 441–485, [DOI](https://doi.org/10.1016/j.jnt.2018.12.005), Corollary 1.2, verified against the [authors' PDF](https://sites.unimi.it/molteni/research/papers-pdf/44-molteni-An_explicit_Chebotarev_density_theorem_under_GRH.pdf), page 3 of the PDF. Only GRH for the Dedekind zeta of the top field is used.

Related work consulted for a limited novelty check: Dietmann–Elsholtz, [Hilbert cubes in arithmetic sets](https://doi.org/10.4171/RMI/877); Croot–Mao–Yip, [Hilbert cubes in sets with arithmetic properties](https://arxiv.org/abs/2603.14654); Krause–Mousavi–Tao–Teräväinen, [Quantitative bounds for sets lacking polynomial progressions with shifted prime difference](https://arxiv.org/abs/2608.19525). None of those references is used as an input to the new deductions.
