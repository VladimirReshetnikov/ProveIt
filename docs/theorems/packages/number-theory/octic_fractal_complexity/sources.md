# Source record and assumptions

Inspected via GitHub connector on the `main` branch, December 1, 2026. Blob hashes are the content identifiers returned by GitHub, not inferred commit hashes.

| Path in VladimirReshetnikov/ProveIt | Blob SHA | Use |
|---|---|---|
| `docs/theorems/README.md` | `e3bd8fd821494b789966a7b4c85584a8b2da1022` | Package inventory; 177 packages and 1310 listed statements; explicitly distinguishes claimed and checked proofs. |
| `docs/theorems/web/README.md` | `985b403abcdc6749a166aefe6a974b19fb85d911` | Web catalog coverage, upstream snapshot revisions. |
| `docs/theorems/web/openai/number-theory/004-hilberts-tenth-problem-over-q/004.1-hilberts-tenth-problem-over.md` | `fb0adc23dce21a40c9ac1868bcf17b119b508915` | H10(Q) theorem and Turing-degree corollary; background only, not conflated with definability. |
| `docs/theorems/packages/number-theory/octic_hasse_and_fractal_closures/paper.tex` | `8eda02e43c336b3b84770c934077af2e38719d3c` | Input M: Theorem `thm:marker`, main theorem, and Lemma `lem:ce`. Exact marked realization and geometric promises, including higher-order closeness; prior example. |
| `docs/theorems/packages/number-theory/octic_spheres_research/paper.tex` | `b9a121698e074981380cb2a898df0e52c787b905` | Comparison with an unmarked compact octic construction. |
| `docs/theorems/packages/number-theory/algebraic_spheres_degree12/paper.tex` | `42579c6fef8f905c1ccef6b7fa02b8027b5a602d` | Comparison with degree twelve, cited integer-definability premise. |
| `docs/theorems/packages/number-theory/sparse_rational_points/paper.tex` | `92f6d74c9e3d04dfc8bc0b424481950309a21ed7` | Alternative smoothification surveyed, not used. |
| `Analysis/GeneralizedRiemannHypothesis/README.md` | `6e142fd434789b145cb89dfd8af05a4178993d33` | Optional research direction reviewed at index level; no GRH dependency. |

Direct source: https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/number-theory/octic_hasse_and_fractal_closures/paper.tex

Input Z: M. Bhargava and A. Burungale, *A Diophantine definition of Z in Q*, https://arxiv.org/abs/2611.16130v2 (November 19, 2026); also cited explicitly in the marked paper. A public search confirmed the abstract's existential polynomial assertion. This report accepts it as an input, rather than auditing its proof. The OpenAI family 004 catalog alone only asserts H10(Q) undecidability and a Turing-degree/normal-form refinement; it is not used as proof of Z.

Classical results used: DPRM, Lagrange four squares, Post's theorem, standard effective analytical hierarchy and Pi^1_1-completeness of well-foundedness of recursive trees, Cantor perfect-set theorem, elementary Hausdorff measure and countable stability. See the paper's bibliography. A limited public literature search found prior general work on effective descriptive complexity of compact sets, e.g. Labao and Adorna, DOI 10.54645/2025182oaz-78, and Nies–Solecki, *Local Compactness for Computable Polish Spaces*. Neither is relied on for a theorem or proof. Novelty is claimed only as a candidate geometric transfer and precise dimension classification relative to the inspected catalog; not a priority guarantee. No upstream PDFs were used as proof inputs, and no Lean or upstream builds were run.
