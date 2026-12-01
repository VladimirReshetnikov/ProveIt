# Provenance and dependencies

The repository was read using the GitHub connector on December 1, 2026. `docs/theorems/README.md` lists 122 research packages and 833 theorem/proposition/corollary statements. `docs/theorems/web/README.md` catalogs 375 OpenAI families, five Anthropic projects, and the AxiomMath ERH project. The vendor README files and the OpenAI dynamics category index were consulted; the main dependencies were read in detail. This is a targeted selection, not an exhaustive review.

| Role | Exact source | Blob SHA |
|---|---|---|
| Package inventory | [README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) | `e2f74f3718bbc61ce80d71d293f40c47fca05de5` |
| Web catalog | [web/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) | `985b403abcdc6749a166aefe6a974b19fb85d911` |
| H: rational Hilbert tenth theorem and Turing degree | [OpenAI 004.1](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/number-theory/004-hilberts-tenth-problem-over-q/004.1-hilberts-tenth-problem-over.md) | `fb0adc23dce21a40c9ac1868bcf17b119b508915` |
| S: degree-12 sphere normal form | [paper.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/algebraic_spheres_degree12/paper.tex), `thm:main`; optional `thm:fixed` | `42579c6fef8f905c1ccef6b7fa02b8027b5a602d` |
| N: near-round degree-8 sphere, known point | [near_round_undecidability.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/ai_math_research_extensions_2026-12-01/geometry/near_round_undecidability.tex), `thm:main` | `0259ec523984104dc11475c8d0f3130f1165f971` |
| P: sparse smoothification | [paper.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/sparse_rational_points/paper.tex), `thm:main` | `92f6d74c9e3d04dfc8bc0b424481950309a21ed7` |

The OpenAI web catalog pins commit `3344da59991ed94f9ba711217b29c1d760badfa6`, Anthropic `487d55985d80f85f6b749248c513ec43eae38336`, AxiomMath `c578e9b1b80b7d649bde82eb8f0ff02d176ae301`. Neither Anthropic nor AxiomMath supplies a necessary premise here.

Optional fixed dimension: the spherical source additionally assumes [Bhargava–Burungale, arXiv:2611.16130v2](https://arxiv.org/abs/2611.16130v2). Its fixed-dimensional assertion is used only in the labeled optional corollary.

Related work checked via targeted public search: [Poonen, Automorphisms mapping a point into a subvariety](https://math.mit.edu/~poonen/papers/automorphism.pdf), [Kriebel, Rational-point undecidability for smooth projective varieties](https://aleckriebel.com/research/rational-point-undecidability/), [Doyle–Hyde, Polynomials with many rational preperiodic points](https://doi.org/10.1090/tran/9406). These address related but different problems. No exhaustive priority claim is made.
