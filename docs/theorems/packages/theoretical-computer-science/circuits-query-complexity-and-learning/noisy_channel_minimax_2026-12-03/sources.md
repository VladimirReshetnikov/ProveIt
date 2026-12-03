# Sources inspected, December 3, 2026

All paths below are under `VladimirReshetnikov/ProveIt`, branch `main`. The GitHub connector returned the listed blob IDs. This manifest identifies inspected source versions; it does not certify their proofs.

| Path | Blob SHA / scope |
|---|---|
| `docs/theorems/README.md` | `e267cb937628c8aeea5787f01951ef03966578b8`; main catalog, scope and package names |
| `docs/theorems/RESULTS.md` | `0e7342f268e2676a91a557194da8e40ed52ea3dc`; selected theorem statements including product population recovery and grouped trace learning |
| `docs/theorems/web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`; vendor catalog and status |
| `docs/theorems/packages/theoretical-computer-science/circuits-query-complexity-and-learning/spectral_population_recovery_2026-12-02/paper.tex` | `cd933de50a4e662626d57c34282930d09e2f0802`; main direct mathematical predecessor |
| `docs/theorems/packages/probability-and-statistical-mechanics/hidden_common_noise_research/paper.tex` | `004429e4c2c6e02db5972b15bb96ff8002d82bb0`; imported balanced one-bit comparison |
| `docs/theorems/web/openai/theoretical-computer-science/119-the-courtade-kumar-and-hellinger/119.1-sharp-binary-information-contraction.md` | `72fd4239393c34a0dd7982e8aead517ce2a36c00`; original input behind hidden-noise theorem |
| `docs/theorems/web/openai/theoretical-computer-science/122-quantitative-trace-reconstruction/122.3-quantitative-lower-bounds-for-trace.md` | `d5d60863dfa67df330a15cda0b6967fe209f4f8d`; assumed hard seed existence |
| `docs/theorems/web/openai/theoretical-computer-science/122-quantitative-trace-reconstruction/122.1-uniform-quasipolynomial-time-trace.md` | statement inspected for context; not used in the main proof |

Repository links: [root catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems), [web catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web). The web catalog pins openai/math at `3344da59991ed94f9ba711217b29c1d760badfa6`.

Other inspected catalog material: `web/openai/README.md`, the OpenAI combinatorics, probability, convex geometry and theoretical computer science category indexes, the Anthropic index, the Hexagon complexity catalog's introductory comparison, and selected packages in Ramsey theory and population recovery. The present proof does not rely on the rest of that material. It is not an exhaustive review of 377 packages or every web theorem.

## Literature comparison (targeted, not exhaustive)

- R. D. Gill and B. Ya. Levit, [Applications of the van Trees inequality](https://doi.org/10.2307/3318681), 1995. The classical integration-by-parts tool is not new.
- L. P. Barnes, W.-N. Chen, A. Özgür, [Fisher information under local differential privacy](https://arxiv.org/abs/2005.10783), 2020. Related use of Fisher information and Bayesian bounds in different estimation settings.
- Y. Han, J. Jiao, T. Weissman, [Minimax estimation of discrete distributions under l1 loss](https://doi.org/10.1109/TIT.2015.2478816), 2015. Classical clean full-distribution estimation.
- Y. Polyanskiy, A. T. Suresh, Y. Wu, [Sample complexity of population recovery](https://proceedings.mlr.press/v65/polyanskiy17a.html), 2017. Its simultaneous per-atom accuracy differs from our total-variation requirement.

Searches used terms including discrete distribution estimation known noisy channel local minimax total variation inverse Fisher information; noisy population recovery full distribution l1; and van Trees inequality. Results establish related techniques, not priority of the present exact statements. No Lean builds or external referee review were performed.
