# Source provenance and scope

The repository's `main` branch was accessed through the GitHub connector on 2 December 2026. Both `docs/theorems` and `docs/theorems/web` were listed and their indices were inspected. The following are Git **blob** hashes (not commit hashes) returned by the file API for the specific files read.

| Repository path | Git blob |
|---|---|
| `docs/theorems/README.md` | `8296a0f8ab14969a6409a2b3a0bf412afa739b73` |
| `docs/theorems/RESULTS.md` | `87427f4266b832cbd21815bf629cc95c2c2de6d3` |
| `docs/theorems/highlights.tex` | `df99e0cd7062de5c9cf5b19486d402d9ecc33d3e` |
| `docs/theorems/web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` |
| `docs/theorems/web/openai/README.md` | `e84ae7fcba24a0c52f416bd52dd1fcea0909170d` |
| `docs/theorems/web/hexagon_catalog.tex` | `84d8803d9dfe222bf84535cf7d153ce71ee63067` |
| `docs/theorems/packages/combinatorics/sparse_canonical_ramsey/sparse_canonical_ramsey.tex` | `8faa5c398a2a0b7ace8ce06250f70c7274af1841` |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.7-an-exponential-bound-for-sunflowers.md` | `dd3226132a3897117a99959861d0229c2a4f79be` |

## Essential inputs and comparison

- [OpenAI family 379.7, catalog statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.7-an-exponential-bound-for-sunflowers.md): fixed-base sunflower bound. The source is pinned in the catalog to [OpenAI commit 3344da59991ed94f9ba711217b29c1d760badfa6](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/build/intro.tex#L16-L26). Assumed true.
- [Sparse canonical Ramsey theory](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/sparse_canonical_ramsey/sparse_canonical_ramsey.tex): proposition `prop:canonical-sunflower` and theorem `thm:canonical-gcd` in Section 6. Section 7, item 3 (line 468 of the fetched blob) explicitly asks for the exact constant within `[log b_r, 2 log b_r]`. This is answered here, not merely restated. The earlier ordinary limit C09 is recorded in highlights and is reproved by the current method.
- [RESULTS index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/RESULTS.md#sparse_canonical_ramsey): entries on canonical sunflowers and gcd, lines 21546–21564 of the fetched blob. A targeted scan of this catalog found these entries, not the mixed-capacity or saturation law. The index is not an exhaustive priority search of all packages, recent chat outputs, or literature.

## External context consulted

- [Erdős problem 535 and discussion](https://www.erdosproblems.com/forum/thread/535): historical equal-GCD problem and prime-power layer/rough-factor strategy.
- [MathWorld: Sunflower Conjecture](https://mathworld.wolfram.com/SunflowerConjecture.html): contextual description of the fixed-base result and its distinction from Erdős–Szemerédi.
- [Sullivan and Winkel, arXiv:2602.04610](https://arxiv.org/abs/2602.04610) and [Sullivan's follow-up](https://hexagonmath.org/2611.00610v1): related structured-sunflower terminology. Their publicly surfaced abstracts address a model-theoretic setting rather than the finite equal-GCD constant; no claim of exhaustive comparison is made.

The direct fetch of the older equal-GCD package file at the path linked in the highlights returned 404 on `main`; its statement was available in `highlights.tex` and the canonical paper. The present proof does not require that file or assume C09.

No repository writes were made. No theorem-prover execution or full independent validation of the imported sunflower theorem was performed. Finite checks are documented separately.
