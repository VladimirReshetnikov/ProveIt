# Source audit

Accessed via the GitHub connector on 2 December 2026. Repository: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems . The following is a targeted survey, not a complete reading of all 270 packages or 730 external manuscripts. Blob SHAs identify retrieved files at the time of access.

| Source path relative to repository | Retrieved blob SHA | Role |
|---|---|---|
| `docs/theorems/README.md` | `e77f14dca6c525c2247b10dc4cce616b5c4dec78` | Main package index and proof-status caveats |
| `docs/theorems/RESULTS.md` | `9915d2a736e36270bca954bebaa4b5a88bdd1bc3` | Screened Ramsey-related statements; read relevant combinatorics sections |
| `docs/theorems/web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | External catalog layout and provenance |
| `docs/theorems/web/openai/combinatorics/172-classification-of-finite-euclidean/172.1-a-classification-of-finite-euclidean.md` | `29433da7d0712d0b2778f70900a8f2b2a465bef7` | Imported necessary and sufficient tensor criterion |
| `docs/theorems/web/openai/combinatorics/172-classification-of-finite-euclidean/lean.md` | `bb334138fe3874d113756fa3c9286d6ca086e498` | Scope, comparator and source links |
| `docs/theorems/packages/combinatorics/ramsey_frequency_threshold/ramsey_frequency_threshold.tex` | `c87fe610155a7cea036d2ae13e215b68ec8c7676` | Closest prior result and explicit question about independent phases |
| `docs/theorems/web/anthropic/README.md` | `948a33aa66e2554a1e913089f5af9637f31cbef6` | Project index screened |
| `docs/theorems/web/axiommath/README.md` | `9b0fcad591e0cd0d7ea20fca63638baa6d5436de` | Project index screened |
| `docs/theorems/web/hexagon_catalog.tex` | `84d8803d9dfe222bf84535cf7d153ce71ee63067` | Catalog screened for relevant results |

Also retrieved the OpenAI index and the statement files for families 160 (van der Waerden), 161 (Sidorenko), 170 (off-diagonal Ramsey), 171 (hypercube Ramsey), and 189 (cycle–clique Ramsey) while selecting a direction. They are not assumptions of this manuscript.

## Pinned external theorem

- OpenAI Math family 172, *A classification of finite Euclidean Ramsey configurations*, 23 September 2026.
- [Source at pinned commit](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026)
- [Lean comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EuclideanRamsey.lean)
- [Scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/172.md)
- [aiXiv record](https://aixiv.online/abs/2610.00737)

The theorem is imported for full-affine-span sets with spatial identity block and unrestricted constant row and column. The paper explicitly proves full affine span and accounts for the possible skew constant row/column before using the second-order obstruction. Algebraic weights allow separable descent to a number field. No additional new conjecture is assumed.

## Closest comparisons

- ProveIt single-phase frequency-sumset theorem: all integer samples obey a cardinality threshold depending only on the frequency set. Its last section explicitly raises the question of several algebraically independent unit phases.
- ProveIt `ramsey_helly_research`, `ramsey_jet_hierarchy`, `ramsey_recognition_research`: catalog statements read. The present result is specific to a multi-parameter orbit and uses neither their conclusions nor a single-variable jet bound.
- Strinz, [radian nine-gon](https://aixiv.online/abs/2610.01909) and [Möbius invariance](https://github.com/wstrinz/mobius-ramsey); Pálvölgyi, [cyclic non-Ramsey heptagon](https://arxiv.org/abs/2609.23327). These are background, not load-bearing.

Targeted public web searches for Euclidean Ramsey configurations with independent rotations, multiple unit phases, trigonometric orbit thresholds, and torus orbits did not locate the 18/19 threshold or the interior-deletion theorem. This limited search cannot establish priority. The comparison is to the retrieved catalog, not to all unpublished work.
