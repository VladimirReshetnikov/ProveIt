# Design catalogue review

Repository snapshot: `VladimirReshetnikov/ProveIt@ddb1723a2ab4317ff2fa8bebdb4c9888a2130e60`.
Pinned index: https://github.com/VladimirReshetnikov/ProveIt/blob/ddb1723a2ab4317ff2fa8bebdb4c9888a2130e60/docs/design/README.md
Index blob: `52fa3d39068d2ef53c432fbbb7e38e78d83d9651`.

## Scope actually inspected

The directory index describes 45 proposals in 11 families. Its complete descriptions were read. Eleven newer archives, not yet listed in that index, were fetched; their README/TeX texts were inspected. This yields **56 catalogued proposals**, not a claim of independently auditing every proof in all 56. Four nearest full papers were read in greater detail.

| Indexed family | Designs |
|---|---:|
| Linear algebra | 7 |
| Inner products | 7 |
| Weighted products | 3 |
| Polynomial products | 3 |
| Quantiles | 2 |
| Range queries | 8 |
| Persistent collections | 5 |
| Tree-structured counting | 3 |
| Subgraphs | 2 |
| Strings | 3 |
| Distances | 2 |

The eleven new archives are BranchPath, RangeInverse, cactus transport sensitivity, dynamic Hamming shells, Fenchel tree, ForkFlow, marked-path histograms, PanelPatch, PatchForest, ScaleSampleTree and shortcut transport. They cover matrix/path/transport sensitivity, sparse inference, convex functions or sampling. None presents the projective-line sequence interface developed here.

## Closest existing result: affine_tracks

Path: `docs/design/string-indexes/affine_tracks/affine_tracks.tex`.
Blob: `eac5b4cea54e9081242b65214935341d4b8c035c`.

This is a substantial predecessor, not a naive comparator. It already develops a canonical recent-frame encoding, bounded repairs on concatenation, exact affine matching/LCP, persistent interval actions, a static affine LCE index, piecewise affine matching and a block-edit metric. Its dynamic comparison uses the published exact dynamic-string backend of Gawrychowski et al.

For fixed dimension, its claimed exact dynamic operations cost O(log H) with high probability; whole-handle affine equality/LCP are O(1). Its static affine LCE is O(1) and linear-space. The paper explicitly asks about extending the approach to **projective transformations**, whose local homogeneous scale varies by point.

The present projective-line construction extends this recent-frame idea to PGL₂ with repeated/degenerate values supported. It does not claim to invent canonical invariants, cross-ratios, persistence, suffix arrays, RMQ, or the exact dynamic-string backend.

## Other nearby designs

- **Content-Defined Fingerprint Rope**, path `persistent-collections/content_defined_fingerprint_rope/paper/cdfr_paper.tex`, blob `5b8fe0b51065af5953c4238ba6e3088a8b34bccf`: literal string equality, substring equality/palindromes, LCP and shift-invariant diff with Monte Carlo fingerprints. Its expected diff guarantee has an explicit nonperiodic/resynchronization qualification. It does not test equality under an unknown projectivity.
- **Persistent Mosaic Gram**, path `inner-product-indexes/persistent_mosaic_gram_2026-12-03/paper.tex`, blob `dfc206a38b2acf38851663c6776767aa10a92dbd`: dictionary fragments, affine range actions, copying and bilinear correlations.
- **OrbitRope**, path `inner-product-indexes/OrbitRope_research/paper.tex`, blob `c4422b3b6fd42cf5e36ace0d44ec350f3ebcb3f0`: offset/reversal-aware correlations of dictionary fragments, rather than exact equality under an unknown action.
- **Acted Persistent Finger Tree**: lazy range actions and reversal; it does not supply an exact invariant comparison index.
- **PatchForest / PatchFold**: sparse deviations from a fixed monoid baseline; restoration and same-position transplantation depend on the number of live deviations. This is distinct from projective action matching.
- **Fenchel tree**: a persistent polyline with equivariant summaries and lazy plane transformations. Its convex-function queries are distinct; the shared design theme is choosing summaries preserved by the permitted transformations.

## Interpretation of novelty

The concrete new theorem is the move-to-front projective code with **three possible repairs at a seam**, together with exact dynamic and frozen comparison interfaces and the sharply-transitive-action generalization. AffineTracks is expressly credited as the closest architectural predecessor. Static cross-ratio descriptors are classical; the literature search cannot certify historical priority for every combination of operations.

