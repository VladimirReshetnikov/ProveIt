# Existing-design review for the parameter-renaming index

## Review anchor and coverage

- Repository: VladimirReshetnikov/ProveIt.
- Inspected snapshot: `ddb1723a2ab4317ff2fa8bebdb4c9888a2130e60`, commit authored 2026-12-04T01:36:40Z (December 3 in the user's timezone).
- Catalog: `docs/design/README.md`, Git blob `52fa3d39068d2ef53c432fbbb7e38e78d83d9651`.
- The catalog table totals 45 designs in 11 families. The snapshot also contains the 11 root-level ZIPs below, not yet included in that catalog text.
- A later read observed main at `14855a12f5fa1fc20d94e5198cd9a5e065275d6b`; its catalog README blob was unchanged. The table below records the actual inspected archive blobs, not an assertion that no subsequent files exist.
- Durable7 comparison anchor: `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`.

The review examined the complete design index, the latest archives' README/abstracts and selected relevant sections, and the relevant portions of the three closest source papers below. Code from these upstream archives was not independently revalidated for this review.

## Eleven recently added archives

| Archive in docs/design | Git blob SHA | Main interface |
|---|---|---|
| BranchPath_research_2026-12-03.zip | `ef21715f7916e702c212ceae118776220e4f22e7` | Persistent directed distances under edge insertions/weight decreases |
| RangeInverse_2026-12-03.zip | `b4e73c9551de8e81c99e7fdd16d88e70f66248f3` | Persistent matrix rectangle additions and inverse block sums |
| cactus_transport_sensitivity.zip | `8722996a7491ea90bca342390cb932b6cc66c526` | Sparse exact transport changes on fixed cactus networks |
| dynamic_hamming_shells.zip | `4061ec7fa5e7f662d8f3573b9caa974f2aa6536c` | Radial updates and distance histograms on the Boolean cube |
| fenchel-tree.zip | `8c09c8a18048b008e98a0884f5b30cecfbf57877` | Persistent convex piecewise-linear-quadratic function algebra |
| forkflow_research.zip | `bf9615d0ecd4183b588561d0176124880e09b3e4` | Persistent weighted DAG path sums and scenario sensitivity |
| marked_path_histograms.zip | `27055b72ea3438d3248d99ea314f785666879549` | Marked-route coverage histograms and sensitivities |
| panelpatch_research_2026-12-03.zip | `ea00f0dd773e4076f7abd960f8c3ba6dc37a98a8` | Persistent inverse panels, sparse certificates and coordinate sandboxes |
| patchforest_2026-12-03.zip | `a480c90cf04d3236b6e360234f2d2316b5154816` | Sparse persistent tree inference and monoid overlays |
| scale_sample_tree.zip | `79376a790d4958998d9e527e9e12bf4b3c7cfb7f` | Persistent key-ordered reweighting and weighted batch sampling |
| shortcut_transport.zip | `3d4f02012a384cd662fa274c01e6875137a03a3b` | Exact transport after adding links to a fixed tree |

Each archive has a pinned URL of the form

`https://github.com/VladimirReshetnikov/ProveIt/blob/ddb1723a2ab4317ff2fa8bebdb4c9888a2130e60/docs/design/<archive-name>`.

These mostly target matrix arithmetic, path/transport sensitivity, sparse overlays, convex functions or sampling. None of their inspected descriptions supplies the proposed arbitrary-symbol-bijection window-query interface.

## Closest indexed designs and what must be credited

| Existing design | Source path | Git blob SHA | Relation to the proposed construction |
|---|---|---|---|
| affine_tracks | docs/design/string-indexes/affine_tracks/affine_tracks.tex | `eac5b4cea54e9081242b65214935341d4b8c035c` | Persistent comparisons modulo invertible affine maps of numeric point sequences. It already motivates canonical encodings for transformation-invariant comparisons; arbitrary categorical bijection is a different equivalence relation. |
| Content-Defined Fingerprint Rope (CDFR) | docs/design/persistent-collections/content_defined_fingerprint_rope/paper/cdfr_paper.tex | `5b8fe0b51065af5953c4238ba6e3088a8b34bccf` | Persistent exact-content string hashes, equality, LCP and diffs. Hashing and persistent string comparison are established ingredients; its literal-string fingerprint does not directly canonicalize query-time parameter renaming. |
| ForkDistinct | docs/design/range-query-indexes/forkdistinct_research_2026-12-03/paper.tex | `3b5354aecdc331433d5e54ac1f1ca6055ba91265` | Most direct structural predecessor. Its Local changes lemma proves at most 1+2K affected predecessor positions after a substitution and uses persistent occurrence sets. For K=1 this is exactly the three-row repair lemma reused here. Its aggregate is category-set/frequency intersection; ours is position-weighted canonical-code fingerprinting and obstruction extraction. |

Pinned links:

- https://github.com/VladimirReshetnikov/ProveIt/blob/ddb1723a2ab4317ff2fa8bebdb4c9888a2130e60/docs/design/string-indexes/affine_tracks/affine_tracks.tex
- https://github.com/VladimirReshetnikov/ProveIt/blob/ddb1723a2ab4317ff2fa8bebdb4c9888a2130e60/docs/design/persistent-collections/content_defined_fingerprint_rope/paper/cdfr_paper.tex
- https://github.com/VladimirReshetnikov/ProveIt/blob/ddb1723a2ab4317ff2fa8bebdb4c9888a2130e60/docs/design/range-query-indexes/forkdistinct_research_2026-12-03/paper.tex

## Novelty boundaries

Baker's predecessor encoding, the constant-size predecessor repair, orthogonal range aggregation, polynomial fingerprints, AVL path copying and join-based bulk updates must be credited as inherited techniques. The proposed contribution is their fully specified persistent substitution/internal-window composition, the tagged geometric fingerprint contract, atomic batch accounting, and an always-valid negative obstruction API. This source review establishes separation from these inspected designs. It does not establish worldwide publication priority or superiority to every possible dynamic parameterized-matching construction.

The single-edit and query bounds are unconditional data-structure bounds. They do not depend on the recent fast matrix multiplication assumptions used by many of the other catalog designs. Positive equality is Monte Carlo; exact diversity counts and returned negative witnesses are deterministic.

