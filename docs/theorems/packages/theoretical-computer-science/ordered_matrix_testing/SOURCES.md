# Source and assumption ledger

Repository inspection via GitHub, December 1, 2026. No files were changed in the repository.

- [ProveIt main theorem index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `8a9c4b84b53ee170be4884ce77315c18c4b4fe55`: reports 188 research packages, and distinguishes delivered proofs from independently checked or formalized results. The package index was screened, not all 1,402 statements independently examined.
- [Web theorem catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `985b403abcdc6749a166aefe6a974b19fb85d911`: organizes Anthropic, OpenAI and AxiomMath result families. The OpenAI index and selected combinatorics families 158, 161, 175, 190 and 192 were inspected; family 190 selected.
- [Family 190 statement file](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/190-polynomial-removal-fails-for-ordered/190.1-polynomial-removal-fails-for-ordered.md) and [scope notes](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/190-polynomial-removal-fails-for-ordered/lean.md).
- [GRH README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/Analysis/GeneralizedRiemannHypothesis/README.md) reviewed for orientation, but not a mathematical dependency.

## Imported mathematical inputs

OpenAI, *Polynomial removal fails for ordered binary matrices*, September 25, 2026, pinned at `3344da59991ed94f9ba711217b29c1d760badfa6`.

- [01-introduction.tex](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Polynomial-removal-fails-for-ordered-binary-matrices-September-25-2026/build/sections/01-introduction.tex): theorem and canonical-sampling consequence.
- [02-construction.tex](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Polynomial-removal-fails-for-ordered-binary-matrices-September-25-2026/build/sections/02-construction.tex): exact binary pattern, tree matrix, block ordering, mode roles and entries. Reproduced algorithmically in the Python script, with zero-based indices.
- [03b-count.tex](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Polynomial-removal-fails-for-ordered-binary-matrices-September-25-2026/build/sections/03b-count.tex): `prop:copy-count`, every copy hits a designated one of 2^h diagonal leaf cells. Imported as stated in the catalog.
- [04-distance.tex](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Polynomial-removal-fails-for-ordered-binary-matrices-September-25-2026/build/sections/04-distance.tex): `prop:distance`, every binary H-free repair changes at least 4^h cells. Imported as stated in the catalog.
- [05-conclusion.tex](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Polynomial-removal-fails-for-ordered-binary-matrices-September-25-2026/build/sections/05-conclusion.tex): `cor:canonical-testing`, lower bound for uniform row-column sampling with direct-copy rejection.
- [Lean scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/190.md): reports the formalization of failure of a polynomial removal bound. The scope is not a fresh Lean run of the two propositions or of this note.

## Context and targeted novelty search

- Alon, Ben-Eliezer, Fischer, Testing hereditary properties of ordered graphs and matrices, [arXiv:1704.02367](https://arxiv.org/abs/1704.02367).
- Alon, Ben-Eliezer, Efficient removal lemmas for matrices, [arXiv:1609.04235](https://arxiv.org/abs/1609.04235), Order 37 (2020), 83–101.
- Goldreich and Trevisan, Three theorems regarding testing graph properties, Random Structures & Algorithms 23 (2003), 23–57, [author-hosted source](https://theory.stanford.edu/~trevisan/pubs/gt03.pdf). Ordinary unordered graph canonicalization uses arbitrary vertex permutations, unavailable for ordered matrix properties.
- Canonne and Gur, An adaptivity hierarchy theorem for property testing, [accepted version](https://www.repository.cam.ac.uk/items/73b70279-d662-43f0-b591-98afd3ce529c). General property-testing adaptivity separations are already known.

Searches were focused on ordered matrix testing, canonical vs arbitrary query models, one-sided error and adaptivity. No matching specific transfer was found in the inspected results. This is not a claim of exhaustive literature or repository coverage, or of established priority.
