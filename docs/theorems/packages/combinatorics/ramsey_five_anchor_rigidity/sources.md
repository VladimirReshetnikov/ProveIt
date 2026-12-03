# Sources and verification boundaries

Retrieved through GitHub connector, branch `main`, on December 2, 2026. Blob SHAs are file identities, not repository commit IDs.

| Path relative to `docs/theorems/` | Blob SHA | Role |
|---|---|---|
| README.md | e77f14dca6c525c2247b10dc4cce616b5c4dec78 | main index |
| RESULTS.md | 9915d2a736e36270bca954bebaa4b5a88bdd1bc3 | full result inventory searched |
| highlights.tex | df99e0d7062de5c9cf5b19486d402d9ecc33d3e | highlight survey |
| web/README.md | 7c6887e3d6f9ab18c41c51a935a7d66ac425dd01 | external source inventory |
| web/hexagon_catalog.tex | 84d8803d9dfe222bf84535cf7d153ce71ee63067 | related sphere forcing results indexed |
| web/openai/combinatorics/172-classification-of-finite-euclidean/172.1-a-classification-of-finite-euclidean.md | 29433da7d0712d0b2778f70900a8f2b2a465bef7 | imported tensor criterion |
| packages/combinatorics/ramsey-circle/ramsey-circle.tex | 1ac9e03de20464d8417aa6b186065cecd4ce0fd0 | imported quadratic image theorem, circle certificate and descent |
| packages/combinatorics/anchored_spherical_ramsey/paper.tex | 9833622943f9adc301c0640235db6a92f2a36ddf | earlier anchored results |
| packages/combinatorics/ramsey_helly_research/paper.tex | 5a8f3e70386099f800fe30407e3848db71f88b52 | sharp Helly number |
| packages/combinatorics/ramsey_recognition_research/paper.tex | df8bac5f93cf685c2b51038f9d9342d42ef35eac | prior two-group and recognition results |
| packages/combinatorics/elliptic_ramsey_and_related_results/elliptic/elliptic_ramsey.tex | 551d621118625f74c5ca92df81feae0ec6a89d8f | prior elliptic non-two-group examples |
| packages/combinatorics/ramsey-multiplicity/paper.tex | 5883d567d71d85031f7ba253f20188e8d33f2a73 | alternative direction considered |

Also inspected web OpenAI combinatorics indices 159, 161, 170, 171, 172, 189, and the statement of family 379.7 (sunflowers), as possible alternative research directions. These are not dependencies of the new proof. This is targeted source inspection, not a full review of all 730+ catalog manuscripts.

Source root: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems

OpenAI source pinned by web catalog: https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026

Related external literature consulted:
- https://github.com/wstrinz/mobius-ramsey (Möbius invariance)
- https://aixiv.online/abs/2610.01871 (three arbitrary points added to algebraic circle sets)
- https://mathcommunity.github.io/oai-math-revised/papers/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026/ (community bibliography, including Guo's maximal-moduli theorem; bibliography only)

The new claimed contributions are the five-anchor necessity, arbitrary-four-anchor sharpness with unbounded cover number, and arbitrary-five-anchor minimal nine-point obstructions. No independent proof of the imported theorem, new Lean build, or exhaustive priority search was performed.
