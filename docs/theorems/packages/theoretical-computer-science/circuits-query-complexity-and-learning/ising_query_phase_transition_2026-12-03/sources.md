# Source provenance

Accessed 3 December 2026 through the GitHub connector, with targeted public literature searches.

## ProveIt repository

- Requested directory: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems
- Web catalog: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web
- Main branch head returned by the connector: `8c0fe4ad7ebc614d59b6cca060d517674eae9ac1`.
- Top-level README: `docs/theorems/README.md`, blob `9262836e52c706bd959515b942f8ee5b40c441bd`; it reports 377 research packages. The results index `docs/theorems/RESULTS.md`, blob `c062880da6e78d6036a9350419e2f96db8e3dc74`, was retrieved and screened selectively. This was not a complete reading of its approximately 1.9 MB of text.
- Web index: `docs/theorems/web/README.md`, blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`; vendor indexes for OpenAI, Anthropic and AxiomMath were inspected; the OpenAI TCS, probability and convex geometry category indexes and selected result-family synopses were inspected. Other vendors were alternative starting points, not proof dependencies.
- Directly relevant prior paper (LaTeX source read): https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/probability-and-statistical-mechanics/ising_locality_and_smooth_volume_2026-11-30/critical_ising_locality.tex ; blob `33c4ee08e84f7ad7eac427c9f10698cd83186cab`. It bounds determining radius at the reconstruction threshold. The new manuscript instead treats arbitrary adaptive query count, not only the radius, and extends the obstruction to the uniqueness threshold and to general moments.

## Accepted external premise

- OpenAI family 236, *The sharp factor-of-IID threshold for the free Ising model on regular trees*, 26 September 2026. The catalog statement and Lean scope were read:
  - https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/probability-and-statistical-mechanics/236-the-exact-factor-of-iid-threshold/236.1-the-sharp-factor-of-iid-threshold.md (blob `ee6453d5abc43b7305d61572a55d11844785eff1`)
  - https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/probability-and-statistical-mechanics/236-the-exact-factor-of-iid-threshold/lean.md (blob `48de3077fba08633bd777666b11f0d339c6793bf`)
  - Upstream pinned source: https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-sharp-factor-of-IID-threshold-for-the-free-Ising-model-on-regular-trees-September-26-2026
  - Lean scope: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/236.md
  - Exact upstream comparator: `OAI.Problem367.free_ising_factor_iff_threshold`. The scope excludes finitary coding and query/radius complexity. The accepted premise is used only to establish measurable existence/nonexistence and existence of arbitrarily accurate block approximants in the indicated parameter range. No upstream Lean build or independent audit was performed.

## Prior work consulted for comparison

- R. O'Donnell, M. Saks, O. Schramm, R. A. Servedio, *Every decision tree has an influential variable*, FOCS 2005, pp. 31–39. https://arxiv.org/abs/cs/0508071 . Classical revealment/resampling antecedent.
- Y. Spinka, *Finitary coding for the sub-critical Ising model with finite expected coding volume*, EJP 25 (2020), paper 8. https://doi.org/10.1214/20-EJP420 . Addresses Euclidean lattice coding volume.
- P. Galicza and G. Pete, *Sparse reconstruction in spin systems II: Ising and other factor of IID measures*, PTRF 195 (2026), pp. 1359–1454. https://doi.org/10.1007/s00440-025-01395-4 . Theorem 1.9, Lemma 4.4 and Remark 4.5 discuss coding volume, covariance and susceptibility; closely related to the first-moment estimate.

No claim of first discovery is made for classical cluster sampling, standard branching-process facts or transcript resampling. The research candidate is the all-positive-fractional-moment weighted covariance theorem for arbitrary sparse adaptive inspections on regular trees and its exact/approximate consequences. The search was targeted, not a systematic bibliographic review; global novelty is unverified.
