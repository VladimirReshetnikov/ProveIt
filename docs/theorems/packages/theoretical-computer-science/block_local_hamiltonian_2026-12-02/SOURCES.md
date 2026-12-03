# Source and dependency ledger

Repository: https://github.com/VladimirReshetnikov/ProveIt (main, as accessed 2026-12-02 through GitHub). The following blob IDs were returned for the inspected files; they identify file contents, not a single common repository commit.

| File under `docs/theorems/` | Git blob SHA | Role |
|---|---|---|
| `README.md` | `ebc6898025d9c5460a606c5aac0a3a775f322c18` | Index, including the 158 TCS packages |
| `RESULTS.md` | `2f6418ef8163ba5e1679190cb546e1668a9350a6` | Result catalog (initial portion examined) |
| `packages/theoretical-computer-science/hamiltonian_feedback_rank_2026-12-01/main.tex` | `bada39eb9b7c73f708e80357a0de4a6badd57773` | Original beta-dependent theorem; cycle filter, rank reduction, precise conditional clique premise and grouping method (sections 2–5) |
| `packages/theoretical-computer-science/cycle_profile_research/paper.tex` | `7d05feb74003a475fbc327d9a8a4a8e5991c9e34` | Prior block-local full-profile and palette bounds (main statements) |
| `packages/theoretical-computer-science/block_holant_research/paper.tex` | `03486340bb12abed0c5b4c3513a66fd3161f00e5` | Related unsigned block-local contraction and histogram constraints (main statements) |
| `web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Web catalog coverage and upstream pins |
| `web/openai/theoretical-computer-science/README.md` | `40b5c60b1e36e1288be84d5cc0bc0a0b2b353067` | OpenAI TCS index |
| `web/hexagon_complexity_catalog.tex` | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | Hexagon complexity survey entry headings |
| `web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/README.md` | `c0895e0c41b20722a2d3e8065fd264b5b261dded` | Upstream paper and Lean links |
| `web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md` | `5c346ed84c9aad974741786ddb47d6bb79bf68f1` | Exact headline uniform k-CNF theorem; not substituted for the stronger appendix interface |

Other candidate packages screened by main statements: `low_rank_product_research`, `anisotropic_theta_complexity`, `cycle_profile_research`, `block_holant_research`. This is a targeted review of the index and selected sources, not an exhaustive reading of all 341 packages and 730 web manuscripts.

## External context (targeted search, not comprehensive priority audit)

- Baitian Li, Counting Perfect Matchings and Hamiltonian Cycles Faster, ICALP 2026, https://doi.org/10.4230/LIPIcs.ICALP.2026.138 (HTML consulted; general exact algorithms and determinant characterization).
- R. Curticapean, N. Lindzey, J. Nederlof, A Tight Lower Bound for Counting Hamiltonian Cycles via Matrix Rank, SODA 2018, https://doi.org/10.1137/1.9781611975031.70 (abstract consulted).
- Counting Hamiltonian cycles in sparse graphs in subexponential time, assuming the new #SAT algorithms, https://hub.valency.io/works/W_v7renkdc (record consulted; related signed Grassmann network method, not the claimed block-local sparse-plus-low-rank bound).

## Dependency distinction

The conditional fast theorem assumes exactly the clique algorithm stated in the prior feedback-rank package. The new sign reduction, block decomposition, corridor compression, and interpolation do not depend on it. The unconditional variant uses exhaustive enumeration of the signed linear kernels. The proof of the grouped solver is conditional; no claim is made that the headline CNF result by itself implies the precise interface. The upstream source proofs are accepted as instructed, not independently checked.
