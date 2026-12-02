# Source inspection and novelty audit

## ProveIt inspection

Accessed via the GitHub connector, branch `main`, on the requested December 1, 2026 snapshot. Read the directory listing for `docs/theorems`, the theorem overview README (complexity-related entries), the `web` directory and its vendor and TCS subdirectories. The following source statements were retrieved as text; these are source blob identities, not commit IDs.

| Path in `VladimirReshetnikov/ProveIt` | Blob SHA | Role |
|---|---|---|
| `docs/theorems/README.md` | `15f7912a39bacc3e040300a0538689e061ea5d2a` | Package inventory and overlap screen |
| `docs/theorems/web/README.md` | `985b403abcdc6749a166aefe6a974b19fb85d911` | Vendor scope and pinned revisions |
| `docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md` | `5c346ed84c9aad974741786ddb47d6bb79bf68f1` | AF-E01 uniform width/variable exact counting; principal premise |
| `docs/theorems/web/openai/theoretical-computer-science/378-disproof-of-the-exponential-time/378.1-the-exponential-time-hypothesis-is-false.md` | `734300dc2f30bd148ece70919487e8c6d89cd921` | Fixed-width variable bound and polynomial space; binary-gate prior lower bound |
| `docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md` | `d7324932a038d53bf3eb03702dede6b15c693127` | Screened candidate alternate direction, not used |
| `docs/theorems/web/openai/theoretical-computer-science/138-subset-sum-in-time/138.1-subset-sum-in-time.md` | `1ca98727c0dae71c9841cb758a389cbd0eac6009` | Screened candidate alternate direction, not used |

Also read the package README files for `ai_theorem_consequences_2026-12-01`, `ai_math_research_extensions_2026-12-01`, `quantum_energy_density_2026-12-01`, `sparse_lowrank_exact_research`, `sparse_lowrank_hamiltonian`, and `rank_interaction_counting`. Read `docs/theorems/packages/ai_theorem_consequences_2026-12-01/enp_circuits/paper.tex` in full: its witness-language strategy and Jahanjou–Miles–Viola interface motivate Section 4; its own binary-basis lower bound is not a new result of this paper. No repository writes were made. The 857 KB RESULTS.md and all 375 OpenAI catalog families were not exhaustively reviewed.

Primary premise links, pinned to the vendor commits identified by the catalog:

- [Anthropic MainResults.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/MainResults.lean), via the [AF-E01 catalog statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md). The uniform variable-dependent bound is essential for the simultaneous growing-width result.
- [OpenAI ETH source](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L73-L85), via [catalog family 378](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/378-disproof-of-the-exponential-time/378.1-the-exponential-time-hypothesis-is-false.md). Used for the fixed-width polynomial-space variant.
- [ProveIt binary lower bound](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/ai_theorem_consequences_2026-12-01/enp_circuits/paper.tex).

The source statements are accepted, not independently verified. The vendor Lean source links are provided for reproducibility; no Lean build was run.

## External literature screen

Targeted web queries were conducted for extended gate bases, signed long-clause selectors, variable-width DNF circuit counting, exact minimal domination counting, and local reductions. Particularly relevant records:

- [Wu and Wang, Circuit Lower Bounds for Extended Gate Bases from Subexponential Counting, arXiv:2611.02560](https://arxiv.org/abs/2611.02560) (November 2, 2026). The abstract and indexed summary report a bound for unrestricted-depth AND/OR with binary XOR, and a separate bound for bounded-binary gates with budgeted arbitrary XOR/symmetric gates. These are acknowledged as prior art. The present argument instead permits arbitrary width-k DNF/CNF gates and weighted modular gates jointly, with variable k and q in one quantitative budget. The overlap check used the abstract/indexed theorem descriptions, not a full independent reading of that paper.
- [Bannach, Demaine, Gomez and Hecher, A Novel Reduction from #SAT to #2SAT Based on Symmetry: Simply Drop the Large Clauses](https://doi.org/10.1137/1.9781611978964.19), SOSA 2026. The signed-selector idea and sign removal by two unweighted counts are known. Our specific bounded-term-width gate identity and combination with modular filtering are given with proof.
- [Jahanjou, Miles and Viola, Local reductions](https://arxiv.org/abs/1311.3171), ICALP 2015. The local clause-address generator provides the linear-size verifier skeleton.
- [Bhattacharjee, Subexponential Weighted Counting and Exact Optimisation, companion source/verification archive](https://zenodo.org/records/23718560). The indexed abstract reports numerous subexponential counting consequences, including ordinary dominating sets and weighted counts; these are not treated as novel here. The minimality/prime-implicant enumerator is a separate result.
- [Vandebroek, Limits of Inclusion–Exclusion Certificates for Subexponential SAT Counting](https://www.alphaxiv.org/abs/2611.inclusion-exclusion-certificates-sat-counting). Its indexed abstract motivates caution about removing the dense-variable logarithmic loss; its results are not used in the proof.

This is a targeted overlap review, not a comprehensive priority survey. No claim of first publication is made. All reductions are derived directly in the manuscript; the only nonstandard algorithmic input is the explicitly stated upstream count theorem (plus the fixed-width space premise when used).
