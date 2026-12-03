# Source provenance

The GitHub connector was used to inspect the theorem and web indexes, relevant computer-science subdirectories, the following source statements and related package manuscripts, and to filter the large RESULTS.md index for related claims. This was a targeted review, not a reading of every theorem. The catalogued inputs are assumed true as requested.

## Premises

- [Anthropic AF-E01, uniform k-CNF counting](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md), retrieved blob `5c346ed84c9aad974741786ddb47d6bb79bf68f1`. [Upstream Lean statement](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/MainResults.lean). The uniformity in k is essential. No Lean build was performed here.
- [OpenAI 378.1, The Exponential Time Hypothesis is False](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/378-disproof-of-the-exponential-time/378.1-the-exponential-time-hypothesis-is-false.md), blob `734300dc2f30bd148ece70919487e8c6d89cd921`. [Pinned upstream TeX](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex). Used for the fixed-width polynomial-space claim only.
- [Jahanjou, Miles, Viola, Local reductions](https://arxiv.org/abs/1311.3171), as used in the existing ProveIt circuit lower-bound package; also the classical nondeterministic time hierarchy.

## Closest precedents

- [Superlinear circuit lower bound for E^NP](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/ai_theorem_consequences_2026-12-01/enp_circuits/paper.tex), blob `7d7e8482e3502cca0103a750e5892ecbcd7f3e53`. Better rate for binary gates; narrower model. The witness-bit construction is adapted from this proof.
- [Subexponential exact counting of minimal multicovers](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/signed_multicover_research/paper.tex), blob `28fa7eac036158646674a2b9b1743a9b84950c82`. The signed projection idea is not claimed as new. The present extension uses binomial support conversion, earliest-inconsistent-gate cancellation, and prefix-based ambiguity verification.
- [Exact weighted counting without a weight-bit blowup](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/weighted_counting_transfer/paper.tex), blob `037f8dbdeb61c8d928b55cd57bac890e7b5eb478`.
- Mengyang Wu and Minghao Wang, [Circuit Lower Bounds for Extended Gate Bases from Subexponential Counting](https://arxiv.org/abs/2611.02560), November 2, 2026. The indexed abstract and main-result summary already report the unbounded AND/OR and binary XOR lower bound. That special case is not claimed as new here. The stronger candidate is the whole-CNF/DNF and existential gate model with reachable-input ambiguity bounds and simultaneous width/resource tradeoff. The full HTML was unavailable; comparison is based on indexed summaries. Bibliographic priority is not established.

No repository files were modified.
