# Source audit

Retrieved via the GitHub connector on 2026-12-02. The user requested inspection of both `docs/theorems` and `docs/theorems/web`; both directories were enumerated and their indexes read. This is a targeted inspection rather than a line-by-line review of all 205 local packages and 375 OpenAI families.

## Primary upstream theorem

- OpenAI, *The Exponential Time Hypothesis is False*, October 25, 2026.
- Pinned repository commit: `3344da59991ed94f9ba711217b29c1d760badfa6`.
- File: [`build/quantitative-reduction.tex`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex).
- Blob: `80389ac39d987133b71b2ddc2593e6fcdd99871a`.
- Theorem label: `thm:tensor-contraction`, Boolean tensor contraction, in Appendix “A sharper bound for exact counting.”
- The theorem is used with `s = K(q+2)+2`, ring `(Z/2^p Z)[X]/(X^ell)`, `p=K(q+2)+1`, `ell=K+1`, `q=ceil(log2(2+ceil(M/K)))`. The paper proves the size, degree, precision, uniform entry-evaluator and bit-space requirements. The top-level CNF theorem alone is not claimed sufficient.

## ProveIt catalog and relevant comparisons

- [Local index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `e4298dfad69400ce6ed893f48ef73fa7d97d2d56`. It identifies 205 research packages, 1546 statements, and their non-reviewed status.
- [Web index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `985b403abcdc6749a166aefe6a974b19fb85d911`. It identifies the upstream repository snapshots and categories.
- [OpenAI family 378 statement catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/378-disproof-of-the-exponential-time/378.1-the-exponential-time-hypothesis-is-false.md). Explicitly gives subexponential perfect-matching counting in vertex-plus-edge size; our theorem improves the parameter dependence in an incidence-sparse-to-moderate-density regime.
- [Local degree-constrained forest package](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/degree_constrained_forests). README blob `db8653fe6e25290f3a5ee24fb3299e62d7ef6d46`; read its full `forest.tex` proof. Its selected-arc subset ranking and exceptional-row method motivate the present weak-composition encoding for general integer multiplicities. It is credited in the paper.
- [Local signed multicover package](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/signed_multicover_research), README blob `4928c4912b1a6de4831537cf2ae93530592ca35c`. Different scope: minimality of lower-quota covers.
- [OpenAI family 115](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science/115-sampling-and-counting-contingency), README blob `4df5d0fca22b574b9987abb87bce3bb16b5e6402`. Exact ordinary-table sampling and approximate bounded-table counting, not the deterministic exact-count theorem here.
- [Anthropic A3](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md), blob `5c346ed84c9aad974741786ddb47d6bb79bf68f1`. Uniform variable-width CNF counting was inspected but not used.
- [Anthropic A2](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md), blob `d7324932a038d53bf3eb03702dede6b15c693127`. Thin product results were examined as alternative directions but are not dependencies.

## External comparison

- A. Björklund and T. Husfeldt (2008), [Exact algorithms for exact satisfiability and number of perfect matchings](https://portal.research.lu.se/en/publications/exact-algorithms-for-exact-satisfiability-and-number-of-perfect-ma). Classical exponential-time, polynomial-space counting benchmarks.
- [Family 115 overview](https://proofweave.org/publications/openai-math/115) corroborates the distinction between exact sampling and approximate bounded counting. The directly retrieved catalog is the main source used in the paper.

No priority claim is made beyond the comparison above. A dedicated literature review of mass-parameter counting and recent post-ETH transfers would be appropriate before submission.
