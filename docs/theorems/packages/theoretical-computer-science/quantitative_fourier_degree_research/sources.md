# Sources and verification scope

## Repository inspection

ProveIt main branch inspected via GitHub on December 2, 2026. Branch head retrieved: `87037bde26b00260f662d178963db07415363011`.

- [Main theorem index](https://github.com/VladimirReshetnikov/ProveIt/blob/87037bde26b00260f662d178963db07415363011/docs/theorems/README.md): directory organization, package index, and reported coverage.
- [Web catalog index](https://github.com/VladimirReshetnikov/ProveIt/blob/87037bde26b00260f662d178963db07415363011/docs/theorems/web/README.md): vendor structure and pinned source commits.
- [OpenAI family index](https://github.com/VladimirReshetnikov/ProveIt/blob/87037bde26b00260f662d178963db07415363011/docs/theorems/web/openai/README.md): selected relevant families.
- [Family 192 statement](https://github.com/VladimirReshetnikov/ProveIt/blob/87037bde26b00260f662d178963db07415363011/docs/theorems/web/openai/combinatorics/192-boolean-functions-violate-the-square/192.1-unbounded-violations-of-the-square-root.md): reported arbitrary-factor violation.
- [Original source, pinned OpenAI snapshot](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Unbounded-Violations-of-the-Square-Root-Degree-Bound-September-26-2026/build/sections): inspected introduction, finite-observation amplification, reporting rule, and small-width variant; also screened the alternatives and mean-cost sections. The identity in `02-reporting.tex` motivates the new quantitative proof.
- [Existing coin-degree research](https://github.com/VladimirReshetnikov/ProveIt/tree/87037bde26b00260f662d178963db07415363011/docs/theorems/packages/theoretical-computer-science/coin_degree_research): README and theorem statements inspected. Its asymptotic exponent, entire scaling profile, and noisy-gate recursion are not new results here.
- [Existing exact-degree information research](https://github.com/VladimirReshetnikov/ProveIt/tree/87037bde26b00260f662d178963db07415363011/docs/theorems/packages/theoretical-computer-science/exact_degree_statistical_information): README and theorem statements inspected, plus finite fixed-horizon proof. Its explicit partition and statistical simulation lower bounds are not re-claimed here.

Other web family statements inspected during topic selection included 119 (binary information contraction), 170 (off-diagonal Ramsey numbers), and 239 (symmetric random matrix singularity); none is used as a premise in the new proof. The Hexagon complexity catalog's scope and editorial method were inspected in its TeX source. This was a focused source review, not an audit of all packages or statements.

## Classical external result

I. Shevtsova, *On the absolute constants in the Berry–Esseen type inequalities for identically distributed summands*, [arXiv:1111.6554](https://arxiv.org/abs/1111.6554), 2011. The classical iid inequality with constant <= 10 suffices. The proof uses only this weak bound.

## Novelty and proof status

Targeted public searches for quantitative Gopalan–Servedio counterexamples and Fourier dimension/degree tradeoffs located the original paper and an October 31 report on the bound through twelve variables (https://aixiv.online/abs/2610.03284), not an identified source for the specific explicit fixed-batch constants and joint lower envelope. The search is not exhaustive and does not establish priority.

The paper explicitly proves its new statements rather than depending on independent correctness of a recent proof. No Lean replay or formalization has been run. The exact Python checks support the arithmetic and finite identities only. The astronomical construction is specified, not executed.
