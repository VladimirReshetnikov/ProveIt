# Source inventory

Repository: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems

Both directories were enumerated via the GitHub connector. Selected files were read, not every one of the several thousand catalogued statements. Blob SHA identifiers below refer to the content reported by the connector for the main-branch snapshot inspected on December 2, 2026.

| Path relative to `docs/theorems/` | Blob SHA or scope | Use |
|---|---|---|
| `README.md` | `383fb84b722c9f7e72cb7bb46520b70d803d9509` | Indexed research packages, selected complexity entries; overlap screen |
| `web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Vendor inventory, source commits, scope |
| `web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/statements.md` | `9fe17b4108f523032e234f928483f233a8d5b1f3` | AF-V01 main premise; AF-V02 optional border extension |
| `web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md` | `5c346ed84c9aad974741786ddb47d6bb79bf68f1` | Read; not used |
| `web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md` | `d7324932a038d53bf3eb03702dede6b15c693127` | Read; not used |
| `web/hexagon_complexity_catalog.tex` | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | Section headings and selected thematic lines |
| `web/openai/theoretical-computer-science/README.md` | Category index | Candidate sources |
| `web/openai/theoretical-computer-science/120-almost-linear-time-exact-matching/README.md` | Family synopsis | OA120.1 randomized algorithm, secondary premise |
| `web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/README.md` | Family synopsis | Read; not used |
| `web/openai/theoretical-computer-science/113-approximate-counting-and-entropy/README.md` | Family synopsis | Read; context only |
| `web/openai/theoretical-computer-science/131-rapid-mixing-of-graph-switches/README.md` | Family synopsis | Read; not used |

Catalog pins Anthropic to `487d55985d80f85f6b749248c513ec43eae38336` and OpenAI to `3344da59991ed94f9ba711217b29c1d760badfa6`.

## Literature check

Search terms included `expected maximum matching` / `expected matching number` with `#P-hard`, `probabilistic graphs`, `stochastic matching`, `matching reliability`, and `bounded degree`. The most relevant retrieved contemporary paper was Soheil Behnezhad, *Stochastic Matching with Polynomial Degree*, https://arxiv.org/abs/2611.03367 (November 2, 2026), addressing sparsification rather than computing the expected optimum exactly. OpenAI's matching manuscript contains the related alternating-port perfect-matching gadget: https://github.com/openai/math/blob/main/preprints/Almost-Linear-Time-Maximum-Cardinality-Matching-in-Sparse-General-Graphs-September-24-2026/build/sections/09-uniformization.tex . Our proof establishes the maximum-cardinality identity, which is necessary for the expectation transfer. Classical sources for the binary permanent and bounded differences are cited in the paper.

The targeted search is not sufficient to prove literature novelty. The exact lower bound, derivation, approximation scheme and degree threshold are the candidate contribution; individual tools have classical antecedents. The imported result is accepted by premise, not audited or Lean-checked. The full root RESULTS.md and all individual packages were not exhaustively reviewed.
