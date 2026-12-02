# Source inspection and dependencies

Repository accessed via GitHub connector, main branch, on 2026-12-01. Git blob IDs are used to identify the exact inspected versions of the relevant files (where available); the main-branch URLs may subsequently change.

| Path | Git blob ID |
|---|---|
| [docs/theorems/RESULTS.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/RESULTS.md) | `61c37edfd69601f1751d4526a9198a18e9c7b633` |
| [Pair theorem manuscript](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/number-theory/distinguishing_primes_and_binary_automata/arithmetic/distinguishing_primes.tex) | `3e973d2139628b1e1b361d2da656413e5c513956` |
| [docs/theorems/web/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) | `985b403abcdc6749a166aefe6a974b19fb85d911` |
| [OpenAI web catalogue index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/README.md) | inspected index |
| [Anthropic web catalogue index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/README.md) | inspected index |
| [AxiomMath web catalogue index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/axiommath/README.md) | inspected index |
| [GRH project README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/Analysis/GeneralizedRiemannHypothesis/README.md) | `6e142fd434789b145cb89dfd8af05a4178993d33` |

The full results index was searched for headings and relevant pairwise extremality / discrepancy language; selected entries and source manuscripts were read. This is not a line-by-line review of every package or every web theorem. The pair theorem supplies the research question; its core finite-character equality analysis is reproduced in the article. The web AxiomMath ERH material suggests future effective versions but no new ERH or GRH premise is required. The H10 and compact sphere packages were also examined as alternative directions, not used as proof inputs.

## Classical external sources

- Jiong Yang, [Density problems related to the ideal counting functions of number fields](https://doi.org/10.4064/aa251014-28-4), Acta Arithmetica 224 (2026), 353–362.
- E. Warning (1935), second theorem; accessible restatement in D. R. Heath-Brown, [A note on the Chevalley–Warning theorems](https://arxiv.org/abs/1009.3764), equation (3).
- Arno Fehm and François Legrand, [A note on finite embedding problems with nilpotent kernel](https://doi.org/10.5802/jtnb.1215), JTNB 34 (2022), 549–562, Theorem 1.1 (solvable inverse Galois with prescribed splitting).
- Standard finite-group character theory, Chebotarev density theorem, and Artin formalism.

Targeted external searches for simultaneous extremal prime splitting / arithmetic equivalence located the two-field literature and standard auxiliary results but did not establish exhaustive priority. No Lean check or independent referee report was performed.
