# Provenance and dependency ledger

The source directory was inspected through GitHub, including the `web` subdirectory, on December 1, 2026. The catalog is large (the web README records 375 OpenAI result families plus Anthropic and AxiomMath projects); this was a targeted complexity-theoretic investigation, not a line-by-line audit of every theorem.

Repository: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems

Web catalog: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web

The following blob identifiers were returned by GitHub for the inspected files. They identify the exact source snapshots independently of future changes to `main`.

| Role | Relative path below `docs/theorems/` | Git blob SHA |
|---|---|---|
| Main theorem index, duplicate check | `RESULTS.md` | `b3c725393fcb2b172f5dd81f78c7dd9abe3e23d1` |
| Imported exact counting input AF-E01 | `web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md` | `5c346ed84c9aad974741786ddb47d6bb79bf68f1` |
| Related independent source: counting, fixed density, classical lower bound | `web/openai/theoretical-computer-science/378-disproof-of-the-exponential-time/378.1-the-exponential-time-hypothesis-is-false.md` | `734300dc2f30bd148ece70919487e8c6d89cd921` |
| Existing deterministic circuit transfer and JMV reduction | `packages/ai_theorem_consequences_2026-12-01/enp_circuits/paper.tex` | `7d7e8482e3502cca0103a750e5892ecbcd7f3e53` |
| Imported algebraic probability simulation lemma, related quantum lower bound | `packages/ai_math_research_extensions_2026-12-01/quantum/quantum_lower_bounds.tex` | `3e759a605614e3b9fd2dd8fd4034d632b4f0c4f4` |
| Related signed-projection idea, not a necessary premise | `packages/signed_multicover_research/paper.tex` | `28fa7eac036158646674a2b9b1743a9b84950c82` |

Upstream references:

- Anthropic: https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/MainResults.lean . This is the accepted counting theorem; no upstream Lean build was executed here.
- OpenAI family 378: https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026 . The related result was read in the ProveIt web catalog. It is not necessary in addition to AF-E01.
- Jahanjou, Miles, Viola, *Local reductions*, Theorem 1, https://arxiv.org/abs/1311.3171 . The local, linear-gate clause-generator consequence is used explicitly.
- Žák, *A Turing machine time hierarchy*, TCS 26 (1983), 327–333. Standard nondeterministic time hierarchy.
- Vyas and Williams, *Lower Bounds Against Sparse Symmetric Functions of ACC Circuits: Expanding the Reach of #SAT Algorithms*, https://doi.org/10.1007/s00224-022-10106-8 . Related prior work on using counting rather than decision SAT to establish circuit lower bounds. It is not an imported premise for the new result.

The new work is the signed/quantum shared-index moment interface for arbitrary numbers of copies, polynomial energy verifier (including the soundness for arbitrary malformed algebraic readouts), coefficient-size-controlled interpolation, and quantitative hierarchy transfer for the resulting readout models. The deterministic and exponentially accurate quantum baseline lower bounds are credited to the existing sources. Novelty is not certified by the limited repository and literature search.
