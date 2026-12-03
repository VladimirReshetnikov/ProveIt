# Source and dependency audit

## Sole nonclassical premise (assumed)

- ProveIt `docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md`, AF-E01. Blob `5c346ed84c9aad974741786ddb47d6bb79bf68f1` (retrieved via the GitHub connector on 1 December 2026). [Catalog statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md).
- The catalog pins the underlying Anthropic source to commit `487d55985d80f85f6b749248c513ec43eae38336`: [eth/MainResults.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/MainResults.lean).
- One deterministic finite-stack machine, one absolute constant C, uniform over width w, computes exact model counts with time at most floor(2^(C min{w M/sqrt(log2 M), w^2 N log2 log2 N/sqrt(log2 N)})), for N>=4 occurring variables and M>=2 distinct clauses. This is the premise as transcribed by the catalog; the report uses the second bound and treats degenerate inputs directly. Crucially, w may grow with the input. Fixed-width results with unknown width-dependent constants would not suffice. No internal clique or tensor-contraction premise is used. No independent verification of AF-E01 or Lean build was attempted.

## Inspected ProveIt material

- [Top-level index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `1b56cea5a1dc3c90508f8aa890bcc51d345ece88`.
- [Web index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `985b403abcdc6749a166aefe6a974b19fb85d911`; vendor structure, pinned snapshots, OpenAI TCS family index and family 378, Anthropic fine-grained algorithms and arithmetic lower bounds.
- [Rank-interaction counting paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/rank_interaction_counting/main.tex), blob `3423122e62bd1606bdf20d3245bcff151a7347c2`; related but different rank-sensitive internal-clique transfer.
- [Signed multicover package](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/signed_multicover_research), README blob `4928c4912b1a6de4831537cf2ae93530592ca35c`.
- Also inspected README summaries of degree-constrained forests, connected vertex-set relative counting, quantum energy density (path attempted; README not found), sparse four-cycle counting, weighted quantile product, AI theorem consequences, and asymptotic sum formula. These are not mathematical premises of the present note.
- [OpenAI family 378 overview](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/378-disproof-of-the-exponential-time/README.md), blob `d49d5aa0350beb09e8f6d117b7de0e88feb52adb`. Its fixed-width claim is context, not substituted for AF-E01.

## Related work checked online

- Chakraborty, Fried, Meel, Vardi, From Weighted to Unweighted Model Counting (IJCAI 2015), https://ijcai.org/proceedings/2015/103 . Multiplicity-witness chain formulas, a distinct reduction.
- Bhattacharjee, Subexponential Weighted Counting and Exact Optimisation (Oct. 29, 2026), https://hexagonmath.org/2610.00594v1 . Already obtains broad weighted counting/optimization using internal weighted summation; do not claim priority for such applications generally.
- Goenka and Jhanwar, Subexponential-Time Provers for Sparse #SAT (Nov. 30, 2026), https://arxiv.org/html/2611.41330v1 . The HTML body gives 2^{O(n/sqrt(log n))} for sparse #SAT provers, not the malformed exponent in some abstract indexes. No improvement on this exponent is claimed.
- Tulsyan, Exact amplitudes of sparse quantum circuits in subexponential time, assuming the new #SAT algorithms (Nov. 4, 2026), https://hexagonmath.org/2611.00090v1 . Sparse circuit amplitudes; distinct assumptions and circuit model.
- Gheorghiu and Gupte, Subexponential-Time Classical Sampling of Quantum Circuits from Not ETH (Nov. 29, 2026), https://hexagonmath.org/2611.01287v1 . Stronger sparse-circuit exponents for fixed algebraic gate sets, also handles many specific phase gates. The candidate extension here concerns arbitrary binary Gaussian-rational local gates and dense hard projectors with exact conditional simulation, using only AF-E01.
- Alman and Vassilevska Williams (Oct. 5, 2026), https://arxiv.org/html/2610.06783v1 ; Majdoddin (Oct. 12, 2026), https://arxiv.org/abs/2610.17420 . These were screened as alternative directions, not used in the proof. The later work improves original Exact Triangle bounds, which is why the report does not present a small improvement to the original paper as new.

No exhaustive review of the thousands of catalog statements was performed. The novelty claim is a candidate extension and an explicit transfer from the top-level uniform #CNF theorem. Related work may contain equivalent consequences; worldwide priority is unverified. The code is a finite reference, not a test of the upstream machine.
