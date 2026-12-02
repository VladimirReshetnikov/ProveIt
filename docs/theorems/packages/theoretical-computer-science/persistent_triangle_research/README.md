# The static complexity of fully persistent sparse products

Research note dated 2 December 2026. This package contains an explicit mathematical reduction, its conditional asymptotic consequences, and executable exact regression checks.

## Main results

- One static sparse masked product suffices to answer all weighted cross-version dot products for two independent branching sparse histories. For input size N, it has O(N log N) operand nonzeros and O(N log^2 N) masks.
- Per-edge static triangle counting, static sparse masked products, persistent cross-version queries, fully dynamic offline triangle traces, and insert-only traces starting empty have identical deterministic polynomial time exponents.
- Assuming catalogued OpenAI family 107.1, these offline problems have deterministic word-RAM complexity O_epsilon(N^(18/13+epsilon)). The finite algebraic kernel is transferred to a fixed prime-power quotient ring, so the arithmetic result is not silently treated as a word-RAM theorem.
- Offline batches of m known updates with at most m active edges give amortized O_epsilon(m^(5/13+epsilon)) time per update (including initial processing when T >= m).
- Assuming catalogued Anthropic AF-F14, fixed independent version histories with common inner dimension D <= N^(1/18) admit soft-O(N^2 / D^0.063) preprocessing and soft-O(D^0.437) adaptive online cross-version entry queries. AF-F12 gives a more general tradeoff. Future assignments are not online.

## Files and reproduction

- `paper.tex`: complete manuscript, proofs, model restrictions, prior-work discussion and further research questions.
- `paper.pdf`: compiled manuscript.
- `reference.py`: exact Python reference for the dyadic compiler, static naive and heavy/light oracles, signed bit-plane reduction, version trees, window queries, and weighted triangle traces.
- `verify.py`: deterministic test suite (standard library only).
- `verification.txt`: output of the test run. The reverse reduction checks both insertion/deletion and insert-only variants, with 1,162 query edges in each.
- `sources.md`: inspected source records and novelty audit.
- `Makefile`: rebuild the PDF and run verification.

Run `python3 verify.py` and `latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex`, or `make all`. The Python code uses exact integers and a naive dense multiplication kernel; it does not implement the high-performance matrix multiplication algorithm or the thin-product index and is not a runtime benchmark. The new reductions are written proofs, not machine-checked Lean proofs. The two catalogued results are assumed correct as requested. Publication priority and optimality of the exponent are not claimed.
