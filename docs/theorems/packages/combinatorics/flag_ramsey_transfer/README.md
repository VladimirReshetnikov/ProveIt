# Ordered-container transfer for multicolor Ramsey numbers

Research package, 2026-12-02.

Main theorem: for fixed s0 >= 5, s1,...,sm >= 4 and h >= 0, put B = sum_{i>=1}(si-2), A = s0-2+B+h. For every epsilon > 0 the manuscript proves, conditional on specified catalog results,

    R(s0,s1,...,sm,3,...,3,t) >= c t^(A+1)/(log t)^(A+B+epsilon).

The matching polynomial exponent and general upper bound with denominator (log t)^A are known. The new part is an ordered, position-dependent domain schedule for transferring high-probability independent-label Ramsey constructions through additional larger-clique-free flag layers. The earlier triangle transfer is imported. For example R(6,6,t) gets denominator (log t)^(12+epsilon), compared with exponent 16 from the direct flag-overlay benchmark. This is an improved lower bound, not a complete sharp-logarithm solution. Literature priority and formal verification are not established.

## Files

- `paper.tex`, `paper.pdf`: manuscript with complete new arguments, precise imported inputs, proof of the transfer, asymptotic corollary, and limitations.
- `SOURCES.md`: source paths, observed blob hashes, and exact dependency/novelty ledger.
- `verify.py`, `verification.txt`: deterministic finite regression tests and recorded output. No third-party Python libraries. Checks the finite marking/replay mechanism, not the asymptotic proof or imported results.
- `Makefile`: repeatable local build and test.
- `SHA256SUMS`: digests for these files.

## Reproduce

Run `make` (requires Python 3, pdflatex, and standard AMS/Latin Modern packages) or run `python3 verify.py` and compile `paper.tex` twice with `pdflatex -interaction=nonstopmode -halt-on-error`.

No changes were made to ProveIt. The PDF was compiled from the included source. The stated catalog inputs are accepted as correct per the user's instruction.
