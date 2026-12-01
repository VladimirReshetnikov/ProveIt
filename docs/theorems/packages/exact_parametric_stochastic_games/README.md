# Exact parametric stochastic games with polynomial delay

Research note, December 1, 2026.

## Main contribution

Given an explicitly encoded turn-based, zero-sum stochastic game whose rational-function affine Bellman continuation rows are nonnegative and strictly substochastic throughout (0,1), enumerate the minimal piecewise-rational value diagram, optimal stationary policies and exact algebraic breakpoints in output-sensitive polynomial bit time, assuming Theorem 11 of the November 24, 2026 OpenAI manuscript. If the diagram has B pieces and the input length is L, the bound is (B+1)L^{O(1)}, with polynomial delay and polynomial workspace excluding output. An earlier quasipolynomial stochastic mean-payoff oracle suffices for a weaker quasipolynomial-delay bound.

The extension is the global continuation theorem, not the upstream pointwise polynomial-time or priority mean-payoff theorems. The tent-map example has exactly 2^k pieces with 3(k+1) live states and constant stopping gaps. This is an explicit-output lower bound, not a numerical evaluation lower bound.

## Files

- `parametric_games.tex`: complete human-readable proof, bounds, construction, novelty audit, applications and research questions.
- `parametric_games.pdf`: compiled nine-page manuscript.
- `reference.py`: executable exact continuation prototype and test suite. It uses an exhaustive numerical solver on tiny cyclic cases and DAG evaluation on acyclic cases, not the upstream asymptotically fast solver. Tests also recompute certificate data and verify residual signs in the reported pieces.
- `verification.txt`: executed test log (15 games, 47 pieces).
- `sources.md`: source provenance and inspected scope.
- `requirements.txt`: numerical test dependency.
- `SHA256SUMS`: integrity hashes.

## Reproduce

```sh
python -m pip install -r requirements.txt
python reference.py
pdflatex -interaction=nonstopmode -halt-on-error parametric_games.tex
pdflatex -interaction=nonstopmode -halt-on-error parametric_games.tex
sha256sum -c SHA256SUMS  # before regenerating files
```

The manuscript is a conditional mathematical derivation accepting the specified upstream theorem, as requested. The finite tests check the reduction, not the upstream theorem or asymptotic performance. No Lean formalization or independently certified worldwide novelty is claimed. The polynomial bound requires dense coefficient lists for rational functions and strict contraction in the open interval; it is output-sensitive, not an input-only polynomial bound.
