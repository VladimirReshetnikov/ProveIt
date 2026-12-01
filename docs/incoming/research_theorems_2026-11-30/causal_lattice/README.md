# Integer Structure Makes Gaussian Causality Identifiable

This companion research note proves exact identifiability and a deterministic
polynomial-time recognition/recovery algorithm for acyclic linear models whose
edge coefficients are integers in fixed measurement units. Arbitrary positive
noise variances and Gaussian errors are allowed. Exact path cancellation is
allowed; no faithfulness assumption is used.

## Files

- `causal_lattice.tex`: complete proofs, assumptions, source connection,
  literature context, and finite-sample bounds.
- `causal_lattice.pdf`: compiled nine-page paper.
- `verify_examples.py`: standard-library Python implementation using exact
  rational arithmetic, plus finite example and inequality checks.
- `verification.json`: output of the supplied verification script.
- `source_manifest.json`: source pin and theorem provenance.

## Run

```sh
python3 verify_examples.py > verification.json
latexmk -pdf -interaction=nonstopmode -halt-on-error causal_lattice.tex
```

To use the algorithm from Python:

```python
from verify_examples import matrix, recover_integer_dag

Sigma = matrix([[1000, 1000, 0],
                [1000, 1001, -1],
                [0, -1, 2]])
B, variances, topological_order = recover_integer_dag(Sigma)
```

The convention is `X = B X + epsilon`, so `B[i][j]` is the coefficient of
the directed edge `j -> i`. Returned labels are zero-based.

`round_known_denominator(estimate, q)` implements the separate rounding step
when `q*Sigma` is integral and the estimated covariance is known to be within
`1/(2q)` entrywise. That accuracy assumption cannot be inferred from an
estimate alone.

## Verification and scope

The proof is human-readable mathematics, not a new Lean formalization.
The finite tests check the implementation and examples; they do not replace
the universal proofs. No quantum algorithm is implemented locally.

The broader unimodular Gaussian mixture result uses Anthropic's reported
quantum orthogonal lattice decomposition theorem. The causal root test is a
stronger elementary refinement for the acyclic subclass and does not need
that quantum subroutine. The repository theorem is accepted as a premise.

The polynomial-time result uses exact rational covariance. A known denominator
gives one rigorous route from finite samples to exact recovery. The separate
noise-stability theorem for maximum likelihood is an identifiability guarantee,
not a polynomial-time algorithm for optimizing arbitrary noisy data.

The note describes the causal theorem as a candidate new contribution. A
targeted literature search found no matching result but cannot establish
global novelty or publication priority.
