# The rational four-bounce problem for nearly spherical algebraic billiards

Research package, 2026-12-02. The paper proves an unconditional construction reducing rational solvability of quadratic residuals to the existence of rational four-bounce billiard trajectories. Undecidability and the Turing-degree assertions use the accepted OpenAI family 004 premise. The result is a candidate research contribution, not independently refereed or formally verified.

## Contents

- `paper.tex`, `paper.pdf`: complete proof (10 pages).
- `compiler.py`: exact compiler from a quadratic residual list to the factored octic equation, with explicit near-roundness certificates.
- `verify.py`: exact symbolic and finite regression checks, including both a soluble and an insoluble instance.
- `soluble.json`, `insoluble.json`: input examples; `*_compiled.json`: their sparse polynomial and scale outputs.
- `explicit_square.json`: exact rational impacts and scaled rational unit velocities, including flight times.
- `verification.json`: results of running the verification script.
- `sources.json`: provenance of the imported results and related work.

## Reproduce

Requires Python 3.10+ and SymPy (tested with 1.14.0). Run from this directory:

```sh
python -m pip install -r requirements.txt
python verify.py
python compiler.py soluble.json my_compiled.json --epsilon 1/100
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Input format: `n` is the number of variables, `residuals` is a nonempty array of polynomials, each an array of monomials with integer `coefficient` and `exponents` (nonnegative integers whose sum is at most 2). An empty monomial array represents zero. The compiler adds a dummy variable forced to zero when n is odd, to make the ambient dimension even. It gives P as a sparse integral quartic, and H in the exact factored form `2*M^2*((sum_i X_i^2)^4-1)-P(X)^2`. The scaled table is defined by `H_prime(p)=256*H(T*p/2)`, with T the repeated 2x2 rational similarity specified in the paper. These representations avoid unnecessary dense degree-eight expansion.

The finite checks do not prove the imported rational Hilbert-tenth theorem or certify the universal statements by computer. In particular the negative example is proved insoluble mathematically, not by searching a bounded list of rationals. Local tests verify nine primes at four precisions for each example (including homogeneous coordinates at p=13); the proof covers all primes. There is no actual p-adic billiard flow claim.

No repository writes were made.
