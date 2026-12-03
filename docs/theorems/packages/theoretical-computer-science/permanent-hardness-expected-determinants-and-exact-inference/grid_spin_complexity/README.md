# Exact inference on an arbitrarily weakly interacting square lattice

Research note, December 2, 2026.

## Results

Accepting the claimed OpenAI 379.3 permanent lower bound as requested, the paper proves a quantitative exact arithmetic lower bound

    exp(Omega((log N)^2/(log log N)^2))

for the partition function and a single central-site marginal of a full square grid with N sites, arbitrary independent positive unary activities, and an identical fixed positive edge interaction b != 1. The restriction to an arbitrarily small open activity neighborhood, even around zero physical field, does not change the lower bound. It also survives division, bounded-worst-case algebraic comparisons, and coupling sequences b -> 1. The Taylor polynomial of order 2N inherits the lower bound. Under the weaker Anthropic permanent premise alone, replace the exponent by Omega((log N)^(4/3)).

The transfer uses a constant signed planar tile for row/column permutation constraints, a square-grid path simulation, a soft-interaction path identity, and rational reconstruction of the full partition function from one translated central marginal. At weak coupling a direct coupling/transfer-matrix proof gives polynomial-time numerical approximation, so the lower bound is not a numerical approximation result.

## Contents

- `paper.tex` — complete LaTeX proof, source citations, comparisons and limitations.
- `paper.pdf` — compiled research note.
- `verify.py` — compile and verify the signed hard-core tile, degree reduction, port order, assembled permanent examples and edge-path identities.
- `verification.json` — recorded exact output of `verify.py`.
- `verify_inference.py` — rational checks of translation, pinning, interpolation, telescoping, Taylor reconstruction and softening of a small full grid.
- `inference_verification.json` — recorded exact output of `verify_inference.py`.
- `requirements.txt` — verification dependency.
- `SOURCES.md` — source provenance and status.
- `Makefile` — convenience targets.

## Reproduction

Run with Python 3.10+ and NetworkX, and a standard LaTeX distribution with the packages used in the source.

```sh
python -m pip install -r requirements.txt
make verify
make paper.pdf
```

The signed tile and interpolation tests use exact integers and fractions. The tile compiler checks a planar embedding with an outer wheel, connected interior and four leaves. It does not output an orthogonal grid routing: the paper proves the existence of one constant-size tile routing, which would suffice for the asymptotic theorem. The numerical tests are finite checks, not a formalization of the proof. Neither the external permanent lower bound nor global novelty is independently certified. No claim about Boolean P versus NP or finite-precision exact time is made.
