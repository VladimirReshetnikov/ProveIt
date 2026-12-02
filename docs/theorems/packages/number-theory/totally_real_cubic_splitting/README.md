# Undecidable totally real cubic splitting

Research note, 30 November 2026. The main theorem is conditional on the claimed OpenAI negative solution of Hilbert's tenth problem over Q (family 004), assumed correct in the request. A separate refinement uses AxiomMath's totally real ERH theorem. The geometric/arithmetic reduction is proved in the paper. The Anthropic catalogue was consulted but no Anthropic theorem is needed.

## Files
- `paper.tex` — complete LaTeX research note, with proof, dependencies, limitations, and further questions.
- `paper.pdf` — compiled nine-page PDF.
- `compiler.py` — standard-library Python compiler from an arbitrary sparse integer polynomial to a bounded-incidence quadratic system. It also constructs finite modular witnesses.
- `check.py` — exact tests, requiring SymPy (tested with 1.14.0).
- `checks.txt` — output of the tests; 1,122 rational, algebraic-number and modular assignments checked.
- `example_input.json`, `example_compiled.json` — source and output for F(x)=x^2+1. This is a known insoluble instance over Q, yet the output has local integral points at every prime and has explicit points of coprime degrees over fixed fields.

## Reproduce
```
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python -m pip install sympy==1.14.0
python check.py
python compiler.py example_input.json -o example_compiled.json
```

The input JSON has `n` variables and a `terms` list whose entries are `[integer coefficient, [nonnegative exponents]]`. A zero polynomial can have an empty list. In output equations, each term is `[coefficient, [variable names]]` and a repeated name denotes a square; an empty name list denotes the constant monomial. Each equation is the sum of its terms set equal to zero. The original variables plus `z1`, `z2`, `t`, `u` are independent coordinates before imposing the final relation; all others are gate coordinates or inverses.

The tests do not verify the new theorem in a proof assistant or certify the assumed upstream manuscripts. The proof's novelty is a candidate, not a comprehensive precedence determination. No algorithm for deciding arbitrary rational solvability is supplied or claimed.
