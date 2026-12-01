# Finite integral point sets of noncomputable size

- `paper.tex`, `paper.pdf`: complete mathematical argument and literature/scope discussion.
- `compiler.py`: executable symbolic compiler from an arbitrary integer polynomial to the two-equation family, including regression checks.
- `toy_instance.json`: explicit worked example, equations, sections and exact counts.
- `verification.txt`: output of the executed regression checks.

## Build and run

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
python -m pip install sympy
python compiler.py
```

The theorem uses the single-fold representation theorem from OpenAI/math, family 242, as an assumption, consistent with the research request. The code implements the entire subsequent algebraic compiler, not the single-fold construction itself. No explicit universal halting polynomial coefficients are claimed, and the new proof is not Lean-formalized. The toy instance is illustrative, not a numerical implementation of undecidability. The novelty claim is limited to the specific combination of properties established in the manuscript; historical priority has not been independently verified.
