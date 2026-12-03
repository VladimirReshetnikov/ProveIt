# Universal extension schemes of planes on smooth cubics

Research note, 2 December 2026. Main result: any projective scheme over a characteristic-zero field is isomorphic to the scheme of one-step extensions of a marked plane on a smooth projective cubic. With a Veronese embedding there is no geometric two-step extension. A fixed degree-six finite étale scheme supplies local extensions everywhere without adding any rational extension. Assuming OpenAI family 004 (as stipulated), this gives halting-degree undecidability of rational maximality of a marked plane even when every completion has an extension. Quadrics satisfy the Hasse principle for this problem, so degree three is sharp.

## Files

- `paper.tex`, `paper.pdf`: complete proof, dependencies, examples and limitations.
- `construct.py`: exact quadratic scheme presentation, padding, cubic family, incidence coefficient equations, projective smoothness test and exhaustive coefficient search. The general search is proved terminating but is not practical in large instances.
- `verify.py`, `verification.txt`: finite exact checks; three explicit smooth cubics, including a fully padded example, coefficient identities, padded Jacobian rank, and the local gadget.
- `SOURCES.md`: consulted source locations and scope.
- `requirements.txt`: Python verification dependency.
- `SHA256SUMS`: file hashes.

## Reproduce

```sh
python -m pip install -r requirements.txt
python verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
sha256sum -c SHA256SUMS  # before rebuilding the PDF
```

The code verifies examples over Q via Gröbner bases and exact polynomial identities; it does not independently verify the imported arithmetic theorem, formalize the geometry in Lean, or execute the large-dimensional exhaustive search. The unconditional geometry is proved in the manuscript. The arithmetic implications are relative to family 004, using Poonen's classical effective transfer. No claim of established historical priority, fixed dimension, or undecidability for rational points on the cubic itself is made.
