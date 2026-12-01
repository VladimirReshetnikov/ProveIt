# Common fundamental discriminants from three independent elliptic points and nonabelian unramified towers

Research note, 1 December 2026.

## Contents

- `common_discriminant.pdf`: compiled mathematical manuscript.
- `common_discriminant.tex`: complete self-contained LaTeX source, including references and proofs.
- `verify.py`: exact-arithmetic checks of the finite identities and certificates, with optional illustrative finite Euler product.
- `verification_output.txt`: captured output of the verification run (finite Euler product through 1000).

## Reproduce

Run `pdflatex common_discriminant.tex` twice (a standard TeX Live installation with AMS packages, Latin Modern, microtype, booktabs, enumitem and hyperref suffices).
Run `python3 verify.py` to check the finite certificates. See `python3 verify.py --help` for options.

## Mathematical status

The analytic premise is the squarefree-value theorem for separable products with irreducible factor degrees at most four, including its simultaneous version, from OpenAI/math family 020 (precise citation in the manuscript). It is assumed true as requested, not independently established here. The new construction and transfer proofs are human-readable; the accompanying checks verify finite arithmetic only, not the complete theorem in Lean or any other proof assistant. No claim of publication priority or optimality is made. The named repository catalogues were consulted, but the binary archives in ProveIt/docs/incoming were not exhaustively inspected.
