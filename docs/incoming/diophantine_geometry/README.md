# Diophantine undecidability on smooth, everywhere locally soluble hypersurfaces

Research note, 30 November 2026.

## Contents

- `paper.tex`, `paper.pdf`: 12-page mathematical report, full proofs, scope and bibliography.
- `normal_form.py`: exact symbolic compiler from an integer polynomial to the two normal forms; includes a Gröbner-basis scale search and independent finite tests.
- `examples.json`: exact equations, gate lists, accepted scale, and local modular witnesses for six inputs, plus a negative-control scale test.
- `verification.log`: output of the executed demonstration.
- `sources.md`: upstream source provenance and dependency boundaries.
- `SHA256SUMS`: hashes of the preceding files.

## Reproduction

Requires Python 3.10+ and SymPy (tested on 1.14.0); no network is required once dependencies are installed. From this directory:

```sh
python normal_form.py --demo --output examples.json
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
sha256sum -c SHA256SUMS
```

The hash check verifies the delivered snapshots; rebuilding the PDF may change its metadata or byte encoding. The LaTeX source does not depend on the JSON or other auxiliary research files.

To compile a different polynomial, create `input.json` using an integer monomial representation, for example `x^2-2`:

```json
{"variables":["x"],"terms":[{"coeff":1,"powers":[2]},{"coeff":-2,"powers":[0]}]}
```

Then run `python normal_form.py --input input.json --output my_case.json`. Gröbner basis computation can be expensive; there is no practical complexity guarantee. The compiler is **not** a decision procedure for Diophantine equations. It always terminates mathematically, subject to the available computing resources, because a valid scale exists. The bounded-grid and modular checks do not prove global solvability or unsolvability. The general arguments are in the paper.

## Mathematical status

The degree-eight and degree-five point-preserving transfers are proved directly. The rational undecidability application uses OpenAI family 004 as an arithmetic input, not independently validated here. The single-fold finite-point and cardinality assertions use family 242. The strengthened fixed-dimensional rational theorem uses the separate Bhargava--Burungale November 2026 definability preprint. The fixed-dimensional integral existence theorem needs only classical DPRM. Neither the new transfers nor the upstream arithmetic proofs have been kernel-checked in this work. The exact combination of geometric restrictions is a candidate research contribution; literature priority and degree optimality remain open to verification.
