# Universality of Euclidean Ramsey metric cones

Research note, 2 December 2026.

The main theorem realizes every nonzero pointed rational polyhedral cone as the closure of the positive-definite Ramsey metrics of a finite spherical configuration. The correspondence is a linear isomorphism, not a projection. The open positive-definite part corresponds to relative interior. The construction also gives a polynomial-size encoding of integer homogeneous systems with a strictly positive solution, and examples with arbitrarily large differences between the dimensions of the ordinary spherical and Ramsey metric cones.

## Contents

- `paper.tex` and `paper.pdf`: nine-page mathematical manuscript, with full proofs and source links.
- `verify.py` and `verification.json`: exact symbolic rotation and rational averaging checks, 144 anchored-row checks, exact rank comparisons for five linear-system presentations, square-cone and rigidity checks. These checks supplement rather than replace the general proofs.
- `realize.py`: command-line compiler from an integer matrix to binary seed rows, the linear weight embedding and a compact exact specification of the retained points.
- `examples.json`: two small binary-row examples and one integer-system input.
- `SOURCES.md`: source snapshot information and scope of related-work search.
- `Makefile`, `requirements.txt`, `SHA256SUMS`: reproduction and integrity.

## Reproduce

Use Python 3.10+ with SymPy (tested with 1.14.0) and a standard TeX Live installation with Latin Modern, amsmath, amssymb, amsthm, mathtools, booktabs, microtype, geometry, xcolor, hyperref and fancyhdr.

```sh
sha256sum -c SHA256SUMS
python3 -m pip install -r requirements.txt
make verify
make paper.pdf
python3 realize.py examples.json --key compiler_input
```

The generated specification gives exact points using the two rational vector functions in the paper, the signed permutation matrices, and the retained group elements. Use `--expand` to list all indexed group elements of the sparse construction (duplicates are harmless). The compiler does not test whether a strictly positive solution exists; that is a hypothesis of the realization theorem, and can be checked by linear programming. Rational specializations of the parameter used for finite checks are not non-Ramsey witnesses: the geometric theorem requires a transcendental parameter.

## Status

The only nonclassical imported theorem is OpenAI Math family 172's tensor-field classification, assumed correct as requested. The affine-metric theorem and universality construction have written mathematical proofs. They have not been newly Lean-checked or independently peer-reviewed, and the literature search does not certify priority. No claim is made that every spectrahedral cone is realizable. The closure includes singular metrics as boundary points; it does not assert Ramsey-ness of the lower-dimensional image at such points. No repository files were modified.
