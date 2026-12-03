# The sharp Helly number of Euclidean Ramsey configurations

Research note, December 2, 2026.

The manuscript assumes the OpenAI Math family 172 tensor classification, as requested. Its main results are the sharp universal Helly number `(d+1)^2`, the generic rational one-parameter threshold predicted in Strinz's open frontier F1, dense countable families attaining the threshold at every transcendental parameter, and an explicit finite-jet recognition order for rational-function inputs.

## Contents

- `paper.tex` / `paper.pdf`: full proofs, provenance, comparison with related work, and further research questions.
- `verify.py`: Python standard-library exact modular determinant and rank checker.
- `certificates.json`: explicit rational-affine stereographic trajectories in dimensions 2, 3, 4, 5, 6; every deletion and the full determinant are certified.
- `verification.txt`: actual output of the checker.
- `SOURCES.md`: retrieved source links and scope.
- `Makefile`: build and verify.
- `SHA256SUMS`: integrity hashes of delivered contents.

## Reproduce

```
python3 verify.py
make paper.pdf
sha256sum -c SHA256SUMS  # check delivered files before rebuilding
```

The optional command `python3 verify.py --generate` regenerates the same examples by seeded search. The modular calculations are exact nonvanishing witnesses for rational determinants; they are not merely a probabilistic numerical test. The rational base parameter 0 is *not* non-Ramsey; the proofs transfer nonvanishing to every transcendental value of the parameter. The general results do not depend on the finite computations.

Use Python 3.9+ and a standard TeX Live installation with Latin Modern, amsmath, amssymb, amsthm, mathtools, booktabs, microtype, geometry, xcolor, hyperref. No new Lean proof or expert verification is claimed. Priority remains provisional. No repository was modified.
