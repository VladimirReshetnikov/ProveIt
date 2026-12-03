# Multiparameter Euclidean Ramsey phase diagram

Research note, 2026-12-02. The proof assumes OpenAI family 172 and uses Jones's six-concyclic consequence for the saturated planar case, as permitted in the request. The finite-dimensional portion is computer-assisted, with exact modular rank witnesses; the all-dimensional corank-one argument is analytic.

## Contents

- `paper.tex`, `paper.pdf`: full mathematical statements, proofs, scope, and references.
- `certificates.json`: 110 explicit integer coefficient tuples; each entry identifies dimension `d`, parameter count `m`, number of vertices `n`, passing/failing boundary `kind`, the coefficients `[a, [b_1,...,b_m]]` for each chart, and `[rank(L), rows(L), columns(L)]`.
- `verify.py`: deterministic exact modular verifier. The negative cases also verify that adjoining the energy target raises rank by one.
- `verification.txt`: output of an actual replay of all 110 certificates.
- `thresholds.csv`: exact threshold table for 2 <= d <= 6, including a saturated parameter range.
- `requirements.txt`: Python dependency.

## Reproduce

With Python 3.8+ and NumPy installed:

```sh
python verify.py
```

The checker validates coverage, primality, chart denominators, base distinctness, affine rank, quadratic rank, and the required reduced coefficient ranks. A modular nonzero determinant is a certificate of rational nonvanishing; the proof in the paper turns that nonvanishing into a nonempty Zariski-open condition valid at every algebraically independent parameter tuple. Random search was used only to find integer witnesses; the stored certificates are verified deterministically. The optional `--generate --maxd 6` reruns the seeded search and replaces the witness file; it is not required for verification.

To rebuild the paper, run `pdflatex paper.tex` twice with a standard TeX Live installation.

## Example: two independent parameters on a circle

For algebraically independent real `u,v`, let `sigma(a)=(2a/(1+a^2),(a^2-1)/(1+a^2))`. The following seven stereographic values give a Ramsey set:

```
20+5u+5v, 6-16u+5v, 2+u+19v, 15+7u-6v,
8-20u-10v, -18+u-14v, -8-9u+19v
```

The following eight give a non-Ramsey set (not asserted to be minimal for this particular stored witness):

```
6+15u-19v, -14+15u+13v, -10+8u+5v, -7-u-4v,
-15-15u+19v, -17-8u+18v, -13+u+10v, 1+13u-13v
```

The reduced degree-two matrix ranks are respectively 6/6 and 6/9, with augmented rank 7 in the second example. The paper separately proves generic minimality at the first failing size by imposing the passing conditions on every deletion.

## Scope and provenance

The source corpus was inspected through GitHub, including the ProveIt theorem catalog's `web` subdirectory and the exact OpenAI family 172 statements. The already-present one-parameter Helly theorem is not claimed as new. The result establishes the threshold for generic rational-affine and degree-bounded polynomial chart families in dimensions two through six, and the high-parameter threshold for all dimensions at least three. The formula for intermediate parameter counts in dimensions seven and above is not proved. There is no new Lean formalization or independent rebuild of the imported theorems; historical priority remains provisional. No repository changes were made.
