# Exact certificate demonstrations

These scripts use only Python 3's standard library. They verify the finite rank
and equilibrium certificates used in the accompanying mathematical proof.

They **do not implement the asymptotic hardness-based PIT algorithm**. The
generator uses fixed explicit integer positions and exact nullspace elimination;
its optional stress search is a finite deterministic demonstration, with no
probabilistic claim.

## Regenerate and check everything

```bash
python3 code/generate_examples.py
```

This writes the eight example JSON files and `verification_results.json`, checks
four positive certificates, checks the rejection of four negative candidates,
rejects eight deliberately malformed candidates, and checks exact rational
coordinate support. The negative examples' structural mathematical arguments
are recorded in their metadata; a failed candidate certificate by itself is not
a proof of failure of generic global rigidity.

## Verify one certificate

```bash
python3 code/verify_certificate.py examples/wheel_w5_d2.json
python3 code/verify_certificate.py examples/cone_wheel_w5_d3.json --output check.json
```

The process exits with code 0 on acceptance, 1 on rejection, or 2 on a file or
JSON parse error. Input numbers must be integers or exact rational strings such
as `"3/7"`; floating-point input is rejected.

The graph is simple, vertices are numbered from 0, each edge is recorded with
its smaller endpoint first, and stress entries follow the supplied edge order.
The stress convention is

```text
Omega[i,j] = -stress[i,j]  for an edge i != j
Omega[i,i] = sum of the incident stress weights.
```

## Meaning of acceptance

For `n >= dimension + 2`, acceptance checks all of:

1. The displayed points affinely span the stated dimension.
2. The rigidity matrix has rank `dimension*n - dimension*(dimension+1)/2`.
3. The stress satisfies the exact equilibrium equations.
4. Its stress matrix has rank `n - dimension - 1`.

Together these conditions certify that the **graph is generically globally
rigid**. They do not assert global rigidity of the particular displayed integer
or rational framework. The transfer to generic placements uses the maximal-rank
kernel chart described in the paper, and the Gortler–Healy–Thurston stress
characterization. Small complete-graph cases outside the range of this
certificate format are handled directly in the theoretical algorithm.

## Examples

| File | n | d | Role |
| --- | ---: | ---: | --- |
| `k4_d2.json` | 4 | 2 | Positive complete-graph certificate |
| `k5_d3.json` | 5 | 3 | Positive complete-graph certificate |
| `wheel_w5_d2.json` | 5 | 2 | Positive noncomplete certificate |
| `cone_wheel_w5_d3.json` | 6 | 3 | Positive noncomplete three-dimensional certificate |
| `k4_minus_edge_d2.json` | 4 | 2 | Locally rigid, zero stress space |
| `triangular_bipyramid_d3.json` | 5 | 3 | Locally rigid, zero stress space |
| `k5_5_d3.json` | 10 | 3 | Locally rigid, insufficient stress rank |
| `double_banana_d3.json` | 8 | 3 | Hinge flex; insufficient rigidity rank |

The implementation is intentionally small and uses straightforward rational
Gaussian elimination, so its running time should not be confused with the
asymptotic complexity theorem.
