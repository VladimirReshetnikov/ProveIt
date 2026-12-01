# Supporting code: product-space normalization

This directory implements the new reduction and checks the identities used in its proof. **It does not implement the imported general subpolynomial sampler.** The general algorithm takes that sampler as an explicitly documented callback.

## Files

- `product_annealing.py`: the product-potential oracle, original-query accounting, normalization wrapper, confidence amplification, and the direct Gaussian importance algorithm for the small-curvature regime.
- `run_checks.py`: exact finite-state checks, rational Hessian and query-cost checks, Gaussian moment calculations, and numerical examples.
- `checks.json`: the recorded output of the complete verification run.

## Run

From this directory:

```bash
python3 run_checks.py --output checks.json
```

The exact checks and the core reduction use only Python's standard library. NumPy enables the vectorized Gaussian experiment. SciPy enables the one-dimensional quadrature used for the nonquadratic examples. If those packages are absent, the optional examples are marked as skipped. To run only deterministic checks:

```bash
python3 run_checks.py --skip-demos --output exact_checks.json
```

## Mathematical and numerical contracts

The theoretical oracle returns the exact pair `(V(x), grad V(x))` at any real point. Its potential must satisfy

```text
V(0) = 0,
grad V(0) = 0,
I <= Hess V(x) <= (1 + beta) I,
0 < beta <= 1.
```

The program does not attempt to certify these global promises from finitely many evaluations.

The source sampler callback has the interface

```python
def sampler(*, oracle, dimension, rng):
    # Return one point with `dimension` coordinates.
    ...
```

Its required guarantee is that the **whole returned vector's law** is within total variation `1/10` of the Gibbs law defined by the provided oracle. Separate marginal error guarantees are insufficient. The callback may query the provided product oracle. Every such call is expanded into original-potential queries and counted. The callback must use independent randomness on separate invocations.

The original source theorem works in an exact-real query model with unrestricted measurable computation between queries. This Python code necessarily uses finite numerical representations when producing a log estimate or Gaussian sample. Consequently the numerical examples do not establish a bit-complexity guarantee or validate a finite-precision implementation of the source sampler. The product-oracle algebra is exact when it is exercised on rational points with a rational quadratic oracle, as in the validation suite.

## Product estimator

The main call is

```python
result = estimate_log_normalizer(
    oracle=original_value_gradient_oracle,
    dimension=d,
    epsilon=epsilon,
    sampler=provided_sampler,
    beta=beta,
    schedule="curvature",
    delta=None,
    rng=random.Random(seed),
    sampler_query_cap=None,
)
```

The default curvature schedule uses

```text
m = max(1, ceil(64 beta^2 d / epsilon^2)).
```

For the elementary proof using only the telescoping identity and Jensen's inequality, select `schedule="elementary"`; this uses

```text
m = ceil(32 d / epsilon^2).
```

The sampler is invoked in dimension `D = d*m`, with product potential

```text
W(x_0, ..., x_(m-1)) = sum_i [(1-i/m) |x_i|^2/2 + (i/m) V(x_i)].
```

The Gaussian block `i=0` needs no original query. Thus a run with `q` lifted sampler queries makes exactly

```text
(m-1)*q + m
```

original calls, including evaluation of all final importance factors. The paper's simpler bound `m*(q+1)` follows. `EstimateResult.original_queries` and `EstimateResult.exact_query_accounting` expose these counts. If a sampler cap is provided, the wrapper rejects a call exceeding it before making additional original queries.

The result stores the estimate in logarithmic form. This avoids underflow in products of many small factors. Supplying `delta` causes independent repetition and a median in log space. The success bound in the result is conditional on all mathematical contracts and exact execution; it is not an empirical guarantee about arbitrary callbacks.

The approximate sampler output need not have independent blocks. Independence is used for the exact product comparison law, and total variation transfers the success event. The code and paper do not claim that an approximate-law estimator remains unbiased.

## Direct importance algorithm

When `beta^2*d <= 1`, the supporting implementation can avoid the source sampler entirely:

```python
result = direct_gaussian_importance(
    oracle=original_value_gradient_oracle,
    dimension=d,
    epsilon=epsilon,
    beta=beta,
    delta=None,
    rng=random.Random(seed),
)
```

It draws

```text
R = max(1, ceil(64 beta^2 d / epsilon^2))
```

standard Gaussian vectors and averages their importance weights. The mean is computed using a stable log-sum-exp expression. It makes exactly `R` original queries per run. Under the exact mathematical model, the weight's relative variance is at most `exp(beta^2*d)-1 <= 2*beta^2*d`, which gives failure probability at most `1/32` before confidence amplification.

## What is verified

1. **Finite-state moment identities, exactly.** For 120 rational examples, every joint state of the independent tempered array is enumerated. Its total mass, the estimator's first moment, and its second moment are computed with `fractions.Fraction`. The identity

   ```text
   E[Y^2]/E[Y]^2 = Z_0 Z_(m+1)/(Z_1 Z_m)
   ```

   holds exactly, as do the first-moment telescope and the monotonicity bound. These are finite instances of the paper's general algebraic identity.

2. **Product oracle and curvature.** Rational quadratic instances have base Hessian eigenvalues `5/4` and `7/4`. The lifted blocks have eigenvalues `1+t/4` and `1+3t/4`. Exact values, gradients, and original query counts are checked. Additional deliberately non-sampling callbacks test only accounting; they carry no distributional guarantee.

3. **Gaussian formulas.** Closed-form normalizers give an independent numerical check of the telescoping formula and both variance bounds, including small `beta` and the direct importance regime.

4. **Numerical demonstrations.** Known diagonal Gaussian targets and the separable nonquadratic target

   ```text
   V(x) = sum_j [x_j^2/2 + a log(cosh(x_j))]
   ```

   illustrate the estimator. The latter has the exact Hessian formula `diag(1+a sech(x_j)^2)`. Quadrature provides its normalizer. A specialized rejection sampler illustrates the product estimator, and ordinary Gaussian samples illustrate direct importance. These special-family samplers are not implementations of the general source algorithm.

The numerical means, variances, and failure fractions are diagnostics. The proof establishes the asymptotic theorem; finite checks and simulations do not replace that proof.
