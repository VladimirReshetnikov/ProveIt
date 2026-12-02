# Spectral transitions and hypergraph tensor capacity

Prepared for Vladimir Reshetnikov with AI assistance, December 1, 2026.

This archive contains two research papers with complete proofs, editable LaTeX
sources, reproducible calculations, and a source/novelty audit. They develop
different ideas in the supplied ProveIt collection at the immutable revision
`f97b6ebdf6dc82fee04aee619f87c4768b6f09e0`.

## Start here

| Paper | PDF | Editable source | Principal result |
| --- | --- | --- | --- |
| The minimum spectral prices of hypergraph shares | [PDF](hypergraph_tensors/paper.pdf) | [LaTeX](hypergraph_tensors/paper.tex) | Exact asymptotic extraction and minimal spectral prices for arbitrary tagged hypergraph networks over every field; exact catalytic ceilings for complete uniform hypergraphs. |
| Logarithmic displacement of a spectral quantile transition | [PDF](spectral_quantiles/paper.pdf) | [LaTeX](spectral_quantiles/paper.tex) | An explicit shift of the critical cutoff, sharp conditional laws in total variation, and different boundary laws for spectra with the same regular-variation index. |

The papers state their assumptions and distinguish classical inputs, new
deductions, and nearby results. The novelty audit is bounded: neither this
archive nor its AI-assisted review certifies historical priority or replaces
external mathematical review. No Lean or other proof-assistant verification
is claimed. The code provides exact certificates and finite/numerical checks
of specified parts; it is not a formal proof of the papers.

## 1. Hypergraph tensors: exact rates and a strict catalytic boundary

There are `k` parties. A share `W_e(d)` is a diagonal/GHZ tensor of dimension
`d` on the parties in hyperedge `e`, with a scalar factor at each other party.
A network is a tensor product of such shares. The source is a **fully tagged
direct sum** of networks, with the mode label available at every party:

    X = direct_sum_j a_j * tensor_product_e W_e(d_je).

Let `Q(T)` be the largest all-party diagonal obtainable from `T` by local
linear maps and let `Qtilde(T) = lim_n Q(T^n)^(1/n)`. For each nontrivial party
cut `C`, the vector `delta_C` records which hyperedges cross it. Write
`K_E = conv{delta_C}` and `P_E = K_E + R_+^E`.

The first main theorem proves the exact formula, over every field:

    log Qtilde(X)
      = max_p [H(p) + sum_j p_j log a_j
                  + min_C sum_je p_j log(d_je) delta_C(e)]
      = min_(alpha in K_E) log(sum_j a_j product_e d_je^alpha_e).

The target is shared by every party. All nontrivial cuts are included; using
only single-party flattenings would give a different formula in general.
The source is a pure tagged tensor, not an untagged sum or a probabilistic
mixture of states.

Further theorems give:

- **The complete minimal spectral-price boundary.** The coordinatewise
  minimal possible simultaneous values `log_2 F(W_e(2))`, as `F` ranges over
  global additive, multiplicative, restriction-monotone normalized tensor
  spectral points, are exactly `Min(P_E)`. Each minimal vector is realized by
  one global spectral point, not merely by a convex combination of values.
- **A certified cut-oracle algorithm.** Conditional-gradient optimization
  needs one nonnegative global hypergraph minimum cut per iteration. With
  `L = max_j sum_e log d_je`, the objective error is at most `2 L^2/(t+2)`;
  each iteration also provides a computable primal/dual gap. Controlled
  finite precision yields polynomial bit complexity in the succinct input
  length and inverse additive accuracy.
- **Exact first activation.** For `X_H,q = direct_sum_(e in H) W_e(q)`, let
  `m` be the number of edges, `tau` the smallest size of a connected spanning
  edge set, and `N_tau` the number of such sets of size `tau`. Then
  `Q(X_H,q^n)=m^n` for `n<tau`, and
  `Q(X_H,q^tau)=m^tau + tau! N_tau (q-1)`.
- **A strict catalytic endpoint.** When two different cuts compete at the
  optimum in the stated sense, every integer below the asymptotic rate is
  attainable with a suitable finite exactly returned catalyst, but the
  endpoint itself is not. For the library of all `r`-subsets of `k` parties,
  `2 <= r < k`, this gives

      Qtilde(X_k,r,q) = binom(k,r) q^(r/k),
      Q_cat(X_k,r,q^s) = ceil((binom(k,r) q^(r/k))^s) - 1.

### A concrete consequence

For four parties, take the tagged direct sum of the six pairwise four-level
shares. The theorems give

    Q(X) = 6,
    Q(X^2) = 36,
    Q(X^3) = 504,
    Qtilde(X) = 12,
    Q_cat(X) = 11.

Thus the asymptotic rate is exactly twelve, while no finite catalyst returned
exactly can extract twelve common labels from one copy. Eleven is attainable
with some finite catalyst. The existence proof does not claim an efficient
catalyst size or a success-probability lower bound in the complex quantum
interpretation.

### Proof dependencies and relation to prior work

The proof uses the integer orthogonal representation underlying
Vrana--Christandl's hypergraph extraction theorem, diagonal partition rank,
and Strassen duality. A formal polynomial coefficient-extraction argument
extends the asymptotic extraction step to every field, without requiring
many evaluation points in the base field. Type expansion, partition rank,
and a fixed rational type then prove the exact source-library formula. A
strictly convex exposing construction proves global spectral realization.

The ProveIt common-tree theorem and its symmetric-tree catalytic endpoint
are credited as prior work. The two-terminal graph extraction packages are
also distinguished explicitly. Recent complex noncrossing spectral
functionals of Vrana--Zuiddam, combined with laminar uncrossing, provide an
alternative route to complex price realization; the manuscript explains the
hyperedge extension as an inference from their irreducibility criterion.
It does not claim priority for that complex-field consequence. The proofs
here establish the combined statements over arbitrary fields independently
of that recent theorem.

## 2. Spectral quantiles: the limiting cutoff misses the critical window

Let `G_j` be independent Gamma(shape `theta`, rate 1) variables and let

    X = sum_j G_j / gamma_j^p,
    N(T) = #{j : gamma_j <= T}.

Assume `N` is regularly varying with index `alpha`, with `0 < alpha < p`.
Define `K(t) = theta sum_j log(1+t/gamma_j^p)`, choose the exact saddle by
`K'(t)=x`, and put `u=t^(1/p)`. The event of interest is that `X <= x` while
the spectral `tau`-quantile exceeds `c u`.

The general theorem uses exact two-band tilted means. If `S=tX`, `M=tx`,
`D=tau S-S_1`, and the exact multipliers/variance define
`beta_u=lambda sqrt(v) -> beta`, the conditional law converges **in total
variation**:

    ((M-S)/sqrt(v), Delta D)  ->  H_beta x Exp(1),

where `H_beta` has density `phi(y+beta)/Phi(-beta)` on `y>=0`. The paper also
proves the relative probability asymptotic with its prefactor. A separate
theorem covers `lambda>0`, `lambda sqrt(v)->infinity`, including the case
`lambda->0`; then the correctly scaled total slack is exponential.

For the count law

    N(T) = C T (log(Q T)-1) + O(log(T+2)),

take `p=2`, `tau=1/2`, and `ell=log(Q u)`. Let `w` be the unique root of
`atan(1/w)=atanh(w)` in `(0,1)`. The leading cutoff already present in the
source is

    c_* = 4 atanh(w)/(pi w) = 1.6261212648971063156...

The new calculation gives the finite critical center

    c_ell = c_* + 1.0788352176615289633.../ell + O(ell^(-2)).

The actual center is specified by exact implicit integral equations, rather
than by truncating this expansion. Its displacement has order `1/ell`, while
the critical width has order `(u ell)^(-1/2)`. The displacement therefore
dominates the width. A finite-order logarithmic error bound alone is not
sufficient to locate this very narrow window.

At the literal cutoff `c_* u`, the paper proves

    ((1.9808625790274840474.../ell) * u^2 * (x-X))
      | {X<=x, H_(1/2)>c_*u}  ->  Exp(1)

in total variation, jointly with an independent exponential quantile slack.
At the corrected center, the total slack instead has a half-normal limit on
its square-root scale. Moving through the narrow corrected window produces
the complete family `H_beta`.

A regularly spaced spectrum has the same regular-variation index and
limiting critical cutoff, but a half-normal law already at the fixed cutoff
`c_*u`. At the earlier nominal quantile cutoff, the logarithmic spectrum has
limiting probability one; the grid has limiting probability one-half.
These comparisons show why the leading count exponent alone does not
determine the boundary law.

These are unconditional probability theorems under the stated counting
hypotheses. Interpreting a gamma-product Laplace transform as a reciprocal
completed L-function additionally requires the appropriate zero
factorization. The papers do not claim a new proof of RH or GRH.

## Verification and review

- `hypergraph_tensors/code/verify.py` uses the Python standard
  library. Its 341 checks cover eleven activation families, 27 symmetric
  capacity cases, 24 nonsymmetric convex-optimization trials, exact exposing
  examples, and twenty sparse coefficient-extraction identities in
  characteristics 2, 3, 5, and 7. Floating-point optimizer comparisons are
  diagnostics, not rigorous interval certificates.
- `spectral_quantiles/code/certify_constants.py` uses only integer and
  rational outward-rounded arithmetic. It certifies the constants, including
  the decisive positive sign of the displacement, without floating-point
  operations. The output records interval endpoints and series remainder
  controls.
- `spectral_quantiles/code/numerical_checks.py` evaluates an exact finite
  two-gamma-band density by numerical quadrature, solves the implicit center,
  and generates the figures. These are diagnostics, not proofs and not
  simulations of zeta zeros. The quadrature TV errors decrease for every
  tested crossover parameter as the band shape grows.
- `notes/independent_review.md` records the separate AI-assisted proof
  review, including the finite-field passage, density Jacobian, prefactors,
  domination needed for negative crossover parameters, and finite centering.
- Each PDF was compiled with resolved references and inspected page by page.
  Build metadata is recorded with the corresponding paper.

## Reproduce

For the exact constant certificate and tensor checks, Python 3 is sufficient:

```sh
python3 build.py checks
```

To reproduce the numerical diagnostics and figures, install the packages
listed in `requirements.txt`, then run:

```sh
python3 build.py figures
```

A standard TeX Live installation with pdfLaTeX and the packages requested by
the two sources rebuilds the PDFs. Bibliographies are included in the sources;
no separate BibTeX database or network request is needed.

```sh
python3 build.py pdf
```

Run `python3 build.py all` for the complete sequence. Compiling uses three
passes for contents and cross-references and writes auxiliary build files
inside each paper's directory. Environment-specific versions used for this
delivery are in `notes/environment.json`; the source proofs are not tied to
those versions. Figure rendering may vary slightly across font/runtime
versions. Rebuilding changes file hashes and PDF metadata.

`MANIFEST.sha256` covers the delivered files other than itself. Verify it
before rebuilding, for example with `sha256sum -c MANIFEST.sha256` from this
directory. Pinned source paths, hashes, dependencies, and the bounded
literature audit are in `notes/source_provenance.json` and
`notes/source_and_novelty_audit.md`.
