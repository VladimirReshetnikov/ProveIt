# Independent adversarial mathematical review

**Reviewed:** 3 December 2026.  
**Artifact:** `paper.tex`, *RangeInverse: Persistent Linear Algebra with Rectangle Updates and Block Responses*.  
**Source snapshot at completion of the main review:** SHA-256 `d157f94f79d3dadb3005bc71c6653172902676139f837bce75cc53a1a84cc37c`. Later editorial changes may change this hash.  
**Reviewer:** a separate research agent from the paper's primary author.

## Verdict and scope

No fatal mathematical error was found in the point–range reduction, the atomic nonsingularity compiler, the persistence accounting, or the stated applications and generalizations. The main numerical complexity theorem follows from the imported BranchWood theorem under the multiplication premise as explicitly stated in the paper. The reduction itself does not require the new matrix-multiplication exponent.

This is a mathematical and source-attribution review, not a machine-checked proof. In accordance with the research task, claims imported from the supplied ProveIt collection were treated as premises. The review checked what those sources claim, the applicability of their interfaces, and the new reduction's use of them; it did not independently reconstruct their matrix-multiplication algorithms or certify worldwide novelty. Executable verification is documented separately.

## Mathematical obligations checked

### 1. Transform orientation and exact API

The anchored lower-triangular difference matrix satisfies `D 1_[a,b] = e_a - e_(b+1)`, with the omitted endpoint interpreted as zero. Thus `B = D A D^T` has the same dimension and determinant as `A`, and a public rectangle addition becomes an outer product of two vectors of support at most two.

The inverse identity is `A^(-1) = D^T B^(-1) D`. Multiplying on both sides by interval indicators gives the paper's four-entry signed response. This computes a scalar **sum** over an inverse block, not the individual entries of a whole block; the API and output-size limitations are stated accordingly. Singleton selectors yield single inverse entries with the same constant overhead.

The general nonsymmetric transport has the correct crossed orientation: for `B = P A Q^T`, an inverse response is `(Qx)^T B^(-1) (Py)`, whereas the update uses `Pu` and `Qv`. The paper explicitly charges generation of these sparse profiles and preprocessing of the transform, rather than assuming a general dense transform is free.

### 2. The intermediate-singularity obstruction is real

For the paper's example, `B = I_2` and the transformed patch is

```
[-1  1]
[ 1 -1]
```

The endpoint is the invertible coordinate-swap matrix. Its first row-major point addition makes the matrix singular. This demonstrates why public endpoint nonsingularity alone does not justify sequential corner updates. The paper addresses this obstruction rather than assuming it away.

### 3. One original inverse panel suffices for every route test

If `Delta = E_R F E_C^T`, the original inverse panel is `G = E_C^T B^(-1) E_R`. The row and column index sets are reversed, as required. Sylvester's determinant identity gives

```
det(B + E_R Z E_C^T) / det(B)
  = det(I_c + G Z)
  = det(I_r + Z G).
```

This identity is valid without assuming either small matrix is invertible. Pivoted exact elimination therefore permits endpoint and route tests even for singular candidates. The proof's use of the smaller determinant order justifies the polynomial degree bound `min(r,c)`.

### 4. The two-stage route and its constants are valid

For a patch containing `k` nonzero entries and `d = min(r,c)`, the two families of states are

```
B + t Delta_h,
B + Delta_h + t(Delta - Delta_h),       1 <= h <= k.
```

Each determinant ratio is a univariate polynomial of degree at most `d`. First-stage polynomials are nonzero at `t = 0`; second-stage polynomials are nonzero at `t = 1` because the final endpoint was preflighted. Consequently none is identically zero. There are at most `2k` such polynomials and at most `2kd` bad scalar values in total. A list of `2kd + 1` distinct candidates therefore contains a legal route parameter.

The first stage adds `t` times each patch entry. The second adds `(1-t)` times each entry, in the same order. Thus the route consists of at most `2k` legal point additions and has exactly the desired endpoint. Skipping zero increments is harmless. No speculative backend updates are needed during parameter selection.

For rectangles, `r,c <= 2`, `k <= 4`, and `d <= 2`; seventeen candidates, four inverse reads, and eight point additions are sufficient. The update bound is **`8 U + 4 Q + O(1)`**, not an unconditional preservation of `U` when the backend has a much larger query time. The paper makes this qualification explicitly.

For variable `k`, the conservative `O(k^6)` local arithmetic estimate is valid: `O(k^2)` candidates, `O(k)` route states per candidate, and `O(k^3)` arithmetic per small determinant. Candidate states can be processed one at a time in `O(k^2)` scratch space. This is a deliberately loose general bound, not an optimized parameterized algorithm.

### 5. Small fields and extension-field scope

The route guarantee requires distinct field elements, not distinct integer literals. The warning about small characteristic in an infinite field is correct.

For a finite field with fewer than seventeen elements, an extension of degree at most five has at least seventeen elements. Instantiating the backend over this fixed extension changes arithmetic and storage by constants. Public matrix entries remain in the original subfield; their unique inverses and determinants remain there as well, even though private intermediate route states can leave it.

Crucially, the backend must actually run over that extension, and its numerical multiplication premise must apply to the working field. The paper states this. One cannot infer an extension-field backend merely from an implementation that accepts only the original field.

### 6. Arbitrary branching and storage accounting

Each accepted public edit expands to at most eight legal backend edges. Multiple edits from the same historical public parent become different paths attached to the same retained backend root. All internal route roots remain part of the backend history for accounting. This gives a valid arbitrary online version tree containing at most `8T` edges after `T` accepted public changes.

That argument is sufficient to apply an imported amortized bound over arbitrary branching histories; it does not recycle credits from a linear history. Candidate tests and rejected endpoints create no backend versions. Public metadata adds only `O(T)` words. Thus `S(n,8T) + O(T)` gives the claimed retained and peak space when the backend provides the corresponding bound.

### 7. Numerical substitution and comparison

The imported query exponent `12991/9920` is strictly below `131/100`. Hence preflight reads are absorbed in the claimed amortized update bound. Substitution into the source's space theorem gives `O(n^2 + T n^(37/31))`. The initial transform costs only `O(n^2)` and is dominated by the backend's imported `O(n^(9/4+epsilon))` initialization.

The decimal exponents used in the comparison table are rounded upward. The paper correctly distinguishes amortized updates from worst-case queries and explicitly retains the `epsilon` slack where the source has it.

The dense comparison is valid for the specified explicit representation. A dense inverse and its two-dimensional prefix array can be updated in `O(n^2)` work and can answer scalar block sums in `O(1)`. Retaining those dense snapshots costs `O(n^2 + T n^2)` space. The example `A^(-1) = I + 11^T` over the rationals makes every inverse entry change after a suitable nonzero legal change to `A_11`, so quadratic materialization really can occur. This is **not** a lower bound for implicit representations, and the paper appropriately says so. RangeInverse improves update/storage exponents in this comparison while giving up constant-time block queries; it does not claim to dominate all operations or all possible data structures.

### 8. Simultaneous read-only scenarios

The Woodbury setup has the correct orientation and coefficients: `U_h = delta_h 1_(I_h)`, `V_h = 1_(J_h)`, and `H = I + V^T A^(-1) U`. The determinant ratio is `det(H)`, so the endpoint is singular exactly when `H` is singular.

For one requested block response, the `s^2` entries of `H-I`, the `s` entries of each of the two response vectors, and the original response comprise exactly `(s+1)^2` interval-response scalars. Each uses at most four backend inverse reads, giving the advertised count. The response is `c - a H^(-1) b`. All work is read-only and no prefix of the hypothetical update list needs to be nonsingular.

Fast determinant/linear-system computation supplies the usual `O(s^(omega+epsilon))` small-matrix arithmetic bound; ordinary elimination gives the stated unconditional cubic alternative. The paper does not misstate this as the cost of committing an arbitrary growing batch.

### 9. Extensions and applications

* **Grids:** tensorized differences send a fixed-dimensional box indicator to at most `2^d` corners, so the stated `4^d` update/query primitive counts follow. Initialization `O(d N^2)` is valid. The constants depend exponentially on dimension, which the paper discloses.
* **Trees:** anchored parent differences send a subtree indicator to its root coordinate. A singleton maps to itself and its children, giving exactly the stated degree-dependent inverse-entry overhead. DFS ordering plus path differences is a valid constant-overhead alternative for subtrees and points.
* **Polynomial profiles:** the `r`-th difference annihilates index polynomials of degree less than `r` away from interval endpoints over every field. Only the `r`-wide endpoint stencils remain; each piece contributes at most `2r` support positions. This uses no division by factorials and remains valid in small characteristic. Fixed degree and fixed piece count are necessary for constant overhead and are expressly assumed.
* **Gaussian precision matrices:** a nonnegative precision increment `lambda 1_I 1_I^T` preserves positive definiteness; the covariance of group sums is the advertised inverse response. Removing observations requires a separate positivity guarantee; nonsingularity alone does not establish it. The paper states this distinction. Private route matrices need not be symmetric or positive definite because they are not public probabilistic models.
* **Linear systems:** the response is the sum over a region of the solution to an indicator load. The paper does not claim to output a dense solution vector for the cost of one scalar response.
* **DAGs:** in a fixed topological order, `W^n = 0` and `(I-W)^(-1)` is the finite path-weight series. Ordered forward group edits preserve acyclicity. The interpretation is a field-valued weighted path sum, including length-zero paths; it is not a shortest-path or unrestricted cyclic-path result.

## Attribution and source checks

The repository is pinned to commit `e460e19d2be0231a22b9fac89f8d35ca258bc412`. The following source claims were checked against retrieved or locally archived primary content:

| Source | Checked claim | Assessment |
|---|---|---|
| BranchWood, Theorem 1.1 | Amortized `n^(1.31+epsilon)` updates; worst-case `n^(12991/9920)` inverse-entry queries; `n^2 + m n^(37/31)` retained **and peak** space; arbitrary online branching; constant-time determinants | Matches the imported statement and its use |
| BranchInverse | Worst-case alternative exponent `(1+sqrt(3))/2`; existing bounded-support rank-one extension in its spanning-tree application | Correctly credited; the paper does not claim to invent native support-two rank-one updates |
| Midpoint inverse forests | Square-only balanced exponent `(3+w)/(6-w)` | Matches the stated fallback; Strassen's exponent gives a value below 1.82 |
| ProveIt OpenAI family 379, Lean-scope catalog | Full rectangular formula and all-field formal scope | Explicitly treated as an imported premise rather than an independently rebuilt formalization |
| Uznański, *Rectangular matrix multiplication from polynomial products* | Corresponding rectangular upper formula in characteristic zero | The paper correctly distinguishes this primary manuscript's field scope from the repository's all-field premise |
| ProveIt displacement-rank theorem | Stein displacement of residuals of implicit matrix products | Correctly distinguished from the fixed invertible difference congruence in RangeInverse |
| Sankowski; van den Brand–Nanongkai–Saranurak | Established dynamic inverse algorithms | Appropriately treated as prior foundations |
| van den Brand, *Unifying Matrix Data Structures* | Established reduction of rational matrix expressions to inverse maintenance | Appropriately credited; RangeInverse is not presented as inventing a general algebraic-expression compiler |
| Anand–van den Brand–Ghadiri–Zhang | Bit complexity and determinants of dynamic algebraic formulas | Accurately cited as separate work; no bit-complexity result is claimed here |

Primary links checked during the review:

* <https://arxiv.org/html/2610.10494v2>
* <https://arxiv.org/abs/1905.05067>
* <https://epubs.siam.org/doi/10.1137/1.9781611976496.1>
* <https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2024.10>
* <https://doi.org/10.1214/aoms/1177729893>

The literature search supports a scoped claim that this exact persistent rectangle-add/inverse-block-sum interface and explicit operation-count equivalence were not identified in the reviewed sources. It does not prove worldwide priority. The paper's novelty language respects that boundary.

## Corrections and minor clarifications

Two bibliographic errors were reported and are already corrected in the reviewed snapshot:

1. *Unifying Matrix Data Structures*, SOSA 2021, occupies pages **1–13**, not 1–11, according to the publisher's record.
2. *The Bit Complexity of Dynamic Algebraic Formulas and Their Determinants*, ICALP 2024, is article **10:1–10:20**, not 10:1–10:19, according to the official Dagstuhl record.

Two small clarifications were sent to the author. Neither changes the main theorem:

1. The subtree paragraph counts one backend point addition. If the public operation must reject singular endpoints while the backend only accepts already-certified updates, there is also at most one inverse-entry preflight read. No two-stage detour is needed for this one-entry patch. State the preflight explicitly to avoid interpreting the paragraph as a total primitive count.
2. The Woodbury bibliography says the relevant identities are “proved directly” in the paper, while the scenario proof currently invokes Woodbury. Either remove that attribution phrase or add the direct verification: multiplying `A^(-1) - A^(-1) U H^(-1) V^T A^(-1)` by `A + U V^T` gives the identity because `H = I + V^T A^(-1) U`.

No additional blocking issue was found. The main risks to interpretation are already made explicit in the manuscript: inherited numerical premises, arithmetic rather than bit complexity, no floating-point stability guarantee, no all-operations dominance, and no claim of a fast-kernel implementation in the executable reference.

## Author resolution after the review

Both requested clarifications were incorporated in the delivered manuscript.
Section 7.2 explicitly includes the possible one-entry preflight read for a
subtree update. The proof of Theorem 6.1 now verifies the Woodbury inverse
identity by multiplication. The snapshot hash above identifies the reviewed
draft; `SHA256SUMS` identifies the final delivered files.
