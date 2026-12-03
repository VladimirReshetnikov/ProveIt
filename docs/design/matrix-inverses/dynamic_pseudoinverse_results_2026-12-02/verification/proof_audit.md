# Proof audit and verification boundary

Date: December 2, 2026.

The manuscript was independently checked in three parts: the PSD algebra and
rank changes; the dynamic-inverse query interface and exponent optimization;
and the graph specialization and prior-art boundary. This is an internal
mathematical review, not external peer review or formal proof certification.

## Checked proof obligations

| Obligation | Resolution |
|---|---|
| A rank drop must not make the backend singular | Add the new anchor before the downdate. |
| A removed anchor may lie outside the update support | Query the entire anchor strip and select a nonzero coordinate. |
| Symmetric positive definite endpoints do not guarantee safe scalar entry order | A temporary diagonal buffer makes every intermediate symmetric part positive definite. |
| Replicating a change into three blocks is not simultaneous | Block triangularity preserves invertibility while the three nonsingular diagonal blocks temporarily differ. |
| The anchor set is temporarily redundant | Its inverse-moment Gram matrix remains positive definite because the endpoint inverse is symmetric and nonsingular. |
| Moment caches must not rely on nonsymmetric buffer states | Query before, then update caches once per complete symmetric transition. |
| Splitting a rank-two correction into unsafe rank-one corrections | Use one rank-two Woodbury step; the 2-by-2 correction is nonsingular by the determinant lemma. |
| Obtaining inverse strips might hide full-row costs | Use compressed BNS transformation rows; explicitly account for the n^b by n^h factor at cost n^(b+h). |
| Query index sets change with the anchors | BNS transformation queries allow arbitrary sets, and the staggered-reset scheme retains an active representation. |
| Local dense cache arithmetic might dominate | Include the 2h term and optimize it explicitly. |
| Initial anchors might require cubic elimination | Balanced PSD Schur-complement rank recursion costs n^(9/4+epsilon). |
| Many disconnected components might force many root changes | Retain old roots and change at most one per support update. |
| Connectivity might introduce amortized costs | A fixed bucket tree of spanning forests gives elementary O(n log n) worst-case updates and O(n^2) startup. |
| The graph trace correction might need all component terms refreshed | Only one or two component blocks change; refresh exactly those terms. |
| Resistance of a disconnected pair | Return infinity after the component test; do not use the finite pseudoinverse quadratic form. |
| Pseudodeterminant when the matrix is zero | Use the empty product convention, equal to one. |

## Exact computational checks

The JSON reports were produced by executable standard-library Python scripts.
The PSD and graph references use exact rational arithmetic; they do not use a
floating-point tolerance to decide ranks or compare identities.

- `psd_checks.json`: 84 verified PSD states, 77 logical updates, 140 rank-two
  Woodbury updates, 32 anchor borderings and 32 deletions, 288 cache audits,
  560 ordinary-entry updates, and 1,680 replicated block updates.
- `graph_checks.json`: 850 verified graph states, 13,738 pseudoinverse entry
  comparisons, 850 independent pseudodeterminant checks, 3,336 scalar-state
  checks, and 10,008 replicated block updates. Includes 102 component merges
  and 102 splits.
- `exponent_certificate.json`: exact polynomial elimination, Sturm isolation,
  parameter inequalities, the rational certificate a=h=0.503236,
  b=0.806678, and the piecewise curve's algebraic endpoint.

The PSD reference uses positive identity superdiagonal blocks and checks
G, -G^2, G^3. The manuscript uses negative identity blocks and obtains
G, G^2, G^3. The signs are equivalent and explicitly accounted for.

## Source and novelty boundary

The accepted ProveIt matrix-multiplication upper bound is an assumption of the
task. The imported full Lean development was not rebuilt. The new proofs have
not been formalized in Lean.

The numerical dynamic-inverse exponent near 1.30992, fixed inverse-submatrix
caching, ordinary low-rank inverse identities, pseudoinverse rank augmentation,
generic rational-formula block inversion, and Laplacian join/split formulas
have prior sources. The paper credits those sources. Its proposed contribution
is the precise rank-changing PSD transfer with adaptive coordinate anchors and
cached inverse moments, the optimized nullity curve of that construction, and
the arbitrary-disconnected-graph specialization.

No global lower bound for all dynamic pseudoinverse algorithms is proved. The
optimality statement applies only to the displayed exponent ledger. No
worldwide-priority certification, bit-complexity theorem, numerically stable
implementation, or empirical fast-backend benchmark is claimed.
