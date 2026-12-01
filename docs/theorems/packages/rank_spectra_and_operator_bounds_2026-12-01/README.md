# Exact rank spectra and operator divided differences

Research derivations prepared on 1 December 2026.

This archive contains two complete mathematical manuscripts, their editable
LaTeX sources, exact verification programs and recorded results. The recent
theorems specified in the request are accepted as inputs. The proofs here
establish the stated deductions from those inputs.

## Start here

| File | Content |
| --- | --- |
| papers/rank_spectra.pdf | Exact arithmetic rank spectrum, extremal geometry, optimal rank-query reconstruction, and forced excess rank |
| papers/rank_spectra.tex | Editable source for the first manuscript |
| papers/divided_differences.pdf | Sharp constant-two bound at every divided-difference order, with matrix-function consequences |
| papers/divided_differences.tex | Editable source for the second manuscript |
| verification/verify_rank_spectrum.py | Exact Boolean calculations and implementations of the reconstruction and Gauss-sum algorithms |
| verification/verify_divided_differences.py | Exact symbolic checks of the operator identities and extremizers |
| verification/*json | Recorded verification results |
| provenance/SOURCES.md | Dependency ledger and comparison with neighboring work |
| provenance/source_manifest.json | Repository commits, source paths, and hashes of the two directly used source texts |
| provenance/validation_report.json | PDF build checks and recorded verification scope |
| build.py | Portable PDF rebuilding and optional verification |
| SHA256SUMS | Integrity hashes for the archive contents |

The PDFs are self-contained. The sources require no external figures or
BibTeX database.

## 1. A complete spectrum of minimal elliptic-curve ranks

Let K/Q be a real multiquadratic extension of degree D = 2^r. Its quadratic
characters are indexed by V = F_2^r. Suppose every constituent quadratic
twist of E has equal analytic and algebraic rank q(x) in {0,1}.

The accepted ProveIt source proves that these patterns are exactly

    q = Q + ABC,

where Q is a Boolean polynomial of degree at most two and A, B, C are
homogeneous linear forms. It also supplies an exceptionally strong
simultaneous arithmetic realization theorem. Its concluding question (ii)
asks for the exact possible weights of Q + ABC. The first manuscript
answers that question in every dimension.

For r >= 3, put h = ceil(r/2) and

    B_r = {0}
          union {+/- 2^(-k) : 0 <= k <= h}
          union {+/- 3*2^(-k) : 2 <= k <= h}.

The possible total ranks are exactly

    W_r = {2^(r-1)*(1-b) : b in B_r}.

There are exactly 4*ceil(r/2)+1 values. Every value is attained under the
accepted realization theorem, which also transfers its full-BSD and
collective-linear-disjointness conclusions.

For degree 64, the complete list is

    0, 8, 16, 20, 24, 28, 32, 36, 40, 44, 48, 56, 64.

For degree 2^100, there are only 201 possible total ranks. Fixing the
base rank c removes exactly one endpoint: D if c=0, and 0 if c=1.
The same source curve E_(r,c) realizes all remaining values in infinitely
many collectively linearly disjoint extensions. These restrictions apply
to the stipulated minimal-constituent setting, not to arbitrary elliptic
curves over degree-D fields.

### Why the classification is finite

If A, B, C are dependent, ABC has Boolean degree at most two and a
quadratic Gauss sum applies. Otherwise choose three coordinates
u=(A,B,C), and eliminate the remaining variables in symplectic pairs.
Every pair contributes a factor 1/2 to the normalized bias. The radical
variables impose at most three affine equations on u.

The only remaining signed sum is over an affine subspace of F_2^3.
On the full three-dimensional space, the cubic coefficient makes the
truth-table weight odd, giving signed sums +/-2 or +/-6. On proper
affine subspaces, ordinary quadratic sums apply. This proves the stated
list. Constants, quadratic hyperbolic pairs, the cores xyz and xyz+x,
and complementation explicitly attain every listed bias.

### Geometry at the first nonzero rank

If 0 < rank E(K) < D/4, then rank E(K)=D/8. Moreover there are a surjective
linear map L: V -> F_2^3 and b in F_2^3 such that

    q(x) = 1 precisely when L(x)=b.

For the intermediate field F_U corresponding to U <= V,

    rank E(F_U) = 0                              if b is not in L(U),
                 2^(dim U - rank(L restricted U)) otherwise.

Thus three binary equations determine the entire intermediate-field rank
pattern at the lower extreme. The upper extreme is obtained by taking
the complement.

### Optimal reconstruction from quadratic-field ranks

Assume c=q(0) is known. A rank query for the nontrivial quadratic field
indexed by x returns c+q(x), so supplies one bit. Put

    N_r = r(r+1)/2,
    t = ceil(log(1/delta) / log(64/43)).

There is a randomized algorithm using at most

    N_r + 21r + 7t

queries, with failure probability at most delta, that recovers the whole
pattern. Once it is recovered, the rank over any specified intermediate
field is computed by two quadratic Gauss sums using O(r^3) operations
over F_2 and polynomial-size integer arithmetic.

The algorithm uses third polarization. A random triple detects the
nonzero decomposable cubic with probability exactly 21/64. A detected
frame reveals its three linear factors; the remaining quadratic is
interpolated from basis vectors and their pairwise sums.

At least N_r queries are necessary in the worst case for any algorithm
with success probability at least 2/3 on every promised pattern. This is
a black-box information bound: it does not price the computation of an
elliptic-curve rank and is not a lower bound for algorithms given full
arithmetic descriptions of a curve and its fields.

### Two further consequences

Across all dimensions, the normalized-rank set has 1/2 as its only
accumulation point. Any convergent sequence with a different limit is
eventually constant.

Even without minimality, the sign spectrum forces extra rank. If R is the
total analytic rank, and p_r(R) is the largest element of W_r not exceeding
R, the total excess above root-number parity is at least R-p_r(R).
For example, for r >= 5 a total rank 3D/16 forces at least D/16 units of
excess. If each twist has rank at most two, at least D/32 twists have rank
two. This is an implication under the stated bounds, not an existence
claim for that example.

## 2. One sharp constant for all divided-difference orders

The second manuscript accepts the complete Crouzeix inequality with
constant two from OpenAI mathematics family 325.

Let T_0,...,T_k be pairwise commuting finite complex matrices on a common
Hilbert space, and let K be the convex hull of their numerical ranges.
For a finite matrix-valued function F holomorphic near K, the jointly
evaluated divided difference satisfies

    ||F^[k](T_0,...,T_k)|| <= (2/k!) max_(z in K) ||F^(k)(z)||.

The factor 2 is sharp for every k. Take all nodes equal to
J = [[0,2],[0,0]] and F(z)=z^(k+1)/(k+1)!.
Then W(J) is the unit disk, the maximum on the right is 1, and the
left side is 2/k!.

The proof establishes the operator Hermite--Genocchi identity by a
resolvent Feynman-parameter argument, and applies the accepted complete
Crouzeix inequality once to each convex combination of the nodes. The
constant does not grow with k. No diagonalizability assumption is used.

The same estimate holds for matrices acting in independent tensor slots.
Sharpness has not been established for that narrower subclass.

### Consequences with precise norm choices

For scalar holomorphic f and rectangular X, with
K=conv(W(A) union W(B)),

    ||f(A)X - Xf(B)||_F <= 2 max_K |f'| ||AX-XB||_F.

In particular, the Frobenius norm of the Fréchet derivative satisfies

    ||Df(A)||_(F->F) <= 2 max_(W(A)) |f'|.

The sharp universal derivative constant is shown to be at least sqrt(2);
this work leaves it in the interval [sqrt(2),2].

For arbitrary higher derivative directions, the proved bound is

    ||D^k f(A)[E_1,...,E_k]||_op
        <= 2 max_(W(A)) |f^(k)| product_j ||E_j||_nuclear.

For rank-one directions, nuclear and operator norms coincide. The
manuscript also supplies the resulting factorial Taylor remainder bound
for low-rank perturbations. It does not replace nuclear norms by
unrestricted operator norms or claim an all-order Frobenius theorem.

## What is proved, and what is proposed as new

The strongest completed contribution is the exact arithmetic spectrum
and its reconstruction theory. It resolves the explicit weight question
in the supplied ProveIt packet. The Boolean algebra behind it belongs to
classical quadratic-form and Reed--Muller theory; that theory is credited,
not claimed as an invention here.

The operator contribution is the full commuting-tuple formulation with
an order-independent sharp constant and the displayed consequences.
Neighboring work already uses Crouzeix bounds, Kronecker sums, and
Hermite--Genocchi formulas. The paper identifies those antecedents.

The mathematical implications are proved in the manuscripts. A targeted
literature comparison does not certify worldwide priority or establish
that either result has been recognized as a major breakthrough. No
Lean formalization of these new deductions is claimed.

## Reproduce the artifacts

Use Python 3.10 or later. The rank verification has no third-party Python
dependency. The operator checks were run with SymPy 1.14.0, pinned in
requirements.txt.

From the archive root:

~~~sh
python3 -m pip install -r requirements.txt
python3 build.py
python3 build.py --verify-only
~~~

The first build command uses an installed pdflatex and ordinary LaTeX
packages, including AMS mathematics, Latin Modern, geometry, microtype,
hyperref, fancyhdr, enumitem, and needspace. It performs three passes to
resolve references. Optional combined rebuilding and verification:

~~~sh
python3 build.py --verify
~~~

To run the checks directly:

~~~sh
python3 verification/verify_rank_spectrum.py --output verification/rank_spectrum_verification.json
python3 verification/verify_divided_differences.py --output verification/divided_differences_checks.json
~~~

Recorded results include:

- 8,524,032 exhaustive truth tables across the quadratic and canonical
  one-cubic cosets in dimensions 3 through 6. Changes of coordinates
  account for arbitrary independent cubic factors when comparing weights.
- 300 reconstruction cases, 300 exact Gauss-sum comparisons, 2,400
  intermediate-subspace comparisons, and 320 extremal-geometry checks.
- A dimension-100 rank evaluation performed without enumerating 2^100
  inputs.
- 21 exact operator Hermite--Genocchi polynomial identities, sharp
  examples through order ten, the derivative lower example,
  quasicommutators, a rank-one contraction, and negative controls for
  omitted commutativity and an incorrect transpose.

All recorded checks passed. Finite computations supplement the proofs;
they do not establish arbitrary-dimensional theorems, compute actual
elliptic-curve ranks, or verify the imported source theorems.

To check the original delivered file hashes before rebuilding, use
sha256sum -c SHA256SUMS where that utility is available. A rebuilt PDF
may have different metadata and therefore a different hash.
