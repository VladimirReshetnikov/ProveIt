# RangeInverse

## Persistent linear algebra with rectangle updates and block responses

**Main deliverables: paper.tex and paper.pdf.**

RangeInverse maintains a nonsingular square matrix through arbitrary branching
histories. One update adds a scalar to every entry of an interval rectangle.
A query returns the sum of an interval rectangle of the inverse. It also supports
inverse entries, determinants, no-op identity, and read-only hypothetical batches.

## Main theorem

Any fully persistent point-update inverse backend can implement the range API
with:

- At most **8** safe point updates and **4** inverse-entry queries per accepted
  rectangle addition.
- At most **4** inverse-entry queries and no writes for singular endpoint
  rejection.
- At most **4** inverse-entry queries per inverse block sum.
- One backend determinant query per determinant query.

The adapter uses at most seventeen distinct candidate field scalars to find a
safe route. Every candidate is checked using the same small inverse panel.
Its update time is O(U(n)+Q(n)); its query time is O(Q(n)).
This preserves balanced exponents and an update exponent when Q=O(U).
It does not preserve every possible asymmetric tradeoff exactly.

The representation is B=D A D^T, where D is the anchored first-difference
matrix. An interval indicator becomes its two endpoints. Both dense updates
and dense inverse readouts become sparse. A deterministic two-stage detour
prevents singular intermediate point updates even when the public endpoint
is valid.

The reverse reduction uses singleton intervals. Thus this is a precise
constant-operation equivalence of the two interfaces.

## Numerical instantiation

Taking the supplied ProveIt claims as premises, as requested, and using
BranchWood:

| Operation or resource | Bound |
| --- | --- |
| Rectangle addition | O_epsilon(n^(1.31+epsilon)) amortized |
| Inverse block sum or inverse entry | O(n^(12991/9920)) worst case |
| Determinant / retaining a version handle | O(1) |
| Space after T accepted public additions | O(n^2 + T n^(37/31)) |
| Preprocessing | O_epsilon(n^(9/4+epsilon)) |

These numerical exponents come from the existing backend and its stated
rectangular multiplication assumption. The new proof is the range interface,
representation, atomic adapter, and transfer of those guarantees.

The specified comparator is an explicitly maintained dense inverse with an
inverse prefix-sum table: O(n^2) updates, O(1) block-sum queries, and
O(n^2+Tn^2) space when all dense versions are retained. RangeInverse improves
update and storage exponents while accepting slower scalar queries.
The paper does not claim a globally optimal exponent or priority over every
possible specialized construction.

## Files

| Path | Purpose |
| --- | --- |
| paper.tex, paper.pdf | Complete 16-page manuscript, proofs, diagram and references |
| code/rangeinverse.py | Exact persistent adapter and replaceable backend protocol |
| code/verify.py | Independent inversion, determinant, branching and atomicity checks |
| code/demo.py | Worked example |
| code/README.md | API and implementation contract |
| verification/verification.json, verification/verification.txt | Recorded core verification |
| verification/check_generalizations.py | Grid/tree/polynomial/unequal-transform checks |
| verification/generalizations.json, verification/generalizations.txt | Structural results |
| verification/demo_results.json | Demonstration output |
| verification/proof_review.md | Independent mathematical review |
| verification/prior_art_review.md | Prior work and precise novelty boundaries |
| verification/design_catalog_manifest.json | All 45 reviewed design README paths and blob SHAs |
| verification/environment.json | Reproduction environment and validation summary |
| SOURCES.md | Dependency ledger, snapshots, hashes and literature |
| Makefile | Standard rebuild commands |
| SHA256SUMS | Checksums of the delivered payload |

## Reproduce

Python 3.10 or later is sufficient for all reference checks.
No third-party Python packages are required.

~~~bash
python3 code/verify.py
python3 verification/check_generalizations.py
python3 code/demo.py
~~~

To compile the paper, use a configured TeX Live installation with pdfLaTeX,
Latin Modern, AMS packages, microtype, geometry, booktabs, tabularx, longtable,
enumitem, TikZ, fancyhdr and hyperref:

~~~bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
~~~

Run **make verify** for all three Python scripts, or **make pdf** for the
two LaTeX passes. Check original payload integrity before rebuilding:

~~~bash
sha256sum -c SHA256SUMS
~~~

A rebuild may change PDF metadata and elapsed-time fields in reports, so
checksums of those regenerated artifacts may differ.

## Minimal example

The implementation uses **zero-based, half-open intervals**.
The mathematics uses one-based, inclusive intervals.
All prototype arithmetic is exact modulo a prime p >= 17.

~~~python
import sys
sys.path.insert(0, "code")
from rangeinverse import RangeInverse, SingularMatrixError

index = RangeInverse([[1, 1], [1, 2]], p=101)
v0 = index.initial
v1 = index.rectangle_add(v0, 0, 1, 0, 1, -1)

assert index.last_route.parameter == 2
assert index.last_route.backend_updates == 8
assert index.determinant(v0) == 1
assert index.determinant(v1) == 100   # -1 modulo 101
assert index.inverse_sum(v0, 0, 2, 0, 2) == 1
assert index.inverse_sum(v1, 0, 2, 0, 2) == 0

# Fork the old root independently.
v2 = index.rectangle_add(v0, 0, 2, 0, 2, 1)
assert index.inverse_sum(v0, 0, 2, 0, 2) == 1

scenario = index.what_if(v0, [(0, 1, 0, 1, -1)], (0, 2, 0, 2))
assert scenario.nonsingular and scenario.response == 0
~~~

## Validation and implementation limits

The core run checked 6,960 rectangle update attempts, 100,114 inverse entries,
33,537 inverse block responses, 10,508 hidden intermediate backend roots,
and 1,200 simultaneous hypothetical scenarios. Every check passed.
The selected exhaustive family covers all nonsingular 2-by-2 matrices with
entries in {0,1,2,-1} over F_37, not every matrix over F_37.
Seeded histories cover F_17, F_37 and F_101 and orders 1 through 6.

The structural checks include high-degree stars and four-dimensional grids,
explicitly exercising the qualifications about support sizes.

**The reference backend is dense Sherman--Morrison, with O(n^2) field operations
per nonzero point update. It does not implement or benchmark the imported
n^1.31 fast backend.** The tests validate exact semantics and the constant
number of calls required by the reduction. The asymptotic result is a
proved reduction composed with the declared source theorem.

No new Lean or Rocq formalization is included. The new mathematics has
human-readable proofs and executable checks. Complexity is exact arithmetic,
not a floating-point stability or arbitrary rational bit-complexity claim.
This is a research deliverable, not a shipped Durable7 port.

## Applications and scope

The paper develops:

- Covariance of grouped observations in Gaussian precision models.
- Aggregate responses of linear systems to interval or box forcing.
- Exact path-weight aggregates in dense acyclic networks.
- Grid-box, subtree and fixed-degree piecewise-polynomial operations.
- Read-only simultaneous rectangle scenarios, including singular prefixes.

Public endpoints are nonsingular. Arbitrary dense block assignments,
unstructured dense vectors, changing matrix dimension, merging histories,
numerical stability, and full inverse output at scalar-query cost
are outside the claimed interface.

