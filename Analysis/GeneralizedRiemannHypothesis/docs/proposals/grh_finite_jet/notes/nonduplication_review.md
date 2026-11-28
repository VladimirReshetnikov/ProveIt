# Nonduplication audit: finite-jet selection of a remote cutoff

**Final freshness supplement:** a bounded check at
`ca29a241d168a0d21097271e0d0fcf95d6d877d1`, observed 2026-11-28 20:00:07
UTC, adds six folders and expands the union below from 40 to 46 names.
All 60 new text inputs were screened, with relevant primary passages read;
no further overlap was found. See `final_freshness.md` and
`final_freshness.json`. The adaptive proposal and six relevant Lean source
blobs are unchanged from `e091e5`.

## Conclusion and exact claim boundary

The proposed **quantitative finite-jet localization theorem** was not found in
the audited proposal corpus. It is an incremental replacement for the analytic
selection lemma inside the existing `grh_adaptive_far_cutoff` proposal, whose
signed remainder interface and order of arithmetic choices should be retained
and credited.

The binomial finite-difference identity is **not new**. The historical
`grh_real_samples_and_nearest_poles` proposal already uses finite differences
of real Laplace samples and polynomial cancellation. The new theorem changes
the consumer and the sufficient input: a single fixed finite polynomial jet
at the origin, combined with a polynomially widening admissible window,
selects a favorable point for a signed remainder combination. Neither the
existing finite-difference report nor the adaptive-cutoff report states or
suggests this localization contract in its proof, implementation plan or
further-research passages.

This is a source-specific nonduplication finding, not a claim of mathematical
priority for binomial kernels, Abel summation or finite differences. It also
does not certify a net Lean line reduction before implementation.

## Candidate being compared

For an integer `N >= 1` fixed after the final exponent tolerance is chosen,
use the probability density

\[
 p_{N,t}(v)=(N+1)t\,e^{-tv}(1-e^{-tv})^N,\qquad v\ge0.
\]

Its integral is one. If `F(u)` is the real Laplace transform of a linearly
bounded real function and

\[
 F(u)=P_{N-1}(u)+O(u^N)\quad(u\downarrow0),
\]

then finite binomial cancellation gives

\[
 \int_0^\infty f(v)p_{N,t}(v)\,dv
 =(N+1)t\sum_{j=0}^N(-1)^j\binom Nj F((j+1)t)
 =O(t^{N+1}).
\]

Set `t=A^(-3/2)` and admit any remote logarithmic cutoff in `[A,A^2]`.
The weighted lower and upper tails are bounded by

\[
\begin{aligned}
\int_0^A(1+v)p_{N,t}(v)\,dv
&\le (N+1)t^{N+1}
\left(\frac{A^{N+1}}{N+1}+\frac{A^{N+2}}{N+2}\right),\\
\int_{A^2}^\infty(1+v)p_{N,t}(v)\,dv
&\le (N+1)e^{-\sqrt A}(1+A^2+A^{3/2}).
\end{aligned}
\]

Thus for `f=f_0-c f_1` with `0<=c<=A^6`, positivity selects a point in the
window with upper error `O(A^((13-N)/2))`. Taking `A=x^(epsilon/12)` and
`N>13+48/epsilon` makes this `o(x^(-2))`. The polynomial jet, its constants
and the two underlying functions are fixed before `A` varies; the bounds
are uniform in the subsequently frozen coefficient `c`.

An equivalent indexing writes `N t exp(-tv)(1-exp(-tv))^(N-1)` and uses
`N>14+48/epsilon`. These are the same kernel, not separate proposals.

The new theorem has no moving derivative order, derivative-under-integral
adapter, Gamma moment identity, Cauchy derivative estimate, exponential
moment concentration proof or contour shift. Obtaining a finite polynomial
jet from the already proved local holomorphy remains a small analytic
adapter; a finite real expansion suffices for the theorem itself.

## Corpus and review scope

The inventory takes the union of:

| Snapshot | Proposal folders |
|---|---:|
| `76ce887a3a010b572d8b4c00cc99f3ecbd3ec2bf` | 18 |
| `6e1b236f34f7840c014fac93343746acfa69223b` | 32 |
| `e091e5131af582af7dcc6f0ed4c9367f0569c6cc` | 19 |

The union has **40 distinct folder names**. Three older catalogued labels
are also conservatively excluded: `grh-class-count-finite-quotient`,
`rh_two_order_tests_proposal`, and `robust_theta_labels`.

All 180 historical text inputs were retrieved at the 32-folder snapshot:
54 TeX, 70 Markdown and 56 text files, totaling 1,788,451 bytes. The eight
additional live folders contribute 63 inputs: 22 TeX, 5 Markdown, 26 text
and 10 TSV files, totaling 525,026 bytes. The team read the initial main
reports and all eight added live mathematical reports; targeted primary
reading was extended to historical reports relevant to a candidate.

For this candidate, all retrieved text was searched for finite differences,
finite/Taylor jets, fixed order/shape/rate, shrinking rates, positive kernels,
exponential sums, far/distant cutoffs and widening windows. Main reports,
included sections and plans were read for the closest hits below. This does
not mean that every supplementary checker or every historical proof was
independently verified.

## Closest primary comparisons

### 1. `grh_real_samples_and_nearest_poles`

Primary files, historical snapshot:

- `report.tex`, all 250 lines read; key algebra at 62–89.
- `LEAN_PLAN.md`, all read; first lemma specifies finite Taylor truncation.
- Further questions in the report, line 247, checked explicitly.

The existing lemma takes a nonnegative function `g`, a fixed sufficiently
large real center `c`, and samples `F(c-jh)`. It proves

\[
\sum_{j=0}^n(-1)^{n-j}\binom nj F(c-jh)
=\int_0^\infty g(v)e^{-cv}(e^{hv}-1)^n\,dv\ge0.
\]

Polynomial cancellation and `h -> 0` then establish nonnegative Taylor
coefficients of `F(c-w)`. A radial Taylor majorization and nearest-pole disk
argument replace the final Landau criterion. Its optional real-only
transform and targeted twist contract serve that zero-exclusion endpoint.

Its further questions concern a real-axis/fixed-point twist selector,
positive weighted averages over twist transforms controlling real residues,
and an abstract completely monotone real-sample interface. They do **not**
concern the remote arithmetic cutoff, a signed function with no pointwise
positivity, a finite jet at zero, or a window `[A,A^2]`.

The finite exponential-sum identity and cancellation should therefore be
explicitly credited. The new localization lemma is not a new proposal of
the real-sample Landau argument.

The retirement commit
`33dd868103b0865b13261e7a60784fcebb719940` says the nearest-pole alternative
added unnecessary apparatus for the residue-vanishing consumer and that the
separate PNT caller still required the complex transform. No claim should
be made that this finite-difference primitive is already integrated Lean
code. If absent, its formalization belongs in the new implementation cost.

### 2. `grh_adaptive_far_cutoff`

Primary files, live snapshot:

- `report.tex`, main Gamma proof at 227–349, arithmetic integration at
  378–510, source accounting at 546–590, Gaussian appendix at 655–704.
- `audit/analytic_review.txt` and `audit/novelty_review.txt`, both read.

The report already proposes selecting one favorable **signed** remote
cutoff after freezing the field and sparse places. It fixes a positive
Laplace rate, sends the Gamma shape to infinity with the window center,
and selects in `[V,2V]`. Cauchy's bound on the increasingly high derivative
and weighted Gamma exponential tails yield exponential error. Its second
proof uses a Gaussian and a fixed-local contour shift, again with that
window. Neither proof uses a fixed finite jet or finitely many Laplace
values tending to zero.

The review permits higher polynomial growth by finitely many additional
Gamma moments. That does not change the growing shape or give a finite-jet
selection theorem. No shrinking-rate or polynomially widening window
alternative appears in the report or reviews.

The new proposal must not count the signed interface, the changed order of
arithmetic choices, or the retirement of the old 617-line PNT/Tauberian
footprint as its new gain. Those are already proposed. Its target is the
separate Gamma/high-derivative selection machinery and its adapters.

### 3. `proof_simplifications/perron.tex`

The full included section was read. It replaces the original remote
Tauberian estimate by a direct smoothed Mellin/Perron contour shift,
using a growing quantitative zero-free strip and obtaining a pointwise
absolute error at every sufficiently large prescribed cutoff. It contains
no finite-jet existential localization. The main report's source and
assessment sections explicitly retain the strip input.

### 4. `shorter-theta-lift-proof`

The distant-cutoff section, 265–290, applies Siegel–Walfisz and partial
summation to obtain inverse logarithmic powers for a prescribed cutoff.
This is a pointwise asymptotic input, with no positive finite-difference
selector or widening window.

### 5. `rh_sparse_theta_proof`

The interpolation theorem, reciprocal-window average section and future
questions were read directly. The report sparsifies the **near** cutoff
using reciprocal convexity and suggests averaging normalized determinant
comparisons in a very small reciprocal window. It retains the fixed-modulus
PNT at the remote cutoff. Its future question about an averaged volume
estimate requires matching arithmetic data and gives no Laplace-jet
selection principle. The variable, window scale and analytic consumer
differ from the new proposal.

### 6. `grh_simplifications/sections/analytic.tex`

The complete analytic section was read. Its finite Abel truncation estimates
a fixed periodic character near one, replacing a global growth argument
and an infinite-strip three-lines argument. The endpoint is an unchanged
value/derivative bound for the classical zero-free-region branch. It does
not select the remote cutoff or use finite differences of Laplace values.

### 7. Other possible keyword collisions

`grh_frobenius_jet_simplification` uses nilpotent Frobenius in a finite
algebra of formal jets, in the divisibility argument. Its finite jets are
unrelated to finite real Laplace expansions. The archimedean proposal's
Laplace/Gamma identities concern Gaussian negative moments of a Gram
projection, not the prime-remainder selector. Arithmetic finite differences,
interpolation and torsion-grid packages likewise have different consumers.

## Recommended wording

“Assume the existing adaptive far-cutoff interface is implemented. Replace
its moving-order Gamma selection lemma by a fixed-order real-sample
selection lemma on a polynomially wider window. Reuse the binomial
finite-difference identity already present in the historical real-samples
proposal. The additional observation is that a finite polynomial jet at
the origin is enough to make the signed weighted average small, while
elementary tails fit the arithmetic error budget uniformly in the frozen
place ratio.”

Avoid the claims “new positive kernel”, “new adaptive cutoff”, “removes all
complex analysis”, or “saves the original 617 lines”. The claimed new
contract and source replacement are narrower and more precise.

## Reproducible evidence

- `current_historical_exclusions.tsv`: all 40 folder names and mechanisms.
- `proposal_history_decisions.json`: exact trees, snapshots and retirement
  commit messages.
- `historical32_text_manifest.json` and `live_text_manifest.json`: hashes
  and retrieval inventory.
- `final_candidate_semantic_hits.json`: relevant main-report/plan hits
  grouped by search family.
- `finite_jet_targeted_hits.txt`, `fixed_order_kernel_hits.txt`,
  `analytic_consumer_hits.txt`: broad search outputs used to find primary
  passages. These outputs contain many irrelevant mathematical collisions
  and are not themselves a semantic nonduplication proof.
