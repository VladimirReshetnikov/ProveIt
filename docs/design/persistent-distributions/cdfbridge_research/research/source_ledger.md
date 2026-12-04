# CDFBridge: primary-source literature audit

Audit date: 2026-12-03 (user timezone). This is a scoped prior-art check,
not proof of worldwide novelty. Sources below were retrieved through web search
and the publisher/author full texts. No secondary generated paper summaries are
used as evidence.

## Recommended contribution statement

CDFBridge extends RatioBridge's existing shared-proportional-core representation
to exact order-sensitive functionals of the CDF difference. Its contribution is
the geometric summaries, monotone-crossing refinement, retained compact dual and
order witnesses, and the edit-sensitive construction theorem for arbitrary pairs
of persistent branch versions under interval rescaling and point assignment.

Do not claim a new CDF formula for Wasserstein distance, a new Kantorovich dual,
the first logarithmic dynamic KS statistic, the first persistent transport data
structure, or a universal improvement over every dynamic transport algorithm.
The literature search did not find the same exact operation bundle with the
same boundary-sensitive pair-query bound.

## Source ledger

### 1. Classical W1/CDF identity

S. S. Vallender. *Calculation of the Wasserstein Distance Between Probability
Distributions on the Line*. Theory of Probability & Its Applications,
18(4):784--786, 1974. DOI: https://doi.org/10.1137/1118101

Primary archive: https://www.mathnet.ru/eng/tvp4387
Accessible mobile archive:
https://m.mathnet.ru/php/archive.phtml?jrnid=tvp&option_lang=eng&paperid=4387&wshow=paper

The original abstract states the equality between the Wasserstein distance and
the L1 distance of the CDFs. The Russian original appeared in 1973; use 1974
when citing the English translation. This is the foundation, not CDFBridge's
new theorem. 

### 2. General one-dimensional transport and duality

Gabriel Peyre and Marco Cuturi. *Computational Optimal Transport*.
Foundations and Trends in Machine Learning, 11(5--6):355--607, 2019.
https://arxiv.org/abs/1803.00567
Full text: https://arxiv.org/html/1803.00567v4

Section 2.6 gives monotone 1D transport and the CDF formula (Eq. 2.37).
Section 6.1, Eq. 6.1, gives the supremum over 1-Lipschitz test functions;
Eq. 6.2 and the following 1D specialization reduce feasibility to adjacent
Lipschitz constraints. Consequently a piecewise-affine potential with derivative
minus the sign of the CDF difference is classical; CDFBridge compresses and
constructs it from shared versions. 

### 3. Exact dynamic Kolmogorov--Smirnov already exists

Daniel Kifer, Shai Ben-David, Johannes Gehrke.
*Detecting Change in Data Streams*. VLDB 2004, pp.180--191.
Primary author PDF:
https://www.cs.cornell.edu/johannes/papers/2004/vldb2004-change.pdf

Section 5, printed pp.188--189, maintains a selected pair of fixed-size windows
using weighted ordered keys. Signed atom weights are -1/m1 and +1/m2. A balanced
tree aggregates total, minimum prefix, and maximum prefix sums, giving
O(log(m1+m2)) changes and KS evaluation as the stream slides. This does not
compare an arbitrary pair of branch-version roots, handle mass normalization
after multiplicative interval edits, or compute W1. It prevents a claim of the
first logarithmic dynamic KS data structure. 

### 4. Persistent approximate 1D OT plans already exist

Pankaj K. Agarwal, Sharath Raghvendra, Keegan Yao.
*Fast Algorithms for Continuous Optimal Transport Between Histograms*.
34th Annual European Symposium on Algorithms (ESA 2026), LIPIcs 388,
Article 123, 23 pages. Published 2026-08-25.
https://doi.org/10.4230/LIPIcs.ESA.2026.123
Primary full text:
https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.123/LIPIcs.ESA.2026.123.html

Section 4 maintains approximate 1D transport plans during a sweep, preserving
versions by path copying. Under polynomial spread the greedy dyadic-tree plan is
O(log n)-approximate; insertion/deletion changes one path, using O(log n)
additional time and space. Larger fanout trades update time against approximation.
The surrounding problem is approximate continuous 2D histogram transport.
This is adjacent persistent transport prior art, but does not supply exact
arbitrary-version-pair queries after normalized multiplicative range updates.


### 5. Classical stochastic/convex order characterization

Alexander A. Gushchin, Dmitriy A. Borzykh.
*Integrated quantile functions: properties and applications*.
Modern Stochastics: Theory and Applications, 4(4):285--314, 2017.
https://doi.org/10.15559/17-VMSTA88
Primary full text: https://www.vmsta.org/journal/VMSTA/article/99/text

Section 2.3 and Theorem 5 characterize convex and increasing/decreasing convex
orders through integrated quantiles. The proof explicitly states the equivalent
stop-loss condition E[(X-t)+] <= E[(Y-t)+] for every t. For finite support,
convex order is equivalent to equal means and all stop-loss inequalities.
CDFBridge computes this classical predicate using compressed CDF geometry.


### 6. Fully dynamic approximate geometric matching

Gramoz Goranci, Peter Kiss, Neel Patel, Martin P. Seybold, Eva Szilagyi,
Da Wei Zheng. *Fully Dynamic Euclidean Bi-Chromatic Matching in Sublinear
Update Time*. ICML 2025, PMLR 267:20162--20186.
Primary page: https://proceedings.mlr.press/v267/goranci25a.html
Primary PDF:
https://raw.githubusercontent.com/mlresearch/v267/main/assets/goranci25a/goranci25a.pdf

Theorem 1.1 treats two dynamic equal-cardinality point sets in the plane,
with pair insertion/deletion, O(1/epsilon)-approximate matching, and
O(n^epsilon/epsilon) worst-case update time. This establishes a substantial
dynamic transport literature, but uses a different approximate geometric model.
It is optional background rather than the nearest competitor to CDFBridge.


### 7. Sublinear EMD through range-counting oracles

Anne Driemel, Morteza Monemizadeh, Eunjin Oh, Frank Staals,
David P. Woodruff. *Range Counting Oracles for Geometric Problems*.
SoCG 2025, LIPIcs 332, Article 42.
https://doi.org/10.4230/LIPIcs.SoCG.2025.42
Primary full text:
https://drops.dagstuhl.de/storage/00lipics/lipics-vol332-socg2025/html/LIPIcs.SoCG.2025.42/LIPIcs.SoCG.2025.42.html

Theorem 2 estimates 1D EMD between size-n sets in [Delta] using approximately
s range-counting queries, with constant multiplicative and O(Delta*n/s^2)
additive error, with constant success probability. This is sublinear approximate
query access rather than exact computation from shared persistent structure.
author metadata was also independently
verified by the companion CDFBridge audit.

## Repository comparisons

RatioBridge is the direct predecessor and should receive prominent attribution.
Its own paper already proves proportional-run extraction from range multipliers
and point assignments, with at most 2k+1 runs and
O(1+k*log(1+n/k)) construction. CDFBridge should reuse that theorem or restate
its proof with explicit attribution, not claim core/scalar sharing as novel.
Source: the pinned ProveIt path
`docs/design/persistent-collections/RatioBridge_2026-12-03/paper/ratio_bridge.tex`.

The ProveIt cactus transport sensitivity structure preprocesses a fixed network
and base supply, then handles balanced changes at k vertices in
O(k*log^3 n). Its sparse-supply parameter differs from the number of interval
rescalings in CDFBridge. A single nontrivial range multiplication followed by
normalization can alter the mass at every support point, so the supply change
can be dense while CDFBridge retains O(1) proportional regions.
Source path: `docs/design/transport-networks/cactus_transport_sensitivity/paper.tex`.
These comparisons are based on the inspected ProveIt design catalog; consult
the actual cactus paper before quoting detailed bounds in the final paper.

## A simple model-separation example (our derivation)

Let n be even, x_i=i, and let the base raw weights all be one. Multiply the
first n/2 weights by two. The old normalized masses are 1/n; the new masses
are 4/(3n) on the left and 2/(3n) on the right. All n atom masses differ, but
there are two proportional regions. Any sparse-supply method parameterized by
the number of changed vertices sees k=n; CDFBridge sees one range edit. This
does not prove a lower bound for all possible data structures. It demonstrates
why the edit model is materially different and where the asymptotic advantage
over dense materialization or sparse atom-difference evaluation occurs.

## Search coverage and limitation

Queries covered exact/dynamic/one-dimensional earth-mover distance, Wasserstein
segment/persistent trees, dynamic matching on the line, dynamic KS, stochastic
dominance data structures, compressed transport potentials, and range updates.
Most uses of "dynamic Wasserstein" concern continuous-time transport rather
than dynamic data structures; most "persistent Wasserstein" hits concern
persistence diagrams rather than data-structure persistence. These homonyms
are not competing results. Search absence does not justify an unqualified
priority statement.

The defensible paper phrasing is: "We introduce and analyze CDFBridge, an
extension of RatioBridge for exact CDF-based geometry. The prior works examined
do not provide this operation bundle or its edit-sensitive pair-query bound."

