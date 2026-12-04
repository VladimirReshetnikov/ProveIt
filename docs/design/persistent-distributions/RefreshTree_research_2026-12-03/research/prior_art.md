# Sample maintenance: related work and novelty boundary

This audit concerns a fixed pool of explicitly labelled independent samples
whose categorical target distribution changes, not merely a sampler that can
answer new draws after weight updates.  The literature search did not locate
the complete combination of proportional-run transition certificates,
output-sensitive conditional repair of an indexed existing pool, and fully
persistent pool versions.  This is a bounded search result, not a proof that
the combination is new.

## Directly relevant precedents

* Jacob, Lindsten, and Schön, *Coupling of Particle Filters*,
  [arXiv:1606.01156v2](https://arxiv.org/html/1606.01156v2), Section 2.4 and
  Appendix A.  This is the most relevant coupling comparison: finite-weight
  resampling uses the overlap `min(p_i,q_i)` and product residual coupling.
  Its conditional construction starts from an already drawn ancestor vector.
  The stated batch procedure takes linear time in the number of particles.
  The coupling law and optimal expected changed-coordinate count are prior
  work; an indexed implementation can improve the cost of applying that law
  to structured transitions.

* Meligrana and Fazzone, *Weighted Reservoir Sampling With Replacement from
  Data Streams*, WWW 2026, 8789–8792,
  DOI [10.1145/3774904.3792966](https://doi.org/10.1145/3774904.3792966),
  [author manuscript](https://arxiv.org/html/2403.20256v7).  This is a fixed
  labelled reservoir maintained as positive-weight items arrive.  The paper
  attributes Bernoulli replacement to Chaudhuri et al. (1999), the binomial
  optimization to Park et al. (2007), and adds skipping over stream arrivals.
  A binomial count plus a uniform distinct slot subset is therefore not a
  new contribution.  Their skipping theorem counts generated random variates;
  reading the stream remains necessary.  Its update model adds items rather
  than arbitrarily reweighting an existing ordered population.

* Keret and Gorfine, *Analyzing Big EHR Data—Optimal Cox Regression
  Subsampling Procedure with Rare Events*, JASA 118(544), 2262–2275, 2023,
  DOI [10.1080/01621459.2023.2209349](https://doi.org/10.1080/01621459.2023.2209349).
  Algorithm 1 maintains a weighted independent reservoir under arrival of a
  batch by choosing a binomial number of slots, a uniform distinct subset,
  and multinomial replacements from the arriving batch.  This directly
  anticipates batched append-only weighted sample-pool repair.

* Gemulla's [2008 thesis](https://www.uni-mannheim.de/media/Einrichtungen/dws/Files_People/Profs/rgemulla/publications/gemulla08thesis.pdf)
  discusses correlated acceptance-rejection reservoir maintenance, attributed
  to Olken and Rotem (1992), alongside *A Dip in the Reservoir: Maintaining
  Sample Synopses of Evolving Datasets* (VLDB 2006).  Uniform insertion
  chooses a binomial number of slots; deletion repairs occurrences of the
  deleted item.  Thus occurrence-indexed deletion repair is an established
  special case, not a novelty claim of this work.

* Matulef, *Final Report: Sampling-Based Algorithms for Estimating Structure
  in Big Data*, Sandia SAND2017-1475,
  DOI [10.2172/1367498](https://doi.org/10.2172/1367498),
  [publisher metadata](https://www.sandia.gov/research/publications/details/final-report-sampling-based-algorithms-for-estimating-structure-in-big-data-2017-02-01/).
  The dynamic weighted reservoir discussion uses weighted random pairing
  and may carry empty slots after weight decreases.  This is relevant to
  arbitrary weight changes, but its deferred compensation differs from
  immediately returning an exact fixed-size independent pool.

## Output-sensitive subset primitives

* Huang and Wang, *Subset Sampling and Its Extensions*,
  [arXiv:2307.11585](https://arxiv.org/abs/2307.11585).
  Dynamic independent subset sampling has expected output-sensitive query
  bounds; its range extension includes logarithmic indexing overhead.

* Yi, Wang, and Wei, *Optimal Dynamic Subset Sampling: Theory and
  Applications*, KDD 2023, DOI
  [10.1145/3580305.3599458](https://doi.org/10.1145/3580305.3599458),
  [arXiv:2305.18785](https://arxiv.org/abs/2305.18785).

* Gan, Umboh, Wang, Wirth, and Zhang, *Optimal Dynamic Parameterized Subset
  Sampling*, PACMMOD 2(5), 209, DOI
  [10.1145/3695827](https://doi.org/10.1145/3695827),
  [arXiv:2409.18036v1](https://arxiv.org/html/2409.18036v1).
  Query probabilities have the parameterized form
  `min(w(x)/(alpha*sum(w)+beta),1)`.  Expected query cost is O(1+output),
  with constant update time and linear space under the stated integer-word
  model.  The work explicitly distinguishes exact bounded-precision sampling
  from an implementation that assumes logarithms or real random primitives.
  RefreshTree should not claim Bernoulli skipping or output-sensitive subset
  enumeration itself as new.

## Exact geometric primitive

Bringmann and Friedrich, *Exact and Efficient Generation of Geometric Random
Variates and Random Graphs*, ICALP 2013, DOI
[10.1007/978-3-642-39206-1_23](https://doi.org/10.1007/978-3-642-39206-1_23),
[author PDF](https://hpi.de/friedrich/docs/publications/2013/ICALP_a.pdf),
is the direct source for the bounded geometric primitive.  The delivered
`series_random.py` specializes its construction to exact rational inputs;
`series_random.md` provides an independent correctness and cost argument.
This avoids relying on a binomial black box or on an approximate logarithm.

## Necessary restrictions on the sample law

For fixed p and q, or a transition schedule independent of the sample values,
coordinatewise maximal coupling sends an iid p pool to an iid q pool and
changes an expected `M*TV(p,q)` labelled slots.  Conditional on an arbitrary
realized input pool, the number of rejected slots is generally Poisson
binomial; the `Binomial(M,TV)` statement is unconditional over the iid input
pool and the fresh repair randomness.

An update chosen after examining the pool need not preserve the conditional
iid interpretation.  For one sample X from `(1/2,1/2)`, let q assign 3/4 to
the observed X and 1/4 to the other value.  The overlap rule always retains
X.  Conditional on q, its output is deterministic, rather than q-distributed.
Selecting a persistent parent based on its sample contents causes the same
issue.  Deterministic version histories and exogenous branch selection avoid
this dependence.  Persistent siblings can be correlated even when each
individual version has its correct product marginal distribution.

The classical lower bound `M*TV(p,q)` concerns expected changed labelled
coordinates.  It does not establish optimal probability that the entire
batch remains unchanged, minimal arbitrary data-structure running time, or
minimal random-bit consumption.

