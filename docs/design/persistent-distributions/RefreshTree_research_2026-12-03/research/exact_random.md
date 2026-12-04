# Certified bounded geometric sampler: proof and model

`code/exact_random.py` provides

```python
bounded_geometric(prob: Fraction, remaining: int, rng, stats=None) -> int
```

The result is the first successful trial, in `1..remaining`, or `remaining+1`
when none succeeds. The only random primitive is `rng.getrandbits(k)`.
The proof assumes these bits are independent and fair. Seeded pseudorandom
experiments reproduce results but do not establish the distribution theorem.

## Exact survival inversion

Write `s=1-prob` and `N=remaining`. For one uniform random real U in [0,1),
let G be the largest k in {0,...,N} satisfying U < s^k. The answer is G+1.
For j=1,...,N the event returned j is

    s^j <= U < s^(j-1),

whose length is `prob*s^(j-1)`. The event returned N+1 has length s^N.
This is exactly the desired distribution.

The code holds a t-bit prefix of U, so U is confined to its half-open dyadic
interval. It binary searches the monotone survival thresholds. A comparison
is made only when this interval lies wholly on a certified side of a
threshold enclosure. Ambiguous comparisons extend the *same* U prefix,
then restart the search. Resampling U after an ambiguity would be wrong.

## Certified dyadic powers

For scale S=2^B, enclose s between floor(S*s)/S and ceil(S*s)/S. Binary
exponentiation multiplies intervals, rounding each lower product down and
upper product up to the same scale. All interval endpoints stay in [0,1].
Therefore inclusion is an induction using monotonicity of multiplication on
[0,1], independent of any numerical approximation hypothesis.

For exponent e>=1, the enclosure width is at most `(3e-2)/S`.
One way to see this is to expand the repeated-squaring expression into an
ordinary multiplication tree with e copies of the initial interval and e-1
multiplications. Each initial width is at most 1/S. On [0,1] multiplication
adds at most the widths of its input intervals. Its two directed roundings
add at most 2/S. Sharing a squared intermediate does not change this expanded
expression bound. Thus e/S+2(e-1)/S is sufficient. The code uses the looser
4e/S in selecting its precision.

Let L=ceil(log2(N+1))=N.bit_length(). Set B=t+L+4. For every e<=N, the
threshold enclosure width is at most 2^(-t)/4.

## Almost-sure termination and expected arithmetic cost

For a fixed survival threshold, an ambiguous comparison requires U to lie
within the enclosure enlarged by at most one t-bit cell on each side.
This set has measure at most `(9/4)*2^(-t)`. A union bound over all N
thresholds bounds the probability *any possible binary-search comparison*
is ambiguous by `(9/4)*N*2^(-t)`.

The first pass uses t=L+4, so that bound is at most 9/64. Each failed pass
adds eight fresh bits to the same prefix, reducing the unconditional failure
bound by 256. Consequently the number of passes has a geometric tail and
constant expectation. No independence among pass failures is needed.
The number of random bits is O(log(N+2)) in expectation. The random excess
precision has an exponential tail. Non-dyadic exact boundary bitstreams can
force indefinite refinement, but have probability zero under fair bits.

A pass makes O(log(N+2)) threshold comparisons. Each power enclosure uses
O(log(N+2)) integer multiplications/roundings. The sampler therefore uses
O(log^2(N+2)) expected big-integer operations. The precision of intermediate
power bounds is O(log(N+2)) in expectation; to incorporate a b-bit input
fraction, the initial numerator scaling/division uses O(b+log(N+2)) bits.
No denominator-to-the-N power or integer with Theta(N) digits is formed.
Since precision has an exponential tail, standard polynomial integer
arithmetic costs also have their natural polylogarithmic expectation.

These are **not** O(1) word-RAM draws. The paper's strongest abstract bound
may instead instantiate the geometric primitive with Bringmann and Friedrich,
*Exact and Efficient Generation of Geometric Random Variates and Random
Graphs*, ICALP 2013, pp. 267--278, DOI 10.1007/978-3-642-39206-1_23.
Their bounded sampler has expected time

    O(1 + log(min{1/p,N}) / w),

under their word-RAM and efficient normalized-probability bitstream
assumptions. For w=Omega(log(N+2)) it is O(1). The present delivered helper
is simpler and independently verifiable, with an explicit polylogarithmic
overhead. Its correctness does not depend on that literature theorem.

## Meaningful verification

`test_exact_random.py` checks power enclosures and the width bound against
exact Fraction powers, every outcome interval for many small rational
parameters, exact inverse-transform outcomes on rational uniform points,
endpoint probabilities, dyadic boundaries, forced high-precision refinement,
and caps as large as 10^18 with probabilities as small as 2^-10000. The tests
use no statistical goodness-of-fit claim as a substitute for proof.

## Separate sampler-update theorem caveats

For RefreshTree, fixed or exogenous p,q and an iid p input batch imply iid q
output under coordinatewise maximal coupling. The rejection count K has
distribution Binomial(M,TV(p,q)) **unconditionally**. Conditional on a
realized input batch it is generally Poisson-binomial. If q is chosen after
viewing the batch, the iid output assertion need not hold: for M=1 and
p=(1/2,1/2), choose q=(3/4,1/4) when X=0 and q=(1/4,3/4) when X=1. The
maximal-coupling refresh always retains X, which is not distributed as q
conditional on q. Persistent siblings are correlated, and do not constitute
fresh conditionally independent draws given their parent or one another.

The optimality objective is the expected number of changed labelled slots.
It is not a claim of maximal probability that the entire batch stays equal.

