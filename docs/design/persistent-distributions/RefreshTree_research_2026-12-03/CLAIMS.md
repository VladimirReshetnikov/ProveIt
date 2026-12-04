# Claims and boundaries

## Established in the paper

1. A persistent labelled sample pool can be refreshed by visiting only
   deficient likelihood runs and the sample occurrences actually rejected.
2. The occurrence AVL and label array remain consistent, and all historical
   roots stay readable. Every returned change is real and every changed label
   is returned exactly once.
3. Conditioned on any supported source vector, the transition is the product
   of the classical coordinate maximal-coupling kernels.
4. For an iid source pool conditional on the selected distributions, the
   output is iid under the target, and the change count is exactly binomial
   with mean `M*TV(P,Q)`.
5. That mean is the smallest possible expected labelled Hamming change.
   This is a classical coupling lower bound; the implementation achieves it
   without scanning every label.
6. Tree work is `O(F + r log(M+1) + K(log(n+1)+log(M+1)) + 1)`; there are
   at most `r+K` exact geometric calls. Their total expected arithmetic work
   is `O(r+E[K])`. Exact random generation has unbounded tails.
7. An interval reweighting of mass `s` by factor `c` has total variation
   `s(1-s)|c-1|/(1-s+cs)`. The main bound is independent of interval length.
8. The geometric helper is exact in rational arithmetic and has expected
   constant word work for constant-word inputs, by the series-tail argument.

## Proven improvement and named comparators

Calling a single-sample RatioBridge refresh once per slot inspects all `M`
slots. The conditional index-coupling procedure in *Coupling of Particle
Filters* also has linear batch work. RefreshTree gives logarithmic expected
work for a one-range transition with `TV(P,Q)=Theta(1/M)`, while providing
stable labels, indexed values, persistence, and an explicit changed-ID list.
The paper does not assert domination of specialized insertion-only reservoir
algorithms or of all possible implicit sample representations.

## Not claimed

- The maximal-coupling law, geometric skipping, or sample maintenance itself
  is new.
- The proposal has been certified globally novel, peer reviewed, or formally
  verified in a proof assistant.
- Every adaptive choice based on the observed sample pool preserves iid
  target samples.
- Sibling or successive persistent versions are independent of each other.
- Minimum expected Hamming change maximizes the probability that the whole
  sample vector is unchanged.
- The operation takes worst-case time proportional to the realized `K` on
  every random bitstream.
- Arbitrary rational arithmetic costs constant bit time.
- The structure improves every workload, or avoids the initial `O(M)` sample
  storage and materialization.
- Weighted sampling without replacement, continuously changing payloads,
  arbitrary coordinate insertion, or a complete interacting particle filter
  is implemented.

## Evidence

The package includes written proofs, exhaustive rational mass checks for
small transitions, independent exact random-sampler checks, persistent
branch tests, and structural operation counts. Finite tests support the
implementation but do not replace the proofs or establish historical novelty.
