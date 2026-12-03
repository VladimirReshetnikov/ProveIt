# Proof audit and scope

## Core proof chain

1. **Independent-query overlap.** Run F on U, retain the terminal transcript, and resample all unqueried labels from an independent U'. The hybrid field has the correct conditional law. Running G on the hybrid and on U' gives identical transcripts unless G's independent query set meets F's set. This establishes the covariance bound with a product of revealments. The independence is essential.
2. **Symmetry and susceptibility.** Each row and column of the revealment kernel sums to the mean number of queries. Thus absolute covariance mass is at most twice the square of that mean. For the Ising broadcast, covariance at distance k is theta^k and sphere size is d b^(k-1). The susceptibility diverges exactly at b theta >= 1.
3. **Fractional moment bound.** For conditional query size n, the radial inclusion probability is <= min(1,n/b^r). Conditional query sets remain independent after fixing their two sizes, and their marginals remain radial. Split k at log_b(nm). In the long-distance range use the projection of an intersection vertex onto the geodesic between centers, count at most b^j possibilities at transverse depth j, then sum over pairs of distances r,s. The excess over log_b(nm) controls the number and weight of possible j. The exponential tail in r-log_b(n) dominates the excess weight for every 0<p<1. The short-distance range uses the probability bound 1, not the potentially much larger expected intersection count. This gives weighted covariance summability at p=1/2 as well as all other 0<p<=1.
4. **Criticality.** If b^p theta >= 1, the geometric weighted covariance series diverges. At theta=b^(-1/2), p=1/2 already violates summability. The lower bounds apply even when arbitrary nonlocal jumps cost only one query each.
5. **Positive construction.** Independent undirected edge states are generated using directed uniform variables assigned by independent neighbor ranks. Reading radius two around each visited open-cluster vertex suffices to discover the cluster. The minimum-priority vertex supplies its independent color. On a tree this is exactly the copy-or-resample broadcast. At b theta<=1, clusters are finite almost surely; below equality they have exponential moments. The number of queried labels is between cluster size and (1+d^2) times cluster size.
6. **Arbitrary root protocols.** If a decision algorithm for an equivariant factor uses an asymmetric coordinate system, a Haar-random root-preserving automorphism symmetrizes its marginal query law. Its seed can be stored in a separate component of the root's IID label, adding at most one read. Fubini handles equivariance stated almost surely for each fixed automorphism. This removes the symmetry assumption for the qualitative obstructions.
7. **Approximate laws.** Invariant joining error epsilon changes each covariance by at most 4 epsilon + 4 epsilon^2 <= 5 epsilon. Keep distances with theta^k>=10 epsilon, then insert the covariance lower bound into the weighted sum. This is a joint-law metric, not approximation of a single marginal.

## Boundary checks

- `theta=0`: the root's own fair sign is sufficient; the cluster algorithm also works.
- `theta=1/b`: cluster exploration terminates a.s.; susceptibility is infinite. No contradiction.
- `theta=1/sqrt(b)`: the assumed measurable factor exists, but finite square-root moment for any terminating query implementation is ruled out. The existence of a terminating implementation there remains open in this note.
- `p=1`: use the susceptibility bound (no limiting argument in p required).
- `p=1/2`: size-conditioned saturation handles the endpoint directly. The simpler unconditioned union-bound proof gives pointwise decay but not a uniform summability bound.
- `p<1/2`: the excess-depth weight is absorbed because 1-p-max(0,1/2-p)>0.
- `N=0`: contributes no intersection event; no log of zero is taken.
- All expectation inequalities are interpreted in the extended nonnegative reals; infinite moments make lower bounds automatic.

## Limitations and decisions

The accepted OpenAI theorem is assumed, not reproved. Exact finite-mean threshold is unconditional in the defined query model, but the existence/nonexistence of measurable factors outside the constructive regime uses that premise. Fractional-moment obstruction is necessary, not a full matching characterization. Approximation exponents and near-threshold mean exponents are lower bounds only. A full literature-priority check and Lean formalization were not performed. The checks in `verify.py` are finite regressions, not a formalization of the infinite probability arguments. No repository files were modified.
