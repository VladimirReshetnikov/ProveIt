# Claims and boundaries

## Proved and implemented

1. On n fixed ordered coordinates, nonnegative point assignments and interval
   multiplications use O(log(n+1)) worst-case arithmetic work and new cells.
   Whole-vector scale, totals, and forks are O(1).
2. Any retained version can be edited; all older versions remain unchanged.
3. Exact normalized comparison returns W1, KS, CDF squared L2, squared energy,
   signed CDF integral, independent absolute difference, and an optional
   optimal dual potential.
4. Intrinsic pair work is O(F + z log(1+n/z)), where F counts aligned pair
   visits and z counts strict-crossing proportional-profile terminals.
   Direct unshared leaves are already charged in F.
5. For a total k point/scale operations from a common ancestor, pair work is
   O(1+k log(1+n/k)), interpreted as O(1) at k=0. All pairs cost O(n).
6. Under that history hypothesis, coalesced dual output has O(min(n,k+1)) runs.
7. After one build and u updates, retained storage is O(n+u log(n+1)). Each
   additional independent build costs O(n).
8. Same-position copying and prefix/range masses have O(log(n+1)) structural
   cost. Copying from an arbitrary source does not have the one-edit history
   guarantee unless the source's own history is also accounted for.

## Proved constructions beyond the shipped API

Fixed-degree prefix-polynomial losses, fixed piecewise-polynomial losses,
and optional mass-weighted prefix moments for pooled statistics. Their
integration domain, breakpoint conventions, and additional moment costs are
specified in the paper. No generic extension API is claimed implemented.

## Explicit comparator improvement

A sorted CDF scan is Theta(n). The proposed bound is o(n) for k=o(n),
including histories where Theta(n) normalized probabilities change. This is
a proved improvement over that comparator for the specified persistent
interface. It is not a lower bound for every possible dynamic distribution
index. Incremental designated-pair KS already has faster maintained queries.

## Not claimed

- Content-sensitive time from mere equality or a small number of unequal bins.
- Constant comparison after arbitrary numerical cancellation of a long history.
- A one-edit history bound for arbitrary unrelated range copies.
- New coordinates, negative weights, signed scaling, W2, or multidimensional OT.
- A compact explicit primal coupling in all cases.
- Constant-time arbitrary-precision integer arithmetic, wall-clock speedup from
  structural visit ratios, or deterministic memory-reclamation latency.
- Established first publication priority, universal optimality, formal
  proof-assistant verification, or production integration into Durable7.

The results are unconditional and use no unverified imported exponent theorem.
