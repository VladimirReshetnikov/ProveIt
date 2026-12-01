<a id="lattices-paper-2"></a>

# A5.2. Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP

**Main statements:** 24. [Paper PDF](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/papers/02-search-svp-to-sis-and-lwe.pdf) · [Formal statement index](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P02.lean).

**Source overview.**

Worst-case search problems on lattices of rank `n` reduce to average-case and to decision
problems. Most reductions find vectors that approximate the filtration by minima (Definition 1.2); such vectors solve
SVP, SIVP, SMP and SAP within the same factor. Here `δ` bounds the success probability or the advantage from below. The
reductions succeed with probability `1 - 2^(-n)` (17.5: `2/3`), in time polynomial in the length of the input and in the
numbers, such as `1/δ`, that each statement names.

* Theorem A, classical, with an oracle for `SIS_(n,m,q,β)`, `q ≥ C β √(n log n)`: vectors such that every sublattice
  `L' ≠ 0` lies in the span of those of norm at most `C β √n η_ε(L')`, hence the filtration within
  `C β √(n log (n m / δ))`; and CVP in rank `n - 1` within `C β √(n log (n m β / δ))`.
* Theorem B, classical, in the same rank, for `δ ≥ 2^(2-n)`: SIVP within `C √n g` from Hermite-SVP within `g` for a
  random lattice or its dual, with `O(n²/δ)` non-adaptive queries; the filtration within `C n^(3/2) √(log n) γ²` from
  `SIVP_γ`, and within `C n^(3/2) √(log (n / δ)) g²` from Hermite-SVP for a random lattice.
* Theorem C, quantum, with a circuit for search or decision `LWE_(k,m,q,α)`, `α q ≥ 2 √n`, `n ≤ k`: vectors as in
  Theorem A with `(C n / α) η_ε(L')`, hence the filtration within `C n √(log (n m ln (2/α) / δ)) / α`.
* Corollary 18.2, quantum, with a circuit for `GapSVP_γ` in rank `m + 1`, for `m ≥ max {n, 50}`, `γ ≤ 1.1^m` and
  `(7 γ m^(3/2))^(n/m) ≤ 0.2 √m`: the filtration within `O(n √(m log m) γ)`; for `γ ≤ n^c` the rank is `O_c(n)` and the
  factor `O_c(n^(3/2) √(log n) γ)`.
* Further on SIS: for suitable `m = O(n log n)` and `q, β ≤ poly(n)` it is equivalent to SVP, SIVP, SMP, SAP and CVP, up
  to polynomial factors and an increase of the rank (9.1); Theorem A (a) holds for Module-SIS (10.2); every modulus
  `q > β` gives the factor `C β √(n log (n m β_∞ / δ) / (1 - β²/q²))` (11.1), also for collisions of Ajtai's function
  (11.2).
* Further on random lattices: they are within `2^(-4n)` of Haar-random ones (13.5), for which Theorem B (a) holds as
  well (16.6); SIVP within `C n γ` from `SIVP_γ` on them (16.4); the filtration within `C √(n log (n / δ)) g g'` from
  primal-dual pairs (17.2); CVP within `C γ⁴ n^(7/2) log n` from `SIVP_γ` in rank `n + 1` (17.5).
* Further on LWE, for `n ≥ C' ln (n m ln (2/α) / δ)`: a sublattice between the terms of the smoothing filtration at `s`
  and at `C' √n s / α` (18.1), classically if `q ≥ 2^(n/2)` (23.1 (a)).

The statements `Abstract_…` give the consequences that the abstract announces.

- [Statements](statements.md)
- [Lean declarations and formal statements](lean.md)
- [Formal notation reference](../lean-notation.md)
