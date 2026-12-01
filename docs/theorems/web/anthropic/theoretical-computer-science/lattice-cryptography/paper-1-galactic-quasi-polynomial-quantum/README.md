<a id="lattices-paper-1"></a>

# A5.1. Galactic quasi-polynomial quantum algorithms for integral and module lattices

**Main statements:** 81. [Paper PDF](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/papers/01-quasi-polynomial-quantum-algorithms.pdf) · [Formal statement index](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01.lean).

**Source overview.**

Quantum programs solve lattice problems in a number of steps that is quasi-polynomial in the
rank and polynomial in the length of the input. `Cases` is a good place to start; the main theorems stand in
`PartOne` to `PartFive`.
* `Cases`. Eight short statements with numbers of fixed width: rotations of `ℤ^m`, vectors of norm one, Module-SIS,
  Module-LWE, and schemes like ML-KEM and ML-DSA at large degree (Section 12.5).
* `PartOne`, integral lattices of rank `m`, in `m^(4 log m + 4 log log 4m) β^C` steps. An orthonormal basis of a lattice
  isometric to `ℤ^m` (`Theorem_1_1`). A full-rank set of norm at most `12 m` in the dual lattice and, given it, decoding
  up to distance `1/2`, discrete Gaussian samples on the dual lattice and the unimodular summands (`Theorem_1_4a` to
  `1_4d`, `Corollary_1_5`).
* `PartTwo`, module lattices of rank `k` over `ℤ[x]/(xⁿ + 1)`; the time is quasi-polynomial in `n` for `k ≤ log^O(1) n`.
  The canonical filtration with a certificate, by a classical program with a sampling oracle (`Theorem_A`) and by a
  quantum program (`Corollary_9_9`). Short certificates exist, and semistability is in NP ∩ coNP for bounded rank
  (`Corollary_24_8`, `24_9`). List decoding up to `nd_min/γ` for fixed `γ > 1`, SIVP and CVP within `O(k n)`, Gaussian
  samples (`Theorem_Ba` to `Bd`). Search Module-LWE on random instances (`Theorem_9_1`, `Theorem_C`). Module-SIS, and
  the densest rank-one submodule in rank two, which in an NTRU lattice contains a short key (`Theorem_Da`, `Db`,
  `D_NTRU`). For large `n`, the worst-case problem that Langlois and Stehlé reduce to Module-LWE, at the noise rates at
  which polynomially many samples determine the secret (`Abstract_allNoiseRates`). The other statements `Abstract_…` are
  the sentences of the paper's Summary of results on these problems («the abstract» in the comments on this paper).
* `PartThree`, lattices over rings of integers. A classical program with a sampling oracle approximates the canonical
  polygon and certifies the approximation (`Theorem_14_1`). Bounds for the maximal slopes of Weyl modules and for
  integral forms on them (`Theorem_25_1a`, `25_1b`).
* `PartFour`. All points of an integral lattice within distance one of a target, and Gaussian samples under (Width for
  radius `1`), given short dual vectors (`Theorem_26_1a`, `26_1b`). For fields of degree `n` that are Galois over a
  totally real subfield: integral forms on ideals within a factor 3 of a small multiple of the squared canonical norm,
  and SVP and SIVP on ideals within `n^O(1) rd_K` (`Theorem_26_3`, `Abstract_ideals`).
* `PartFive`. The indecomposable orthogonal summands of a lattice (`Theorem_31_1`), also those in a given sublattice
  (`31_2a`, `31_2b`). Generators of `2`-groups of isometries (`31_4`, `31_7a`). Linear isometries between modules of
  rank at most `log m` over `ℤ[x]/(xⁿ + 1)` (`31_5`, `Abstract_moduleIsometries`) and onto `A^u` for CM-orders `A`
  (`Corollary_39_8`). Isometries from Barnes-Wall lattices of rank `4^j` (`31_7b`, `31_7c`, `Abstract_barnesWall`).
  Asymptotically smaller bounds for the problems of Parts 1 and 4 (`38_3a` to `38_3d`, `38_5`, `Corollary_38_4`; the
  comparison is `Statement_smallerBounds`). The lower bounds `2^(cn)` for search and distinguishing LIP at polynomial
  gap fail for certain families (Section 31.4, `Abstract_lowerBoundsFail`).

- [Statements](statements.md)
- [Lean declarations and formal statements](lean.md)
- [Formal notation reference](../lean-notation.md)
