# Inscribed regular tetrahedron in every convex body in ℝ³

Lean proves that every convex body in `ℝ³` (`EuclideanSpace ℝ (Fin 3)`) admits an inscribed
non-degenerate regular tetrahedron of positive edge length `s > 0`, with all four vertices on
`frontier K`.

See [`PROOF_OUTLINE.md`](PROOF_OUTLINE.md) for a self-contained mathematical outline of the proof.

## Main theorems

* `InscribedTetrahedron.exists_inscribed_regularTetrahedron_of_isCompact`:
  for every compact convex set `K ⊆ ℝ³` with `(interior K).Nonempty`, there exist
  `a : Fin 4 → EuclideanSpace ℝ (Fin 3)` and `s > 0` such that `a i ∈ frontier K ⊆ K` for all
  `i`, `convexHull ℝ (Set.range a) ⊆ K`, and `dist (a i) (a j) = s` for all `i ≠ j`.
* `InscribedTetrahedron.interior_nonempty_iff_volume_pos`:
  for a convex set `K ⊆ ℝ³`, `(interior K).Nonempty ↔ 0 < MeasureTheory.volume K` (with
  `volume K < ⊤` whenever `K` is bounded).
* `InscribedTetrahedron.exists_inscribed_regularTetrahedron_of_volume_pos` and
  `InscribedTetrahedron.exists_inscribed_regularTetrahedron_of_isClosed_volume_pos`:
  bounded positive-volume formulations matching non-degenerate convex bodies of finite positive
  volume.

## Proof structure

1. **[`Sperner2D.lean`](Lean/InscribedTetrahedron/Sperner2D.lean)**:
   two-dimensional Sperner's lemma on the triangular grid `{(i, j) | i + j ≤ N}`, proved by
   algebraic double-counting of `{0, 1}`-edges in `ZMod 2`.
2. **[`SimplexEqualValue.lean`](Lean/InscribedTetrahedron/SimplexEqualValue.lean)**:
   2D KKM equal-value consequence on the standard 2-simplex `stdSimplex2`: three continuous
   functions vanishing on their respective opposite faces and never simultaneously non-positive
   share a common strictly positive value at some point.
3. **[`TetrahedronCone.lean`](Lean/InscribedTetrahedron/TetrahedronCone.lean)**:
   half-turns in `ℝ³` and the dual basis of the three standard cube-diagonal unit vectors
   parameterize a continuous family of equilateral unit-vector triples `(u 0, u 1, u 2)` on the
   closed upper hemisphere over `stdSimplex2`. Any continuous function `ρ` on the upper hemisphere
   vanishing on the equator and bounded below by `c * ⟪u, e3⟫` (`c > 0`) takes a common value
   `s ≥ c * √2 / (3 * √3)` on some triple with pairwise inner product `1 / 2`.
4. **[`ConvexBody.lean`](Lean/InscribedTetrahedron/ConvexBody.lean)**:
   takes a maximal inscribed ball touching `frontier K`, normalizes it by a rigid motion to
   `closedBall (r • e3) r ⊆ K' ⊆ {z ≥ 0}` with `0 ∈ frontier K'`, applies the equilateral-cone
   theorem to the continuous radial boundary function of the strictly-bottomed convex
   approximations `approxBody K' r (1 / (n + 2))`, and passes to a convergent subsequence as
   `n → ∞` (preserving `s ≥ 2r√2 / (3√3) > 0` and all four vertices on `frontier K'`).
5. **[`Audit.lean`](Lean/InscribedTetrahedron/Audit.lean)**:
   `#print axioms` audit confirming that every public theorem depends only on the standard Lean
   axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Building

From the repository root (serially, one module at a time):

```powershell
$env:LAKE_JOBS = '1'; $env:LEAN_NUM_THREADS = '2'; lake build +InscribedTetrahedron.Sperner2D
$env:LAKE_JOBS = '1'; $env:LEAN_NUM_THREADS = '2'; lake build +InscribedTetrahedron.SimplexEqualValue
$env:LAKE_JOBS = '1'; $env:LEAN_NUM_THREADS = '2'; lake build +InscribedTetrahedron.TetrahedronCone
$env:LAKE_JOBS = '1'; $env:LEAN_NUM_THREADS = '2'; lake build +InscribedTetrahedron.ConvexBody
$env:LAKE_JOBS = '1'; $env:LEAN_NUM_THREADS = '2'; lake build +InscribedTetrahedron
$env:LAKE_JOBS = '1'; $env:LEAN_NUM_THREADS = '2'; lake build +InscribedTetrahedron.Audit
```
