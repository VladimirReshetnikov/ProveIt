# Universal tetrahedral enclosure bound in ℝ³

Self-contained Lean 4 formalization of
[`docs/report.tex`](docs/report.tex) (*"A Further Improvement of the Universal Tetrahedral
Enclosure Bound via Averaged Near-Minimal Star Contacts"*), including the 2D/3D polytope
mixed-volume theory from first principles.

## Main theorems

* `EnclosingTetrahedron.enclosing_tetrahedron_bound`:
  for every compact convex body `K ⊆ EuclideanSpace ℝ (Fin 3)` with `(interior K).Nonempty`,
  `0 < minEnclosingVol K` and `minEnclosingVol K < (27000 / 3071) * (volume K).toReal`.
* `EnclosingTetrahedron.unitCube_minEnclosingVol`:
  for the unit cube `unitCube01 = [0, 1]³`, `minEnclosingVol unitCube01 = 9 / 2`.

Consequently the universal enclosing-tetrahedron constant satisfies
`9 / 2 ≤ v_* ≤ 27000 / 3071 ≈ 8.791924454575`.

## Proof structure

1. **[`Certificates.lean`](Lean/EnclosingTetrahedron/Certificates.lean)**:
   all exact rational constants, analytic properties of `C_fun e = 4 / ((1 + 3e)(2 - 3e)²)`
   and `gamma_fun e = e - 2/3 + 2 / (3 √(1 + 3e))`, and all rational certificate comparisons.
2. **[`FourierMotzkin.lean`](Lean/EnclosingTetrahedron/FourierMotzkin.lean)**:
   support functions, Hahn–Banach separation, Fourier–Motzkin elimination (`HasHRep` closure
   under Minkowski addition, positive scaling, translation, and negation), and outer
   H-polytope approximation `exists_decreasing_hPolytopes_approx` for compact convex bodies in `ℝ³`.
3. **[`PolytopeVolume.lean`](Lean/EnclosingTetrahedron/PolytopeVolume.lean)**:
   orthogonal slicing (`sliceEquiv`), face slices and `faceVol`, the polytope right-derivative
   theorem `tendsto_volume_add_smul_sub_div`, Minkowski vector-area cancellation, the pyramid
   volume formula `volume_hPolytope_eq_sum_faceVol`, and common normal sets for Minkowski sums.
4. **[`MixedVolume.lean`](Lean/EnclosingTetrahedron/MixedVolume.lean)**:
   1D Minkowski length linearity, 2D mixed area `V2` and 3-body quadratic expansion (including
   degenerate faces), 3D mixed volume `V3` (3-body cubic expansion, face-sum formula, symmetry,
   multilinearity, monotonicity), the reference tetrahedron `P_tet` (`vol = 8/3`, facet area
   `2√3`) and cuboctahedron `D_body = P_tet + (-P_tet)` (square facet area `8`), and the master
   inclusion bound `mixedVolume_inclusion_bound` for arbitrary compact convex `K ⊇ P_tet`.
5. **[`Normalization.lean`](Lean/EnclosingTetrahedron/Normalization.lean)**:
   exact simplex and slack-coordinate tetrahedron volumes, existence of a minimum enclosing
   tetrahedron, **Lemma 2** (`facet_centroids_mem_of_min`), affine normalization to
   `P_tet ⊆ K' ⊆ S_tet` (`minEnclosingVol K' = 72`), and the barycentric identities.
6. **[`DirectionalBounds.lean`](Lean/EnclosingTetrahedron/DirectionalBounds.lean)**:
   the four tilted supporting stars (Section 3), **Lemma 3** (`intercept_ineq`), AM–GM
   geometric-mean concavity interpolation, **Lemma 4** (`uniform_centroid_bound`,
   `centroid_tet_subset`, `directional_centroid_bound`), master mixed-volume comparison,
   **Lemma 5** (`F_b0_antitone`), and the initial localization (`l < L ≤ R`, `b < B < B₀`).
7. **[`TemplateAndMain.lean`](Lean/EnclosingTetrahedron/TemplateAndMain.lean)**:
   **Lemma 6** (barycentric cap `y_j < 0.756`), **Proposition 7** (`B < B₁`), **Lemma 8**
   (Minkowski template inclusions for `U_i`), mean-deficit Cauchy–Schwarz contradiction,
   **Theorem 1** (`enclosing_tetrahedron_bound`), and Section 8 (`unitCube_minEnclosingVol`).
8. **[`Audit.lean`](Lean/EnclosingTetrahedron/Audit.lean)**:
   `#print axioms` audit confirming that every public theorem depends only on the standard Lean
   axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Building

From the repository root (strictly serial, one module at a time):

```powershell
$env:LAKE_JOBS = '1'; $env:LEAN_NUM_THREADS = '2'; lake build +EnclosingTetrahedron.Certificates
$env:LAKE_JOBS = '1'; $env:LEAN_NUM_THREADS = '2'; lake build +EnclosingTetrahedron.FourierMotzkin
$env:LAKE_JOBS = '1'; $env:LEAN_NUM_THREADS = '2'; lake build +EnclosingTetrahedron.PolytopeVolume
$env:LAKE_JOBS = '1'; $env:LEAN_NUM_THREADS = '2'; lake build +EnclosingTetrahedron.MixedVolume
$env:LAKE_JOBS = '1'; $env:LEAN_NUM_THREADS = '2'; lake build +EnclosingTetrahedron.Normalization
$env:LAKE_JOBS = '1'; $env:LEAN_NUM_THREADS = '2'; lake build +EnclosingTetrahedron.DirectionalBounds
$env:LAKE_JOBS = '1'; $env:LEAN_NUM_THREADS = '2'; lake build +EnclosingTetrahedron.TemplateAndMain
$env:LAKE_JOBS = '1'; $env:LEAN_NUM_THREADS = '2'; lake build +EnclosingTetrahedron
$env:LAKE_JOBS = '1'; $env:LEAN_NUM_THREADS = '2'; lake build +EnclosingTetrahedron.Audit
```
