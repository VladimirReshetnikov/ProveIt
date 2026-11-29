import KatzWitness
import FiniteMaxRows

namespace FiniteKatz
open PowerSeries

/-- The generic finite Katz bound on formal power series. The addition law and
    the rescaling identity are inputs about the same parameter T. The equality
    about factorial norms is arithmetic; for a power of p it follows from Legendre. -/
theorem power_witness_of_integral_formal_law {R K : Type*}
    [CommRing R] [NormedField K] [IsUltrametricDist K] [Algebra R K]
    (bounded : ∀ u : R, ‖algebraMap R K u‖ ≤ 1)
    (T : PowerSeries K) (hT : T.constantCoeff = 0) (F : MvPowerSeries (Fin 2) R)
    (law : T.subst ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) + MvPowerSeries.X 1) =
      F.subst (fun i ↦ T.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) K)))
    (Y : PowerSeries R) {t : K} (ht : t ≠ 0) (ht₁ : ‖t‖ ≤ 1)
    (rescaling : rescale t T = C t * map (algebraMap R K) Y)
    {q : ℕ} (hq : 1 < q) {b : ℝ} (hb : 0 < b)
    (unit : ∀ j : ℕ, ‖algebraMap R K (coeff (q^j) Y)‖ = 1)
    (factorials : ∀ j : ℕ, ‖((q^j).factorial : K)‖ = (b*‖t‖)^(q^j - 1)) (n : ℕ) :
    ∃ k ≤ n, b^n ≤ ‖(n.factorial : K) * coeff n (T^k)‖ :=
  power_witness_of_row_bounds (algebraMap R K) bounded T Y ht ht₁ rescaling
    hq hb unit factorials (rowMax T) (rowMax_isGreatest T)
    (rowMax_nonneg T) (rowMax_zero T) (rowMax_add_le bounded T hT F law) n

/-- The integral law may be supplied on another generator of the same integral
    substitution range. The monomial witness is still a power of T. -/
theorem power_witness_of_generator_change {R K : Type*}
    [CommRing R] [NormedField K] [IsUltrametricDist K] [Algebra R K]
    (bounded : ∀ u : R, ‖algebraMap R K u‖ ≤ 1)
    (y T : PowerSeries K) (hy : y.constantCoeff = 0) (hT : T.constantCoeff = 0)
    (same : Set.range (fun G : PowerSeries R ↦ G.subst y) =
      Set.range (fun G : PowerSeries R ↦ G.subst T))
    (F : MvPowerSeries (Fin 2) R)
    (law : y.subst ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) + MvPowerSeries.X 1) =
      F.subst (fun i ↦ y.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) K)))
    (Y : PowerSeries R) {t : K} (ht : t ≠ 0) (ht₁ : ‖t‖ ≤ 1)
    (rescaling : rescale t T = C t * map (algebraMap R K) Y)
    {q : ℕ} (hq : 1 < q) {b : ℝ} (hb : 0 < b)
    (unit : ∀ j : ℕ, ‖algebraMap R K (coeff (q^j) Y)‖ = 1)
    (factorials : ∀ j : ℕ, ‖((q^j).factorial : K)‖ = (b*‖t‖)^(q^j - 1)) (n : ℕ) :
    ∃ k ≤ n, b^n ≤ ‖(n.factorial : K) * coeff n (T^k)‖ := by
  have hMax := rowMax_eq_of_range_eq bounded y T hy hT same
  apply power_witness_of_row_bounds (algebraMap R K) bounded T Y ht ht₁ rescaling
    hq hb unit factorials (rowMax T) (rowMax_isGreatest T)
    (rowMax_nonneg T) (rowMax_zero T) (n := n)
  intro m l
  simpa only [← hMax] using rowMax_add_le bounded y hy F law m l

end FiniteKatz
#print axioms FiniteKatz.power_witness_of_integral_formal_law
#print axioms FiniteKatz.power_witness_of_generator_change
