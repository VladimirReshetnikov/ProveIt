import FiniteRows
import TensorRows
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Data.Finset.Lattice.Fold

/-! Finite monomial maxima for jets of a one-dimensional integral formal group. -/
namespace FiniteKatz
open PowerSeries Finset IsUltrametricDist

variable {R K : Type*} [CommRing R] [NormedField K] [Algebra R K]

/-- Maximum of n+1 explicitly specified column norms. -/
noncomputable def rowMax (y : PowerSeries K) (n : ℕ) : ℝ :=
  (range (n+1)).sup' ⟨0, by simp⟩ (fun k ↦ ‖(n.factorial : K) * coeff n (y^k)‖)

theorem rowMax_isGreatest (y : PowerSeries K) (n : ℕ) :
    IsGreatest ((fun k : ℕ ↦ ‖(n.factorial : K) * coeff n (y^k)‖) '' Set.Icc 0 n)
      (rowMax y n) := by
  constructor
  · obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup' (s := range (n+1)) ⟨0, by simp⟩
      (fun k ↦ ‖(n.factorial : K) * coeff n (y^k)‖)
    exact ⟨k, ⟨Nat.zero_le _, by simpa [Nat.lt_succ_iff] using hk⟩, he.symm⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact Finset.le_sup' (fun k ↦ ‖(n.factorial : K) * coeff n (y^k)‖)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2))

theorem rowMax_nonneg (y : PowerSeries K) (n : ℕ) : 0 ≤ rowMax y n := by
  obtain ⟨k, _, hk⟩ := (rowMax_isGreatest y n).1
  exact hk ▸ norm_nonneg _

theorem rowMax_zero (y : PowerSeries K) : rowMax y 0 = 1 := by
  simp [rowMax]

/-- All monomials are bounded by the same finite maximum since the later
columns vanish. -/
theorem monomial_le_rowMax (y : PowerSeries K) (hy : y.constantCoeff = 0) (n k : ℕ) :
    ‖(n.factorial : K) * coeff n (y^k)‖ ≤ rowMax y n := by
  by_cases hk : k ≤ n
  · exact (rowMax_isGreatest y n).2 ⟨k, ⟨Nat.zero_le _, hk⟩, rfl⟩
  · have hz : coeff n (y^k) = 0 :=
      coeff_of_lt_order n ((ENat.natCast_lt_natCast.mpr (Nat.lt_of_not_ge hk)).trans_le
        (le_order_pow_of_constantCoeff_eq_zero k hy))
    simpa [hz] using rowMax_nonneg y n

variable [IsUltrametricDist K]

/-- Every integral substitution has its n-th jet bounded by the finite
monomial maximum, and some integral monomial realizes that value. -/
theorem rowMax_subst_isGreatest (bounded : ∀ r : R, ‖algebraMap R K r‖ ≤ 1)
    (y : PowerSeries K) (hy : y.constantCoeff = 0) (n : ℕ) :
    IsGreatest (Set.range (fun G : PowerSeries R ↦ ‖(n.factorial : K) * coeff n (G.subst y)‖))
      (rowMax y n) := by
  constructor
  · obtain ⟨k, _, hk⟩ := (rowMax_isGreatest y n).1
    refine ⟨(X : PowerSeries R)^k, ?_⟩
    change ‖(n.factorial : K) * coeff n (((X : PowerSeries R)^k).subst y)‖ = _
    rwa [subst_pow (R := R) (HasSubst.of_constantCoeff_zero' hy),
      subst_X (R := R) (HasSubst.of_constantCoeff_zero' hy)]
  · rintro _ ⟨G, rfl⟩
    change ‖(n.factorial : K) * coeff n (G.subst y)‖ ≤ _
    rw [jet_row y hy]
    refine norm_sum_le_of_forall_le_of_nonneg (rowMax_nonneg y n) fun k _ ↦ ?_
    rw [Algebra.smul_def, norm_mul]
    simpa only [one_mul] using mul_le_mul (bounded _) (monomial_le_rowMax y hy n k)
      (norm_nonneg _) zero_le_one

/-- The finite maximum is invariant under a change of integral generator. -/
theorem rowMax_eq_of_range_eq (bounded : ∀ r : R, ‖algebraMap R K r‖ ≤ 1)
    (y z : PowerSeries K) (hy : y.constantCoeff = 0) (hz : z.constantCoeff = 0)
    (hsame : Set.range (fun G : PowerSeries R ↦ G.subst y) =
      Set.range (fun G : PowerSeries R ↦ G.subst z)) (n : ℕ) : rowMax y n = rowMax z n := by
  let jet (g : PowerSeries K) := ‖(n.factorial : K) * coeff n g‖
  have h := rowMax_subst_isGreatest bounded y hy n
  change IsGreatest (Set.range (fun G : PowerSeries R ↦ jet (G.subst y))) _ at h
  rw [Set.range_comp' jet (fun G : PowerSeries R ↦ G.subst y), hsame,
    ← Set.range_comp' jet (fun G : PowerSeries R ↦ G.subst z)] at h
  exact h.unique (rowMax_subst_isGreatest bounded z hz n)

/-- The finite sequence is submultiplicative under an integral group law. -/
theorem rowMax_add_le (bounded : ∀ r : R, ‖algebraMap R K r‖ ≤ 1)
    (y : PowerSeries K) (hy : y.constantCoeff = 0) (F : MvPowerSeries (Fin 2) R)
    (hadd : y.subst ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) + MvPowerSeries.X 1) =
      F.subst (fun i ↦ y.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) K)))
    (m n : ℕ) : rowMax y (m+n) ≤ rowMax y m * rowMax y n := by
  obtain ⟨k, _, hk⟩ := (rowMax_isGreatest y (m+n)).1
  change ‖((m+n).factorial : K) * coeff (m+n) (y^k)‖ = _ at hk
  rw [← hk]
  have hpow : (y^k).subst ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) + MvPowerSeries.X 1) =
      (F^k).subst (fun i ↦ y.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) K)) := by
    rw [subst_pow (R := K) ((HasSubst.X _).add (HasSubst.X _)),
      MvPowerSeries.subst_pow (MvPowerSeries.hasSubst_of_constantCoeff_zero
        (fun i ↦ constantCoeff_subst_eq_zero (by simp) y hy)), hadd]
  rw [mixed_jet_formula y (y^k) hy (F^k) hpow]
  apply norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (rowMax_nonneg y m) (rowMax_nonneg y n))
  intro d _
  rw [Algebra.smul_def, norm_mul, norm_mul]
  have hh := mul_le_mul (monomial_le_rowMax y hy m (d 0)) (monomial_le_rowMax y hy n (d 1))
    (norm_nonneg _) (rowMax_nonneg y m)
  simpa only [one_mul] using mul_le_mul (bounded _) hh
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one

#print axioms rowMax_isGreatest
#print axioms rowMax_zero
#print axioms rowMax_nonneg
#print axioms rowMax_subst_isGreatest
#print axioms rowMax_eq_of_range_eq
#print axioms rowMax_add_le

end FiniteKatz
