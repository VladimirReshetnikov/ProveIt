import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Data.Finsupp.Interval

namespace FiniteKatz

open PowerSeries Finsupp Finset
variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

/-- Coefficients separate for functions of independent variables.  This is the
two-input version of PowerSeries.coeff_subst_X_zero_subst_mul_X_one. -/
private lemma coeff_separate (f g : PowerSeries K) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
      (f.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) *
       g.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) K)) =
      coeff (e 0) f * coeff (e 1) g := by
  classical
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (single 0 (e 0), single 1 (e 1)) ?_ ?_]
  · grind [coeff_subst_single]
  · intro b hb hb'
    by_contra hmul_ne_zero
    rcases ne_zero_and_ne_zero_of_mul hmul_ne_zero with ⟨h0, h1⟩
    simp only [Fin.isValue, coeff_subst_single, ne_eq, ite_eq_right_iff,
      not_forall, exists_prop] at h0 h1
    apply hb'
    rw [Prod.ext_iff, ← mem_antidiagonal.mp hb, h0.1, h1.1]
    simp
  · intro he
    have he' : single 0 (e 0) + single 1 (e 1) = e := by
      ext i
      fin_cases i <;> simp
    exact absurd (mem_antidiagonal.mpr he') he

/-- Exact mixed-jet identity, summed over the finite rectangle [0,m] × [0,n].
A single integral group law and its k-th powers are the intended instances. -/
theorem mixed_jet_formula
    (y g : PowerSeries K) (hy : y.constantCoeff = 0)
    (H : MvPowerSeries (Fin 2) R)
    (hadd : g.subst ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) + MvPowerSeries.X 1) =
      H.subst (fun i ↦ y.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) K)))
    (m n : ℕ) :
    ((m+n).factorial : K) * coeff (m+n) g =
      ∑ d ∈ Finset.Iic ((single (0 : Fin 2) m + single 1 n) : Fin 2 →₀ ℕ),
        MvPowerSeries.coeff d H •
          (((m.factorial : K) * coeff m (y^(d 0))) * ((n.factorial : K) * coeff n (y^(d 1)))) := by
  classical
  let e : Fin 2 →₀ ℕ := single 0 m + single 1 n
  have e0 : e 0 = m := by simp [e]
  have e1 : e 1 = n := by simp [e]
  let u (i : Fin 2) : MvPowerSeries (Fin 2) K := y.subst (MvPowerSeries.X i)
  have hu : MvPowerSeries.HasSubst u := MvPowerSeries.hasSubst_of_constantCoeff_zero
    (fun i ↦ constantCoeff_subst_eq_zero (by simp) y hy)
  have hmono (d : Fin 2 →₀ ℕ) :
      MvPowerSeries.coeff e (d.prod fun i k ↦ (u i)^k) =
        coeff m (y^(d 0)) * coeff n (y^(d 1)) := by
    rw [Finsupp.prod_pow, Fin.prod_univ_two]
    unfold u
    rw [← subst_pow (HasSubst.X _), ← subst_pow (HasSubst.X _),
      coeff_separate, e0, e1]
  have hmixed := congrArg (MvPowerSeries.coeff e) hadd
  change MvPowerSeries.coeff e (g.subst _) = MvPowerSeries.coeff e (H.subst u) at hmixed
  rw [coeff_subst_X_zero_add_X_one, e0, e1] at hmixed
  have hfac : ((m+n).choose m : K) * (m.factorial : K) * (n.factorial : K) =
      ((m+n).factorial : K) := by
    rw [Nat.choose_symm_add (a := m)]
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.add_choose_mul_factorial_mul_factorial]
  have hmix : ((m+n).factorial : K) * coeff (m+n) g =
      ((m.factorial : K) * n.factorial) * MvPowerSeries.coeff e (H.subst u) := by
    rw [← hmixed, ← hfac]; ring
  have vanish {s t : ℕ} (hlt : s < t) : coeff s (y^t) = 0 :=
    coeff_of_lt_order s ((ENat.natCast_lt_natCast.mpr hlt).trans_le
      (le_order_pow_of_constantCoeff_eq_zero t hy))
  rw [hmix, MvPowerSeries.coeff_subst hu,
    finsum_eq_sum_of_support_subset _ (s := Finset.Iic e) ?_, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro d _
    rw [hmono]
    simp only [Algebra.smul_def, mul_assoc, mul_left_comm, mul_comm]
  · intro d hd
    change (MvPowerSeries.coeff d H) • (MvPowerSeries.coeff e (d.prod fun i k ↦ u i ^ k)) ≠ 0 at hd
    rw [hmono] at hd
    apply Finset.mem_Iic.mpr
    intro i
    fin_cases i
    · change d 0 ≤ e 0
      rw [e0]
      by_contra! large
      simp [vanish large] at hd
    · change d 1 ≤ e 1
      rw [e1]
      by_contra! large
      simp [vanish large] at hd

/-- The mixed derivative of an integral two-variable expansion takes values
in every R-submodule containing the products of the two monomial jet rows.
The expansion is the exact algebraic hypothesis supplied by an integral
formal group law; the coefficient parameter y itself may live over K. -/
theorem mixed_jet_mem
    (y g : PowerSeries K) (hy : y.constantCoeff = 0)
    (H : MvPowerSeries (Fin 2) R)
    (hadd : g.subst ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) + MvPowerSeries.X 1) =
      H.subst (fun i ↦ y.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) K)))
    (m n : ℕ) (L : Submodule R K)
    (hprod : ∀ a b : ℕ, ((m.factorial : K) * coeff m (y^a)) *
      ((n.factorial : K) * coeff n (y^b)) ∈ L) :
    ((m+n).factorial : K) * coeff (m+n) g ∈ L := by
  classical
  rw [mixed_jet_formula y g hy H hadd]
  exact L.sum_mem fun d _ ↦ L.smul_mem _ (hprod (d 0) (d 1))

/-- Span of all the monomial n-jets. Entries with k > n vanish for y(0) = 0. -/
def jetContent (R : Type*) {K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (y : PowerSeries K) (n : ℕ) : Submodule R K :=
  Submodule.span R (Set.range (fun k : ℕ ↦ (n.factorial : K) * coeff n (y^k)))

/-- The coefficient form of superadditivity. It requires only one law
identity for y. Its k-th power supplies the expansion for the k-th row entry. -/
theorem jetContent_add_le (y : PowerSeries K) (hy : y.constantCoeff = 0)
    (F : MvPowerSeries (Fin 2) R)
    (hadd : y.subst ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) + MvPowerSeries.X 1) =
      F.subst (fun i ↦ y.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) K)))
    (m n : ℕ) : jetContent R y (m+n) ≤ jetContent R y m * jetContent R y n := by
  apply Submodule.span_le.mpr
  rintro x ⟨k, rfl⟩
  apply mixed_jet_mem y (y^k) hy (F^k)
  · rw [subst_pow (R := K) ((HasSubst.X _).add (HasSubst.X _)),
      MvPowerSeries.subst_pow (MvPowerSeries.hasSubst_of_constantCoeff_zero
        (fun i ↦ constantCoeff_subst_eq_zero (by simp) y hy)), hadd]
  · intro a b
    apply Submodule.mul_mem_mul
    · exact Submodule.subset_span ⟨a, rfl⟩
    · exact Submodule.subset_span ⟨b, rfl⟩

#print axioms mixed_jet_formula
#print axioms mixed_jet_mem
#print axioms jetContent_add_le
end FiniteKatz
