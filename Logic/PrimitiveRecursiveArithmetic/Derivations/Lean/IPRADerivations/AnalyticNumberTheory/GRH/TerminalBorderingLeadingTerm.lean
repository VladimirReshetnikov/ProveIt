import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# The leading coefficient of a bordered prefix minor

Expand the determinant along the appended row. The variable at its
last position is greatest in the source column order, its sign is
positive, and its cofactor is exactly the shortened prefix minor.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingLeadingTerm

open MvPolynomial Finset MonomialOrder Finsupp Matrix Fin

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

variable {Row R J : Type} [CommRing R]

/-- Separate the variables in the removed row from the variables in all other rows. -/
def rowExpansion [DecidableEq Row] (x : Row) :
    MvPolynomial (Row × ℕ) R ≃ₐ[R]
      MvPolynomial ℕ (MvPolynomial ({a : Row // a ≠ x} × ℕ) R) :=
  (renameEquiv R (((Equiv.optionSubtypeNe x).symm.prodCongr 1).trans optionProdEquiv)).trans
    (sumAlgEquiv R ℕ ({a : Row // a ≠ x} × ℕ))

/-- Compare exponents at the largest column position where they differ. -/
def columnOrder : MonomialOrder ℕ := lex (σ := ℕᵒᵈ)

/-- An upper bound on the support together with the coefficient at that bound. -/
abbrev HasLeadingTerm (F : MvPolynomial ℕ R) (γ : ℕ →₀ ℕ) (g : R) : Prop :=
  columnOrder.degree F ≼[columnOrder] γ ∧ F.coeff γ = g

private theorem hasLeadingTerm_monomial (γ : ℕ →₀ ℕ) (g : R) :
    HasLeadingTerm (monomial γ g) γ g :=
  ⟨degree_monomial_le _, by simp⟩

private theorem hasLeadingTerm_mul
    {F G : MvPolynomial ℕ R} {γ δ : ℕ →₀ ℕ} {f g : R}
    (hF : HasLeadingTerm F γ f) (hG : HasLeadingTerm G δ g) :
    HasLeadingTerm (F * G) (γ + δ) (f * g) := by
  constructor
  · grw [degree_mul_le, map_add, map_add, hF.1, hG.1]
  · rw [coeff_mul_of_add_of_degree_le hF.1 hG.1, hF.2, hG.2]

/-- The exact prefix minor used throughout the source proof. -/
def prefixMinor (R : Type) [CommRing R] {h : ℕ} (T : Fin h → Row) :
    MvPolynomial (Row × ℕ) R :=
  Matrix.det (Matrix.of fun i (j : Fin h) => X (T i, j.val))

/-- Keep the surviving rows in order and append the eliminated row if the column was shortened. -/
def borderedRows (x : Row) {h b : ℕ} (T : Fin h → {a : Row // a ≠ x}) :
    Fin (h + b) → Row :=
  fun i => if hi : i.val < h then (T ⟨i.val, hi⟩).val else x

private theorem single_lt_single {i h : ℕ} (hi : i < h) :
    Finsupp.single i 1 ≺[columnOrder] Finsupp.single h 1 := by
  refine ⟨OrderDual.toDual h, ?_, ?_⟩
  · intro j hj
    change h < OrderDual.ofDual j at hj
    change (Finsupp.single i 1) (OrderDual.ofDual j) = (Finsupp.single h 1) (OrderDual.ofDual j)
    have hji : i ≠ OrderDual.ofDual j := by omega
    have hjh : h ≠ OrderDual.ofDual j := by omega
    simp [hji, hjh]
  · change (Finsupp.single i 1) h < (Finsupp.single h 1) h
    simp [Nat.ne_of_lt hi]

private theorem last_coefficient {h : ℕ} (g : Fin (h + 1) → R) :
    HasLeadingTerm (∑ j : Fin (h + 1), monomial (Finsupp.single j.val 1) (g j))
      (Finsupp.single h 1) (g (Fin.last h)) := by
  classical
  have term (j : Fin (h + 1)) :=
    hasLeadingTerm_monomial (Finsupp.single j.val 1) (g j)
  have lower (j : Fin (h + 1)) (hj : j ≠ Fin.last h) :
      columnOrder.degree (monomial (Finsupp.single j.val 1) (g j)) ≺[columnOrder]
        Finsupp.single h 1 := by
    have ne : j.val ≠ h := fun hn => hj (Fin.ext hn)
    exact (term j).1.trans_lt (single_lt_single (by omega))
  constructor
  · apply degree_sum_le.trans
    apply Finset.sup_le
    intro j _
    by_cases hj : j = Fin.last h
    · subst j
      exact (term (Fin.last h)).1
    · exact (lower j hj).le
  · rw [coeff_sum]
    rw [Finset.sum_eq_single (Fin.last h)]
    · exact (term (Fin.last h)).2
    · intro j _ hj
      exact coeff_eq_zero_of_lt (lower j hj)
    · simp

/-- The source bordering identity for one column over any commutative ring. -/
theorem bordered_prefix_minor [DecidableEq Row] (x : Row) {h b : ℕ}
    (T : Fin h → {a : Row // a ≠ x}) (hb : b ≤ 1) :
    HasLeadingTerm (rowExpansion x (prefixMinor R (borderedRows (b := b) x T)))
      (Finsupp.single h b) (prefixMinor R T) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · have unchanged : rowExpansion x (prefixMinor R (borderedRows (b := 0) x T)) =
        monomial (Finsupp.single h 0) (prefixMinor R T) := by
      simp [borderedRows, rowExpansion, (T _).prop, monomial_eq, prefixMinor, Matrix.det_apply']
    rw [unchanged]
    exact hasLeadingTerm_monomial _ _
  · let cofactor (j : Fin (h + 1)) : MvPolynomial ({a : Row // a ≠ x} × ℕ) R :=
      (-1) ^ (h + j.val) *
        Matrix.det (Matrix.of fun i t => X ((T i), (j.succAbove t).val))
    have expansion :
        rowExpansion x (prefixMinor R (borderedRows (b := 1) x T)) =
          ∑ j : Fin (h + 1), monomial (Finsupp.single j.val 1) (cofactor j) := by
      rw [prefixMinor, Matrix.det_succ_row _ (Fin.last h), map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [cofactor, borderedRows, rowExpansion, (T _).prop, monomial_eq, mul_comm, mul_left_comm,
        mul_assoc, Matrix.det_apply']
    have last : cofactor (Fin.last h) = prefixMinor R T := by simp [cofactor, prefixMinor]
    rw [expansion, ← last]
    exact last_coefficient cofactor

private theorem hasLeadingTerm_prod {F : J → MvPolynomial ℕ R} {δ : J → ℕ →₀ ℕ} {g : J → R}
    (t : Finset J) (h : ∀ j, HasLeadingTerm (F j) (δ j) (g j)) :
    HasLeadingTerm (∏ j ∈ t, F j) (∑ j ∈ t, δ j) (∏ j ∈ t, g j) := by
  induction t using Finset.cons_induction with
  | empty => simpa using hasLeadingTerm_monomial 0 (1 : R)
  | cons j t hj ih =>
    simpa only [Finset.prod_cons, Finset.sum_cons] using hasLeadingTerm_mul (h j) ih

/-- The leading exponent of the full minor product is the sum contributed
by the appended boxes. Its coefficient is the whole shorter product. -/
theorem bordered_prefix_minor_product [Fintype J] [DecidableEq Row] (x : Row)
    {h b : J → ℕ} (T : ∀ j, Fin (h j) → {a : Row // a ≠ x}) (hb : ∀ j, b j ≤ 1) :
    HasLeadingTerm
      (rowExpansion x (∏ j : J, prefixMinor R (borderedRows (b := b j) x (T j))))
      (∑ j : J, Finsupp.single (h j) (b j))
      (∏ j : J, prefixMinor R (T j)) := by
  rw [map_prod]
  exact hasLeadingTerm_prod Finset.univ (fun j => bordered_prefix_minor x (T j) (hb j))

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingLeadingTerm
