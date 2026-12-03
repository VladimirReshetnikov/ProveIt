import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite polynomial cutoffs for normalized jet coefficients

Below a fixed total degree, multiplication and powers may use finite
polynomial inputs. Substituting a series with zero constant term uses
only the finite prefix of the substituted series and the finite prefixes
of the arguments. These statements apply over the actual local coefficient
ring and commute with the coefficient ring maps used to take residues.
-/

namespace New.FiniteJetCoefficientCut

open scoped BigOperators

noncomputable section

variable {R ι σ : Type*} [CommRing R]

/-- Below the degree cutoff, the finite polynomial evaluates to the same
coefficients as the original multivariate substitution. -/
theorem coeff_mvsubst_aeval_of_lt [Finite ι] [Finite σ]
    (f : MvPowerSeries ι R) (a : ι → MvPowerSeries σ R)
    (ha : ∀ i, (a i).constantCoeff = 0) (B : ℕ) (d : σ →₀ ℕ) (hd : d.degree < B) :
    (MvPolynomial.aeval (fun i => (a i).truncTotal B) (f.truncTotal B)).coeff d =
      MvPowerSeries.coeff d (f.subst a) := by
  have hsub := MvPowerSeries.truncTotal_subst (f := f) (k := B) ha
  have eq := congrArg (fun p : MvPolynomial σ R => p.coeff d) hsub
  rw [MvPowerSeries.coeff_truncTotal _ hd, MvPowerSeries.coeff_truncTotal _ hd,
    MvPowerSeries.subst_coe] at eq
  have hc : ((MvPolynomial.aeval (fun i => (a i).truncTotal B) (f.truncTotal B) :
      MvPolynomial σ R) : MvPowerSeries σ R) =
      MvPolynomial.aeval (fun i => ((a i).truncTotal B : MvPowerSeries σ R)) (f.truncTotal B) := by
    simpa [MvPolynomial.coeToMvPowerSeries.algHom_apply] using
      MvPolynomial.comp_aeval_apply (f := fun i => (a i).truncTotal B)
        (MvPolynomial.coeToMvPowerSeries.algHom R) (f.truncTotal B)
  rw [← MvPolynomial.coeff_coe, hc]
  exact eq.symm

/-- A univariate series substituted at a zero-constant polynomial needs
only its finite prefix for any coefficient of total degree below the
given cutoff. -/
theorem coeff_power_subst_aeval_of_lt
    (f : PowerSeries R) (a : MvPolynomial σ R)
    (ha : (a : MvPowerSeries σ R).constantCoeff = 0) (B : ℕ) (d : σ →₀ ℕ) (hd : d.degree < B) :
    (Polynomial.aeval a (f.trunc B)).coeff d =
      MvPowerSeries.coeff d (f.subst (a : MvPowerSeries σ R)) := by
  have hs : PowerSeries.HasSubst (a : MvPowerSeries σ R) := .of_constantCoeff_zero ha
  have hcoe : ((Polynomial.aeval a (f.trunc B) : MvPolynomial σ R) : MvPowerSeries σ R) =
      PowerSeries.subst (a : MvPowerSeries σ R) ((f.trunc B : Polynomial R) : PowerSeries R) := by
    rw [PowerSeries.subst_coe hs]
    symm
    simpa [MvPolynomial.coeToMvPowerSeries.algHom_apply] using
      Polynomial.aeval_algHom_apply (MvPolynomial.coeToMvPowerSeries.algHom R) a (f.trunc B)
  rw [← MvPolynomial.coeff_coe, hcoe, PowerSeries.coeff_subst hs, PowerSeries.coeff_subst hs]
  apply finsum_congr
  intro n
  by_cases hn : n < B
  · rw [PowerSeries.coeff_coe_trunc_of_lt hn]
  · have hz : MvPowerSeries.coeff d ((a : MvPowerSeries σ R) ^ n) = 0 :=
      MvPowerSeries.coeff_of_lt_order
        ((Nat.cast_lt.mpr (hd.trans_le (Nat.le_of_not_gt hn))).trans_le
          (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero n ha))
    simp [hz]

/-- A finite polynomial agrees with a power series at all degrees below the cutoff. -/
def AgreesBelow (B : ℕ) (F : MvPowerSeries σ R) (p : MvPolynomial σ R) : Prop :=
  ∀ d : σ →₀ ℕ, d.degree < B → p.coeff d = F.coeff d

/-- The coefficient cutoff is preserved by the actual convolution. -/
theorem AgreesBelow.mul {B : ℕ} {F G : MvPowerSeries σ R} {p q : MvPolynomial σ R}
    (hF : AgreesBelow B F p) (hG : AgreesBelow B G q) : AgreesBelow B (F*G) (p*q) := by
  classical
  intro d hd
  rw [MvPolynomial.coeff_mul, MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have eq := Finset.mem_antidiagonal.mp ha
  have deg : a.1.degree + a.2.degree = d.degree := by
    rw [← map_add Finsupp.degree, eq]
  rw [hF _ (by omega), hG _ (by omega)]

theorem AgreesBelow.pow {B : ℕ} {F : MvPowerSeries σ R} {p : MvPolynomial σ R}
    (hF : AgreesBelow B F p) (N : ℕ) : AgreesBelow B (F^N) (p^N) := by
  classical
  induction N with
  | zero => intro d _; simp [MvPolynomial.coeff_one, MvPowerSeries.coeff_one, eq_comm]
  | succ N ih => simpa only [pow_succ] using ih.mul hF

theorem AgreesBelow.prod {α : Type*} {B : ℕ} (s : Finset α)
    (F : α → MvPowerSeries σ R) (p : α → MvPolynomial σ R)
    (hF : ∀ i ∈ s, AgreesBelow B (F i) (p i)) :
    AgreesBelow B (∏ i ∈ s, F i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d _; simp [MvPolynomial.coeff_one, MvPowerSeries.coeff_one, eq_comm]
  | insert i s hnot ih =>
    have tail := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
    have root := hF i (Finset.mem_insert_self i s)
    simpa only [Finset.prod_insert hnot] using root.mul tail

/-- Coefficient restriction commutes with the ring map used for computing
residues of the integral inputs. -/
theorem AgreesBelow.map {S : Type*} [CommRing S] (φ : R →+* S)
    {B : ℕ} {F : MvPowerSeries σ R} {p : MvPolynomial σ R} (h : AgreesBelow B F p) :
    AgreesBelow B (F.map φ) (p.map φ) := by
  intro d hd
  rw [MvPolynomial.coeff_map, MvPowerSeries.coeff_map, h d hd]

/-- Store the total-degree cutoff in the base-`B` box of coordinate exponents. -/
def degreeCutEmbedding (B : ℕ) : {d : σ →₀ ℕ // d.degree < B} ↪ (σ → Fin B) where
  toFun d i := ⟨d.val i, (Finsupp.le_degree i d.val).trans_lt d.property⟩
  inj' := by
    intro a b h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)

theorem degreeCutFinite [Finite σ] (B : ℕ) : Finite {d : σ →₀ ℕ // d.degree < B} :=
  Finite.of_injective (degreeCutEmbedding B) (degreeCutEmbedding B).injective

/-- The coordinate box bounds the number of potentially live input slots. -/
theorem degree_cut_coefficient_count [Fintype σ] (B : ℕ) :
    Nat.card {d : σ →₀ ℕ // d.degree < B} ≤ B ^ Fintype.card σ := by
  classical
  calc
    _ ≤ Nat.card (σ → Fin B) :=
      Nat.card_le_card_of_injective (degreeCutEmbedding B) (degreeCutEmbedding B).injective
    _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

end

end New.FiniteJetCoefficientCut
