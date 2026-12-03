import IPRADerivations.Analysis.Exponential.Estimates.GaussianRationalExponentialTail
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference

/-! # The factorial remainder at a rational radius -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianExponentialRationalRadiusTail

open_ipra
open GaussianRationalExponentialTail (tail tail_zero tail_succ scalarPrefix prefix_difference)
open GaussianRationalPolynomialExponential (inverseFactorial factorial_positive)
open GaussianRationalReciprocal (power bounded_power bounded_product bound_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorialRatio (A B N i : PTm n) : Fm PTm n :=
  le (pw (two*A) i*fact N) (pw B i*fact (N+i))

ipra_subst factorialRatio [fact]

private theorem factorial_succ (N i : PTm n) : Γ ⊢[PRAAx]
    fact (N+succ i) ≐ fact (N+i)*succ (N+i) :=
  (congrAp2 factF (add_succ N i) (.eqRefl zero)).eqTrans (fact_succ (N+i) zero)

private theorem ratio_step (A B N i : PTm n) (h : Γ ⊢[PRAAx] le (two*A) (B*succ N))
    (ih : Γ ⊢[PRAAx] factorialRatio A B N i) : Γ ⊢[PRAAx] factorialRatio A B N (succ i) := by
  have rise : Γ ⊢[PRAAx] le (succ N) (succ (N+i)) :=
    le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] succ N+i ≐ succ (N+i))) (le_add_right _ _)
  have next := le_trans h (mul_le_mul_left B rise)
  have all := Common.mul_le_mul ih next
  unfold factorialRatio at ih ⊢
  refine le_congr ?_ ?_ all
  · have e := natEq (pw_succ (Γ := Γ) (two*A) i)
    apply deriveNat; ipra_simps; rw [e]; ring
  · have e := natEq (pw_succ (Γ := Γ) B i)
    have f := natEq (factorial_succ (Γ := Γ) N i)
    apply deriveNat; ipra_simps; rw [e,f]; ring

/-- Factorial growth pays one binary digit at every later term when the
first omitted factorial factor is at least twice the rational radius. -/
theorem factorial_ratio (A B N i : PTm n) (h : Γ ⊢[PRAAx] le (two*A) (B*succ N)) :
    Γ ⊢[PRAAx] factorialRatio A B N i := by
  have hs : Γ.map Fm.shift ⊢[PRAAx] le (two*Syn.shift A) (Syn.shift B*succ (Syn.shift N)) := by
    simpa [Fm.shift,Syn.shift,two] using h.shift
  have all : Γ ⊢[PRAAx] .all (factorialRatio (Syn.shift A) (Syn.shift B) (Syn.shift N) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_factorialRatio]
    · unfold factorialRatio
      refine le_congr ((congrMul (pw_zero _) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
        ((congrMul (pw_zero _) (congrAp2 factF (add_zero N) (.eqRefl zero))).eqTrans (one_mul _)).eqSymm
        (le_refl _)
    · exact ratio_step _ _ _ _ hs.wk Prf.hyp0
  ipra_simpa_inst [subst_factorialRatio] using all.allE i

private theorem shifted_term (q A B N i : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] bounded q A B) (h : Γ ⊢[PRAAx] le (two*A) (B*succ N)) :
    Γ ⊢[PRAAx] bounded (qmul (inverseFactorial (N+i)) (power q (N+i)))
      (pw A N) (pw B N*fact N*pw two i) := by
  have inv : Γ ⊢[PRAAx] bounded (inverseFactorial (N+i)) one (fact (N+i)) :=
    GaussianCoefficientNormEntries.l1_to_euclidean _ _ _ (factorial_positive _)
      (RationalArgmin.rationalLE_congr (GaussianFiniteExponentialWeightedNorm.inverse_factorial_norm _).eqSymm
        (.eqRefl _) (RationalArgmin.reflexive _))
  have raw := bounded_product _ _ _ _ _ _ (factorial_positive _) (pw_one_le hB (N+i)) inv
    (bounded_power q A B (N+i) hB hq)
  have pos := positive_product _ _ (pw_one_le hB N) (factorial_positive N)
  refine bounded_radius_mono _ _ _ _ _ (positive_product _ _ (factorial_positive _) (pw_one_le hB (N+i)))
    (positive_product _ _ pos (pw_one_le (le_succ_self one) i)) ?_ raw
  have f := factorial_ratio A B N i h
  unfold factorialRatio at f
  refine le_congr ?_ ?_ (mul_le_mul_right (pw A N*pw B N) f)
  · have e := natEq (pw_mul_bases (Γ := Γ) two A i)
    have a := natEq (pw_add (Γ := Γ) A N i)
    apply deriveNat; ipra_simps; rw [e,a]; ring
  · have b := natEq (pw_add (Γ := Γ) B N i)
    apply deriveNat; ipra_simps; rw [b]; ring

private def finiteLaw (q A B N k : PTm n) : Fm PTm n :=
  bounded (tail q N k) (two*pw A N*pred (pw two k)) (pw B N*fact N*pw two k)

ipra_subst finiteLaw [GaussianRationalExponentialTail.subst_tail,fact]

private theorem finite_step (q A B N k : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] bounded q A B) (h : Γ ⊢[PRAAx] le (two*A) (B*succ N))
    (ih : Γ ⊢[PRAAx] finiteLaw q A B N k) : Γ ⊢[PRAAx] finiteLaw q A B N (succ k) := by
  let E := pw two k
  let F := pw two (succ k)
  let P := pw A N
  let D := pw B N*fact N
  have hE : Γ ⊢[PRAAx] le one E := pw_one_le (le_succ_self one) k
  have hF : Γ ⊢[PRAAx] le one F := pw_one_le (le_succ_self one) (succ k)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (pw_one_le hB N) (factorial_positive N)
  have den := positive_product _ _ hD hE
  have next := positive_product _ _ hD hF
  have sum := bounded_sum_same _ _ _ _ _ den ih (shifted_term q A B N k hB hq h)
  have e : Γ ⊢[PRAAx] F ≐ E*two := pw_succ two k
  have predF : Γ ⊢[PRAAx] pred F ≐ two*pred E+one :=
    (congrPred (e.eqTrans ((congrMul (Common.pos_of_one_le hE) (.eqRefl _)).eqTrans
      (by ipra_ring : Γ ⊢[PRAAx] succ (pred E)*two ≐ succ (two*pred E+one))))).eqTrans (pred_succ _)
  refine bound_congr (tail_succ q N k).eqSymm (.eqRefl _) (.eqRefl _) ?_
  refine bounded_radius_mono _ (two*P*pred E+P) (D*E) (two*P*pred F) (D*F) den next ?_ sum
  have ef := natEq e
  have pf := natEq predF
  apply le_of_eq_add (d := zero)
  apply deriveNat; ipra_simps; rw [ef,pf]; ring

/-- The rational bound applies to the actual exponential tail at arbitrary
later cutoffs. The first omitted term pays at most a factor two. -/
theorem tail_bound (q A B N k : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] bounded q A B) (h : Γ ⊢[PRAAx] le (two*A) (B*succ N)) :
    Γ ⊢[PRAAx] bounded (tail q N k) (two*pw A N) (pw B N*fact N) := by
  have hs : Γ.map Fm.shift ⊢[PRAAx] le (two*Syn.shift A) (Syn.shift B*succ (Syn.shift N)) := by
    simpa [Fm.shift,Syn.shift,two] using h.shift
  have bs : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift B) := by simpa [Fm.shift,Syn.shift] using hB.shift
  have qs : Γ.map Fm.shift ⊢[PRAAx] bounded (Syn.shift q) (Syn.shift A) (Syn.shift B) := by
    simpa [Fm.shift,Syn.shift] using hq.shift
  have hD := positive_product _ _ (pw_one_le hB N) (factorial_positive N)
  have all : Γ ⊢[PRAAx] .all (finiteLaw (Syn.shift q) (Syn.shift A) (Syn.shift B) (Syn.shift N) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_finiteLaw]
    · unfold finiteLaw
      have den := positive_product _ _ hD (pw_one_le (le_succ_self one) zero)
      have e : Γ ⊢[PRAAx] two*pw A N*pred (pw two zero) ≐ zero :=
        (congrMul (.eqRefl _) ((congrPred (pw_zero two)).eqTrans (pred_succ zero))).eqTrans (mul_zero _)
      exact bound_congr (tail_zero q N).eqSymm e.eqSymm (.eqRefl _)
        (GaussianMonicResidualRadius.zero_bounded zero _ den)
    · exact finite_step _ _ _ _ _ bs.wk qs.wk hs.wk Prf.hyp0
  have raw : Γ ⊢[PRAAx] finiteLaw q A B N k := by
    ipra_simpa_inst [subst_finiteLaw] using all.allE k
  have hE : Γ ⊢[PRAAx] le one (pw two k) := pw_one_le (le_succ_self one) k
  have den := positive_product _ _ hD hE
  have smaller : Γ ⊢[PRAAx] le (pred (pw two k)) (pw two k) :=
    le_congr (.eqRefl _) (Common.pos_of_one_le hE).eqSymm (le_succ_self _)
  apply bounded_radius_mono _ _ _ _ _ den hD ?_ raw
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_left (two*pw A N*(pw B N*fact N)) smaller)

/-- A cut after the first N terms of the original exponential series has
this rational remainder, uniformly at every later original cutoff. -/
theorem finite_remainder (q A B N k : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] bounded q A B) (h : Γ ⊢[PRAAx] le (two*A) (B*succ N)) : Γ ⊢[PRAAx]
    distanceBounded (scalarPrefix q (N+k)) (scalarPrefix q N) (two*pw A N) (pw B N*fact N) :=
  bound_congr (prefix_difference q N k).eqSymm (.eqRefl _) (.eqRefl _) (tail_bound q A B N k hB hq h)

/-- Advancing an admissible starting cut by j supplies j additional bits.
The radius continues to use only the powers and factorial of the starting cut. -/
theorem finite_remainder_after (q A B N j k : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] bounded q A B) (h : Γ ⊢[PRAAx] le (two*A) (B*succ N)) : Γ ⊢[PRAAx]
    distanceBounded (scalarPrefix q ((N+j)+k)) (scalarPrefix q (N+j))
      (two*pw A N) (pw B N*fact N*pw two j) := by
  have rise : Γ ⊢[PRAAx] le (succ N) (succ (N+j)) :=
    le_congr (.eqRefl _) (by ipra_ring) (le_add_right (succ N) j)
  have later := finite_remainder q A B (N+j) k hB hq (le_trans h (mul_le_mul_left B rise))
  have hD := positive_product _ _ (pw_one_le hB N) (factorial_positive N)
  refine GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _
    (positive_product _ _ (pw_one_le hB (N+j)) (factorial_positive (N+j)))
    (positive_product _ _ hD (pw_one_le (le_succ_self one) j)) ?_ later
  have f := factorial_ratio A B N j h
  unfold factorialRatio at f
  refine le_congr ?_ ?_ (mul_le_mul_right (two*pw A N*pw B N) f)
  · have e := natEq (pw_mul_bases (Γ := Γ) two A j)
    have a := natEq (pw_add (Γ := Γ) A N j)
    apply deriveNat; ipra_simps; rw [e,a]; ring
  · have b := natEq (pw_add (Γ := Γ) B N j)
    apply deriveNat; ipra_simps; rw [b]; ring

/-- A dyadic budget for the starting-tail magnitude pays its reserve c
once. At cut N+c+p the residual is at most 2^-p. -/
theorem dyadic_remainder_after (q A B N c p k : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] bounded q A B) (h : Γ ⊢[PRAAx] le (two*A) (B*succ N))
    (hcap : Γ ⊢[PRAAx] le (two*pw A N) (pw two c*(pw B N*fact N))) : Γ ⊢[PRAAx]
    distanceBounded (scalarPrefix q ((N+(c+p))+k)) (scalarPrefix q (N+(c+p))) one (pw two p) := by
  have hD := positive_product _ _ (pw_one_le hB N) (factorial_positive N)
  have oneTwo : Γ ⊢[PRAAx] le one two := le_succ_self one
  refine GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _
    (positive_product _ _ hD (pw_one_le oneTwo (c+p))) (pw_one_le oneTwo p) ?_
    (finite_remainder_after q A B N (c+p) k hB hq h)
  refine le_congr (.eqRefl _) ?_ (mul_le_mul_right (pw two p) hcap)
  have e := natEq (pw_add (Γ := Γ) two c p)
  apply deriveNat; ipra_simps; rw [e]; ring

end LeanProofs.IPRA.Analysis.GaussianExponentialRationalRadiusTail
