import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum

/-!
# Bounds for Gaussian rational sums with geometric decay

A termwise radius of `1/(D*8^i)` bounds the finite sum by
`8*(8^N-1)/(7*D*8^N)` at every truncation. The proof uses the literal
Gaussian sum and a quantifier-free induction on the cutoff.
-/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.Analysis.GaussianGeometricSumBounds

open_ipra
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianCoefficientNameBounds (bounded_radius_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def decay (f : PTm 2) (i x D : PTm n) : Fm PTm n :=
  bounded (inst2 f i x) one (D * pw (num 8) i)

ipra_subst decay [subst_bounded, subst_inst2]

private def prefixBound (f : PTm 2) (N x D : PTm n) : Fm PTm n :=
  bounded (sum f N x) (num 8 * pred (pw (num 8) N)) (num 7 * D * pw (num 8) N)

ipra_subst prefixBound [subst_bounded, GaussianRationalFiniteSum.subst_sum]

private theorem seven_positive : Γ ⊢[PRAAx] le one (num 7) :=
  le_of_eq_add (d := num 6) (by ipra_ring)

private theorem eight_positive : Γ ⊢[PRAAx] le one (num 8) :=
  le_of_eq_add (d := num 7) (by ipra_ring)

private theorem denominator_positive (D N : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (num 7 * D * pw (num 8) N) :=
  positive_product _ _ (positive_product _ _ seven_positive hD)
    (GaussianFactorBudget.power_positive _ _ eight_positive)

private theorem prefix_zero (f : PTm 2) (x D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] prefixBound f zero x D := by
  unfold prefixBound
  apply bound_congr (GaussianRationalFiniteSum.sum_zero f x).eqSymm (.eqRefl _) (.eqRefl _)
  apply (GaussianRationalMetric.bounded_iff qzero ComplexLogarithmRemainder.zeroCode one _ _
    (le_refl _) (denominator_positive D zero hD)
    (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl _))).iffMpr
  exact le_congr ((congrMul (.eqRefl _) ComplexLogarithmRemainder.normSq_zero).eqTrans
    (mul_zero _)).eqSymm (.eqRefl _) (zero_le _)

private theorem prefix_step (f : PTm 2) (N x D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hterm : Γ ⊢[PRAAx] decay f N x D) (ih : Γ ⊢[PRAAx] prefixBound f N x D) :
    Γ ⊢[PRAAx] prefixBound f (succ N) x D := by
  let E := pw (num 8) N
  let En := pw (num 8) (succ N)
  have hE : Γ ⊢[PRAAx] le one E := GaussianFactorBudget.power_positive _ _ eight_positive
  have den := denominator_positive D N hD
  have denNext := denominator_positive D (succ N) hD
  have scale : Γ ⊢[PRAAx] one*(num 7*D*E) ≐ num 7*(D*E) := by ipra_ring
  have hEntry : Γ ⊢[PRAAx] bounded (inst2 f N x) (num 7) (num 7 * D * E) :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD hE) den
      (le_congr scale.eqSymm (.eqRefl _) (le_refl _)) hterm
  have hs := bounded_sum_same _ _ _ _ _ den ih hEntry
  have hPred : Γ ⊢[PRAAx] pred En ≐ num 8 * pred E + num 7 := by
    have e : Γ ⊢[PRAAx] En ≐ E * num 8 := pw_succ _ _
    have old : Γ ⊢[PRAAx] E ≐ succ (pred E) := RationalIntegerNormalization.positive_form hE
    apply (congrPred (e.eqTrans ((congrMul old (.eqRefl _)).eqTrans
      (show Γ ⊢[PRAAx] succ (pred E)*num 8 ≐ succ (num 8*pred E+num 7) by ipra_ring)))).eqTrans
    exact pred_succ _
  unfold prefixBound
  refine bound_congr (GaussianRationalFiniteSum.sum_succ f N x).eqSymm (.eqRefl _) (.eqRefl _) ?_
  apply bounded_radius_mono _ (num 8 * pred E + num 7) (num 7 * D * E)
    (num 8 * pred En) (num 7 * D * En) den denNext ?_ hs
  have eq : Γ ⊢[PRAAx] En ≐ E * num 8 := pw_succ _ _
  have scaleNext := (congrMul (.eqRefl _) (congrMul (.eqRefl _) eq)).eqTrans
    ((show Γ ⊢[PRAAx] (num 8*pred E+num 7)*(num 7*D*(E*num 8)) ≐
      (num 8*(num 8*pred E+num 7))*(num 7*D*E) by ipra_ring).eqTrans
      (congrMul (congrMul (.eqRefl _) hPred.eqSymm) (.eqRefl _)))
  exact le_congr scaleNext.eqSymm (.eqRefl _) (le_refl _)

/-- The finite geometric bound for an arbitrary Gaussian rational fold. -/
theorem partial_sum_bound (f : PTm 2) (N x D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] .all (decay f (var 0) (Syn.shift x) (Syn.shift D))) :
    Γ ⊢[PRAAx] bounded (sum f N x) (num 8 * pred (pw (num 8) N)) (num 7 * D * pw (num 8) N) := by
  have hD' : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift D) := by
    simpa only [Fm.shift, subst_le, one, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, Syn.shift] using hD.shift
  have h' : Γ.map Fm.shift ⊢[PRAAx] .all
      (decay f (var 0) (Syn.shift (Syn.shift x)) (Syn.shift (Syn.shift D))) := by
    have shifted := h.shift
    rw [Fm.shift, Fm.subst_all, subst_decay, Syn.subst_var, Syn.up_zero,
      subst_up_shift', subst_up_shift'] at shifted
    exact shifted
  have law : Γ ⊢[PRAAx] .all (prefixBound f (var 0) (Syn.shift x) (Syn.shift D)) := by
    ipra_qfind (le_QF _ _) [subst_prefixBound]
    · exact prefix_zero f x D hD
    · have entry : (prefixBound f (var 0) (Syn.shift x) (Syn.shift D) :: Γ.map Fm.shift) ⊢[PRAAx] decay f (var 0) (Syn.shift x) (Syn.shift D) := by
        ipra_simpa_inst [subst_decay] using (h'.wk).allE (var 0)
      exact prefix_step f _ _ _ hD'.wk entry Prf.hyp0
  change Γ ⊢[PRAAx] prefixBound f N x D
  ipra_simpa_inst [subst_prefixBound] using law.allE N

/-- A uniform bound valid even for a zero-length truncation. -/
theorem sum_bound (f : PTm 2) (N x D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] .all (decay f (var 0) (Syn.shift x) (Syn.shift D))) :
    Γ ⊢[PRAAx] bounded (sum f N x) (num 8) (num 7 * D) := by
  let E := pw (num 8) N
  have hp : Γ ⊢[PRAAx] le one E := GaussianFactorBudget.power_positive _ _ eight_positive
  have hl : Γ ⊢[PRAAx] le (pred E) E := le_congr (.eqRefl _)
    (RationalIntegerNormalization.positive_form hp).eqSymm (le_succ_self _)
  apply bounded_radius_mono _ _ _ _ _ (denominator_positive D N hD)
    (positive_product _ _ seven_positive hD) ?_ (partial_sum_bound f N x D hD h)
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_right (num 8 * (num 7 * D)) hl)

end LeanProofs.IPRA.Analysis.GaussianGeometricSumBounds
