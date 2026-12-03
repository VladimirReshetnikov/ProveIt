import IPRADerivations.Analysis.Polynomials.Horner.Perturbation.GaussianRationalHornerLipschitz
import IPRADerivations.Analysis.Logarithm.FiniteSeries.Composition.GaussianFiniteLogarithmCompositionTail
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialDilation

/-!
# Finite Horner bounds with a uniform coefficient cap

On the disk of radius p/(p+1), coefficients of radius at most A give
a Horner prefix of radius at most A(p+1), independently of its length.
Dilation and the exact high-part identity retain the geometric tail.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianContractiveHornerTail

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianEuclideanResidualRadius (coefficientBounds coefficient_at subst_coefficientBounds)
open GaussianRationalHorner (horner evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product bounded_power bound_congr)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianFiniteLogarithmCompositionTail (highPart tail_identity)
open GaussianRationalPowerExpansion (partialSum)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation expansion_entries)
open GaussianRationalSyntheticDivision (qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prefix_step (C w A p k : PTm n)
    (hC : Γ ⊢[PRAAx] coefficientBounds C A) (hw : Γ ⊢[PRAAx] bounded w p (succ p))
    (hk : Γ ⊢[PRAAx] lt k (length C))
    (ih : Γ ⊢[PRAAx] bounded (horner C w k) (A*succ p) one) :
    Γ ⊢[PRAAx] bounded (horner C w (succ k)) (A*succ p) one := by
  have hp : Γ ⊢[PRAAx] le one (succ p) := Common.one_le_succ p
  have prod := bounded_product _ _ _ _ _ _ (le_refl one) hp ih hw
  have cost : Γ ⊢[PRAAx] bounded (qmul (horner C w k) w) (A*p) one :=
    bounded_radius_mono _ _ _ _ _ (le_congr (.eqRefl _) (one_mul _).eqSymm hp) (le_refl one)
      (le_of_eq_add (d := zero) (by ipra_ring)) prod
  exact bound_congr (GaussianRationalHorner.horner_succ C w k).eqSymm
    (by ipra_ring) (.eqRefl _) (bounded_sum_one cost (coefficient_at C A k hC hk))

theorem prefix_bound (C w A p k : PTm n)
    (hC : Γ ⊢[PRAAx] coefficientBounds C A) (hw : Γ ⊢[PRAAx] bounded w p (succ p))
    (hk : Γ ⊢[PRAAx] le k (length C)) : Γ ⊢[PRAAx] bounded (horner C w k) (A*succ p) one := by
  let sh (x : PTm n) := Syn.shift x
  let invariant := bounded (horner (sh C) (sh w) (var 0)) (sh A*succ (sh p)) one
  have hc : Γ.map Fm.shift ⊢[PRAAx] coefficientBounds (sh C) (sh A) := by
    simpa only [sh,Syn.shift,Fm.shift,subst_coefficientBounds] using hC.shift
  have hws : Γ.map Fm.shift ⊢[PRAAx] bounded (sh w) (sh p) (succ (sh p)) := by
    simpa only [sh,Syn.shift,Fm.shift,GaussianRationalMetric.subst_bounded,
      ConciseIPRA.PTm.subst_succ] using hw.shift
  have out : Γ ⊢[PRAAx] invariant.subst (Syn.inst k) := by
    refine qfIndAtMost hk (le_QF _ _) ?_ ?_
    · simpa only [invariant,sh,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,
        GaussianRationalMetric.subst_bounded,GaussianRationalHorner.subst_horner,
        ConciseIPRA.PTm.subst_succ,PTm.subst_mul,one,ConciseIPRA.PTm.subst_zero] using
        bound_congr (GaussianRationalHorner.horner_zero C w).eqSymm (.eqRefl _) (.eqRefl _)
          (GaussianMonicResidualRadius.zero_bounded (A*succ p) one (le_refl one))
    · simp [invariant,sh,one,show Syn.shift (length C) = length (Syn.shift C) by simp [Syn.shift]]
      exact .impI (prefix_step _ _ _ _ _ hc.wk.wk hws.wk.wk Prf.hyp0 Prf.hyp1)
  simpa [invariant,sh,one] using out

/-- The only input on the scaled coefficients is a common pointwise cap. -/
theorem finite_tail (C N d t w A p : PTm n)
    (hLen : Γ ⊢[PRAAx] length C ≐ succ N) (hd : Γ ⊢[PRAAx] le d N)
    (hC : Γ ⊢[PRAAx] coefficientBounds (dilated C N t) A)
    (hw : Γ ⊢[PRAAx] bounded w p (succ p)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C (qmul t w)) (partialSum C N (qmul t w) (succ d))
      (A*succ p*pw p (succ d)) (pw (succ p) (succ d)) := by
  let Q := dilated C N t
  let j := monus N d
  have hQ := dilated_length (Γ := Γ) C N t
  have hj : Γ ⊢[PRAAx] le j (length Q) :=
    le_trans (Common.monus_le_self N d) (le_congr (.eqRefl _) hQ.eqSymm (le_succ_self N))
  have hp : Γ ⊢[PRAAx] le one (succ p) := Common.one_le_succ p
  have hpower := bounded_power w p (succ p) (succ d) hp hw
  have prod := bounded_product _ _ _ _ _ _ (le_refl one)
    (GaussianFactorBudget.power_positive _ _ hp) (prefix_bound Q w A p j hC hw hj) hpower
  have htail : Γ ⊢[PRAAx] distanceBounded (evaluate Q w) (partialSum Q N w (succ d))
      (A*succ p*pw p (succ d)) (pw (succ p) (succ d)) :=
    bound_congr (tail_identity Q N d w hQ hd).eqSymm (.eqRefl _) (one_mul _) prod
  have hlow : Γ ⊢[PRAAx] partialSum Q N w (succ d) ≐ partialSum C N (qmul t w) (succ d) :=
    GaussianRationalSumSegments.prefix_entries_congr _ _ (succ N) (succ d)
      (expansion_entries C N t w)
      (le_congr (succ_eq_add_one _).eqSymm (succ_eq_add_one _).eqSymm (add_le_add_right one hd))
  exact GaussianRationalDistanceOrder.distance_congr (dilation_evaluation C N t w hLen) hlow
    (.eqRefl _) (.eqRefl _) htail

end LeanProofs.IPRA.Analysis.GaussianContractiveHornerTail
