import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianEulerCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianEulerCorrectionUnitSamples
import IPRADerivations.Analysis.Names.FiniteOperations.Products.GaussianNamedFiniteProduct

/-!
# Distance between two sampled Euler corrections

The same target mask is applied to both tables. A uniform error for
its rational factors propagates through the original finite folds.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianEulerCorrection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianNamedFiniteProduct (sample body rowBoundsAt rowDistance sample_distance_at_radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def row (p x : PTm n) : PTm n :=
  factor (fstT x) p (entry (sndT x) p)

ipra_subst row

private def rowF : PR 3 := PTm.toPR (row (var 1) (var 2))

private theorem row_at (s p Q Z : PTm n) :
    Γ ⊢[PRAAx] ap3 rowF s p (pairT Q Z) ≐ factor Q p (entry Z p) := by
  have read : Γ ⊢[PRAAx] ap3 rowF s p (pairT Q Z) ≐ row p (pairT Q Z) := by
    simpa only [rowF,ap3,subst_row,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
      toPR_eq (Γ := Γ) (row (var 1) (var 2) : PTm 3) ![s,p,pairT Q Z]
  apply read.eqTrans
  ipra_congr (factor (var 0) (var 1) (entry (var 2) (var 1)) : PTm 3)
    with [fst_pair Q Z,.eqRefl p,snd_pair Q Z] using [row,subst_factor,subst_entry]

private theorem sample_eq_correction (Q Z : PTm n) :
    Γ ⊢[PRAAx] sample rowF zero (succ Q) (pairT Q Z) ≐ correction Q Z := by
  unfold sample GaussianRationalRectangularProduct.row correction
  refine product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let sh (x : PTm n) := Syn.shift x
  let p : PTm (n+1) := var 0
  let Δ := lt p (Syn.shift (succ Q)) :: Γ.map Fm.shift
  have atRow := GaussianRationalRectangularProduct.row_at (Γ := Δ) (body rowF) zero p (pairT (sh Q) (sh Z))
  have read : Δ ⊢[PRAAx] inst3 (body rowF) zero p (pairT (sh Q) (sh Z)) ≐ factor (sh Q) p (entry (sh Z) p) := by
    simpa only [body,inst3,subst_ap3,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
      using row_at (Γ := Δ) zero p (sh Q) (sh Z)
  have rhs := factor_at (Γ := Δ) (sh Q) (sh Z) p
  simpa only [Δ,p,sh,Syn.shift,subst_pairT,ConciseIPRA.PTm.subst_zero] using
    atRow.eqTrans (read.eqTrans rhs.eqSymm)

/-- Every slot of the original masked fold has a common radius and
pairwise error. -/
def factorBounds (Q Z R : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift (succ Q)) ⟶
    bounded (factor (Syn.shift Q) (var 0) (entry (Syn.shift Z) (var 0))) (Syn.shift R) one)

def factorDistances (Q X Y A D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift (succ Q)) ⟶
    distanceBounded (factor (Syn.shift Q) (var 0) (entry (Syn.shift X) (var 0)))
      (factor (Syn.shift Q) (var 0) (entry (Syn.shift Y) (var 0))) (Syn.shift A) (Syn.shift D))
ipra_subst factorBounds [Syn.subst_shift,Syn.shift_subst,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
ipra_subst factorDistances [Syn.subst_shift,Syn.shift_subst]

private theorem row_bounds (Q Z R : PTm n) (h : Γ ⊢[PRAAx] factorBounds Q Z R) :
    Γ ⊢[PRAAx] rowBoundsAt rowF zero (succ Q) R (pairT Q Z) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift (succ Q)) :: Γ.map Fm.shift
  have e := row_at (Γ := Δ) zero (var 0) (Syn.shift Q) (Syn.shift Z)
  simpa only [Δ,Syn.shift,subst_pairT,ConciseIPRA.PTm.subst_zero] using
    GaussianRationalReciprocal.bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) (.impE h.allOpen.wk Prf.hyp0)

private theorem row_distances (Q X Y A D : PTm n) (h : Γ ⊢[PRAAx] factorDistances Q X Y A D) :
    Γ ⊢[PRAAx] rowDistance rowF rowF zero zero (succ Q) A D (pairT Q X) (pairT Q Y) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift (succ Q)) :: Γ.map Fm.shift
  have eX := row_at (Γ := Δ) zero (var 0) (Syn.shift Q) (Syn.shift X)
  have eY := row_at (Γ := Δ) zero (var 0) (Syn.shift Q) (Syn.shift Y)
  simpa only [Δ,Syn.shift,subst_pairT,ConciseIPRA.PTm.subst_zero] using
    distance_congr eX.eqSymm eY.eqSymm (.eqRefl _) (.eqRefl _) (.impE h.allOpen.wk Prf.hyp0)

/-- Multiplying the original masked rows gives a controlled dyadic
error when each row has the same error and radius bounds. -/
theorem correction_distance (Q X Y R A D : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] factorBounds Q X R) (hy : Γ ⊢[PRAAx] factorBounds Q Y R)
    (h : Γ ⊢[PRAAx] factorDistances Q X Y A D) :
    Γ ⊢[PRAAx] distanceBounded (correction Q X) (correction Q Y) ((succ Q*pw R (succ Q))*A) D :=
  distance_congr (sample_eq_correction Q X) (sample_eq_correction Q Y) (.eqRefl _) (.eqRefl _)
    (sample_distance_at_radius rowF rowF zero zero (succ Q) R A D (pairT Q X) (pairT Q Y)
      hR hD (row_bounds Q X R hx) (row_bounds Q Y R hy) (row_distances Q X Y A D h))

/-- Every factor of a unit-capped table has radius at most two. -/
theorem unit_factor_bounds (Q Z R : PTm n) (hR : Γ ⊢[PRAAx] le two R) :
    Γ ⊢[PRAAx] factorBounds Q (GaussianEulerCorrectionUnitSamples.unitSamples Q Z) R := by
  refine .allI (.impI ?_)
  let q := Syn.shift Q
  let z := Syn.shift Z
  let p : PTm (n+1) := var 0
  let r := Syn.shift R
  let Δ := lt p (Syn.shift (succ Q)) :: Γ.map Fm.shift
  let U := GaussianEulerCorrectionUnitSamples.unitSamples q z
  have hR' : Δ ⊢[PRAAx] le two r := by
    simpa only [Δ,r,Fm.shift,Syn.shift,subst_le,two,one,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hR.shift.wk
  have hp : Δ ⊢[PRAAx] lt p (succ q) := by
    simpa only [Δ,q,Syn.shift,ConciseIPRA.PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt p (Syn.shift (succ Q)))
  have sampleBound : Δ ⊢[PRAAx] bounded (entry U p) one one :=
    GaussianRationalReciprocal.bound_congr (GaussianEulerCorrectionUnitSamples.unit_samples_at q z p hp).eqSymm
      (.eqRefl _) (.eqRefl _) (GaussianEulerCorrectionUnitSamples.unit_sample_bounded _)
  have bound : Δ ⊢[PRAAx] bounded (factor q p (entry U p)) r one := by
    refine .orE (mask_cases q p) ?_ ?_
    · exact GaussianRationalReciprocal.bound_congr (factor_inactive q p (entry U p) Prf.hyp0).eqSymm
        (.eqRefl _) (.eqRefl _) (GaussianCoefficientNameBounds.bounded_radius_mono_same (le_refl one)
          (le_trans (le_succ_self one) hR'.wk) GaussianRationalReciprocal.qone_bounded)
    · exact GaussianRationalReciprocal.bound_congr (factor_active q p (entry U p) Prf.hyp0).eqSymm
        (.eqRefl _) (.eqRefl _) (GaussianCoefficientNameBounds.bounded_radius_mono_same (le_refl one)
          (le_congr (by ipra_ring : _ ⊢[PRAAx] two ≐ one+one) (.eqRefl _) hR'.wk)
          (GaussianRationalReciprocal.bounded_difference_one GaussianRationalReciprocal.qone_bounded sampleBound.wk))
  simpa only [Δ,q,z,p,r,U,Syn.shift,GaussianEulerCorrectionUnitSamples.subst_unitSamples] using bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianEulerCorrection
