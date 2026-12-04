import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinAffineRowSplit

/-! Pay the reflected part of a literal left row by its original bin
count, independently of the Taylor polynomial degree. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinReflectedBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (canonical qadd qmul qadd_canonical)
open GaussianRationalMetric (bounded subst_bounded qsub qnegative)
open GaussianRationalReciprocal (bounded_product_one_left bounded_product_one_right bound_congr bounded_negative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qadd_sub_cancel)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianDeterminantSignTransport (negative_involution)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalNaturalScale (natScale_as_product)
open GaussianNamedNaturalScale (natural_point_bound)
open CountedDiskMercatorDerivativeTail (exactFactor exactSum)
open RetainedCenteredRadiusMark (radiusMarkAt subst_radiusMarkAt)
open RetainedLeftBinMask (mask data mask_at subst_data diskBit)
open RetainedLeftBinDiskCount (binCount)
open RetainedLeftBinLogSlopes (slopesAt)
open RetainedLeftBinNormalizedQuery (normalizedQueryAt subst_normalizedQueryAt query_bound_at)
open RetainedLeftBinPoleTransfer (physical_factor_bound)
open RetainedLeftBinAffineRowSplit
  (inverseRadiusAt reflectedBody reflectedData subst_reflectedData reflectedWeightedRow reflected_at
    signed_weighted_affine_row_split)
open RetainedHorizontalReturnedCost (termBounds sum_cost_bound)
open RetainedLeftMaskedPoleFold (maskedWeightedRow complement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem reflected_cell_bound (c R p w K E i : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hw : Γ ⊢[PRAAx] bounded w K E) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hz : Γ ⊢[PRAAx] bounded (normalizedQueryAt c R p) (num 19) (num 20)) :
    Γ ⊢[PRAAx] bounded (inst2 reflectedBody i (reflectedData c R p w))
      ((num 20*K)*inst2 mask i (data R c (radiusMarkAt c R))) E := by
  let a := radiusMarkAt c R
  let m := data R c a
  let b := diskBit R c a (entry R i)
  let u := inverseRadiusAt c R
  let z := normalizedQueryAt c R p
  let g := exactFactor (entry (slopesAt c R) i) z
  let f := qmul (qmul w u) g
  have unweighted : Γ ⊢[PRAAx] bounded (qmul u g) (num 20) one := physical_factor_bound c R p i hi hz
  have weighted : Γ ⊢[PRAAx] bounded f (K*num 20) E :=
    bound_congr (qmul_associative _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_product_one_right hE hw unweighted)
  have scaled := bounded_product_one_left hE (natural_point_bound b) weighted
  have entry := (reflected_at (Γ := Γ) c R p w i).eqTrans (natScale_as_product b f)
  have radius : Γ ⊢[PRAAx] b*(K*num 20) ≐ (num 20*K)*inst2 mask i m :=
    (by ipra_ring : Γ ⊢[PRAAx] b*(K*num 20) ≐ (num 20*K)*b).eqTrans
      (congrMul (.eqRefl _) (mask_at R c a i).eqSymm)
  exact bound_congr entry.eqSymm radius (.eqRefl _) scaled

/-- The reflected affine sum costs at most twenty times the actual
bin count and the magnitude of the original row weight. -/
theorem reflected_row_bound (c R p w K E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hw : Γ ⊢[PRAAx] bounded w K E)
    (hz : Γ ⊢[PRAAx] bounded (normalizedQueryAt c R p) (num 19) (num 20)) :
    Γ ⊢[PRAAx] bounded (reflectedWeightedRow c R p w)
      ((num 20*K)*binCount mask R (data R c (radiusMarkAt c R))) E := by
  let X := reflectedData c R p w
  let Y := data R c (radiusMarkAt c R)
  have rows : Γ ⊢[PRAAx] termBounds reflectedBody mask (length R) X Y (num 20*K) E := by
    refine .allI (.impI ?_)
    let sh (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift (length R)) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (length (sh R)) := by
      simpa only [Δ,sh,Syn.shift,subst_length] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift (length R)))
    have den : Δ ⊢[PRAAx] le one (sh E) := (Order.shift_one_le hE).wk
    have weight : Δ ⊢[PRAAx] bounded (sh w) (sh K) (sh E) := GaussianRationalMetric.shift_bounded hw |>.wk
    have query : Δ ⊢[PRAAx] bounded (normalizedQueryAt (sh c) (sh R) (sh p)) (num 19) (num 20) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_bounded,subst_normalizedQueryAt,PTm.subst_num,
        PTm.subst_zero,PTm.subst_succ] using hz.shift.wk
    have pay := reflected_cell_bound (sh c) (sh R) (sh p) (sh w) (sh K) (sh E) i den weight hi query
    simpa only [X,Y,Δ,sh,Syn.shift,subst_reflectedData,subst_data,subst_radiusMarkAt,PTm.subst_mul,
      PTm.subst_num,PTm.subst_zero,PTm.subst_succ] using pay
  exact sum_cost_bound reflectedBody mask (length R) X Y (num 20*K) E hE rows

/-- Pay the literal complement by the signed analytic row and the
reflected cost of the same computed mask. -/
theorem exterior_row_bound (c R V T j K L E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hp : Γ ⊢[PRAAx] bounded (qsub (entry V j) c) (num 233) (num 128))
    (hw : Γ ⊢[PRAAx] bounded (entry T j) K E)
    (hf : let S := slopesAt c R
      let z := normalizedQueryAt c R (entry V j)
      Γ ⊢[PRAAx] bounded (qmul (entry T j) (qmul (inverseRadiusAt c R) (qnegative (exactSum S (length R) z)))) L E) :
    let m := data R c (radiusMarkAt c R)
    Γ ⊢[PRAAx] bounded (maskedWeightedRow (complement mask) R V T j m)
      (L+(num 20*K)*binCount mask R m) E := by
  let p := entry V j
  let w := entry T j
  let m := data R c (radiusMarkAt c R)
  let A := reflectedWeightedRow c R p w
  let B := maskedWeightedRow (complement mask) R V T j m
  let D := (num 20*K)*binCount mask R m
  have split : Γ ⊢[PRAAx] bounded (qnegative (qadd A B)) L E :=
    bound_congr (signed_weighted_affine_row_split c R V T j hp) (.eqRefl _) (.eqRefl _) hf
  have hs : Γ ⊢[PRAAx] bounded (qadd A B) L E :=
    bound_congr (negative_involution _ (qadd_canonical _ _)) (.eqRefl _) (.eqRefl _)
      (bounded_negative _ _ _ hE split)
  have hr : Γ ⊢[PRAAx] bounded A D E :=
    reflected_row_bound c R p w K E hE hw (query_bound_at c R p hp)
  have hb : Γ ⊢[PRAAx] canonical B := sum_canonical _ _ _
  exact bound_congr (qadd_sub_cancel A B hb) (.eqRefl _) (.eqRefl _)
    (bounded_sum_same _ _ L D E hE hs (bounded_negative _ _ _ hE hr))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinReflectedBound
