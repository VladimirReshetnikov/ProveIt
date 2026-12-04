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
open RetainedLeftBinPoleTransfer (physical_factor_bound physical_factor_bound_sharp)
open RetainedLeftBinAffineRowSplit
  (inverseRadiusAt reflectedBody reflectedData subst_reflectedData reflectedWeightedRow reflected_at
    signed_weighted_affine_row_split)
open RetainedHorizontalReturnedCost (termBounds sum_cost_bound)
open RetainedLeftMaskedPoleFold (maskedWeightedRow complement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem reflected_cell_bound (c R p w K E i C : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hw : Γ ⊢[PRAAx] bounded w K E)
    (unweighted : Γ ⊢[PRAAx] bounded (qmul (inverseRadiusAt c R)
      (exactFactor (entry (slopesAt c R) i) (normalizedQueryAt c R p))) C one) :
    Γ ⊢[PRAAx] bounded (inst2 reflectedBody i (reflectedData c R p w))
      ((C*K)*inst2 mask i (data R c (radiusMarkAt c R))) E := by
  let a := radiusMarkAt c R
  let m := data R c a
  let b := diskBit R c a (entry R i)
  let u := inverseRadiusAt c R
  let z := normalizedQueryAt c R p
  let g := exactFactor (entry (slopesAt c R) i) z
  let f := qmul (qmul w u) g
  have weighted : Γ ⊢[PRAAx] bounded f (K*C) E :=
    bound_congr (qmul_associative _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_product_one_right hE hw unweighted)
  have scaled := bounded_product_one_left hE (natural_point_bound b) weighted
  have entry := (reflected_at (Γ := Γ) c R p w i).eqTrans (natScale_as_product b f)
  have radius : Γ ⊢[PRAAx] b*(K*C) ≐ (C*K)*inst2 mask i m :=
    (by ipra_ring : Γ ⊢[PRAAx] b*(K*C) ≐ (C*K)*b).eqTrans
      (congrMul (.eqRefl _) (mask_at R c a i).eqSymm)
  exact bound_congr entry.eqSymm radius (.eqRefl _) scaled

private theorem reflected_row_bound_for (sharp : Bool) (c R p w K E : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hw : Γ ⊢[PRAAx] bounded w K E)
    (hq : Γ ⊢[PRAAx] if sharp then bounded (qsub p c) (num 233) (num 128)
      else bounded (normalizedQueryAt c R p) (num 19) (num 20)) :
    let C : PTm n := num (if sharp then 10 else 20)
    Γ ⊢[PRAAx] bounded (reflectedWeightedRow c R p w)
      ((C*K)*binCount mask R (data R c (radiusMarkAt c R))) E := by
  intro C
  let X := reflectedData c R p w
  let Y := data R c (radiusMarkAt c R)
  have rows : Γ ⊢[PRAAx] termBounds reflectedBody mask (length R) X Y (C*K) E := by
    refine .allI (.impI ?_)
    let sh (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift (length R)) :: Γ.map Fm.shift
    let C' : PTm (n+1) := num (if sharp then 10 else 20)
    have hi : Δ ⊢[PRAAx] lt i (length (sh R)) := by
      simpa only [Δ,sh,Syn.shift,subst_length] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift (length R)))
    have den : Δ ⊢[PRAAx] le one (sh E) := (Order.shift_one_le hE).wk
    have weight : Δ ⊢[PRAAx] bounded (sh w) (sh K) (sh E) := GaussianRationalMetric.shift_bounded hw |>.wk
    have unweighted : Δ ⊢[PRAAx] bounded (qmul (inverseRadiusAt (sh c) (sh R))
        (exactFactor (entry (slopesAt (sh c) (sh R)) i) (normalizedQueryAt (sh c) (sh R) (sh p)))) C' one := by
      cases sharp
      · have query : Γ ⊢[PRAAx] bounded (normalizedQueryAt c R p) (num 19) (num 20) := hq
        have hz : Δ ⊢[PRAAx] bounded (normalizedQueryAt (sh c) (sh R) (sh p)) (num 19) (num 20) := by
          simpa only [Δ,sh,Fm.shift,Syn.shift,subst_bounded,subst_normalizedQueryAt,PTm.subst_num,
            PTm.subst_zero,PTm.subst_succ] using query.shift.wk
        exact physical_factor_bound (sh c) (sh R) (sh p) i hi hz
      · have query : Γ ⊢[PRAAx] bounded (qsub p c) (num 233) (num 128) := hq
        have hp : Δ ⊢[PRAAx] bounded (qsub (sh p) (sh c)) (num 233) (num 128) := by
          simpa only [Δ,sh,Fm.shift,Syn.shift,subst_bounded,GaussianRationalMetric.subst_qsub,PTm.subst_num,
            PTm.subst_zero,PTm.subst_succ] using query.shift.wk
        exact physical_factor_bound_sharp (sh c) (sh R) (sh p) i hi hp
    have pay := reflected_cell_bound (sh c) (sh R) (sh p) (sh w) (sh K) (sh E) i C' den weight unweighted
    simpa only [X,Y,Δ,sh,Syn.shift,C,C',subst_reflectedData,subst_data,subst_radiusMarkAt,PTm.subst_mul,
      PTm.subst_num,PTm.subst_zero,PTm.subst_succ] using pay
  exact sum_cost_bound reflectedBody mask (length R) X Y (C*K) E hE rows

/-- The reflected affine sum costs at most twenty times the actual bin
count and the magnitude of the original row weight. -/
theorem reflected_row_bound (c R p w K E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hw : Γ ⊢[PRAAx] bounded w K E)
    (hz : Γ ⊢[PRAAx] bounded (normalizedQueryAt c R p) (num 19) (num 20)) :
    Γ ⊢[PRAAx] bounded (reflectedWeightedRow c R p w)
      ((num 20*K)*binCount mask R (data R c (radiusMarkAt c R))) E :=
  reflected_row_bound_for false c R p w K E hE hw hz

/-- The original physical bin radius pays the sharper ten-unit
reflected correction on the same weighted row. -/
theorem reflected_row_bound_sharp (c R p w K E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hw : Γ ⊢[PRAAx] bounded w K E)
    (hp : Γ ⊢[PRAAx] bounded (qsub p c) (num 233) (num 128)) :
    Γ ⊢[PRAAx] bounded (reflectedWeightedRow c R p w)
      ((num 10*K)*binCount mask R (data R c (radiusMarkAt c R))) E :=
  reflected_row_bound_for true c R p w K E hE hw hp

private theorem exterior_row_bound_of_reflected (c R V T j D L E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hp : Γ ⊢[PRAAx] bounded (qsub (entry V j) c) (num 233) (num 128))
    (hr : Γ ⊢[PRAAx] bounded (reflectedWeightedRow c R (entry V j) (entry T j)) D E)
    (hf : let S := slopesAt c R
      let z := normalizedQueryAt c R (entry V j)
      Γ ⊢[PRAAx] bounded (qmul (entry T j) (qmul (inverseRadiusAt c R) (qnegative (exactSum S (length R) z)))) L E) :
    let m := data R c (radiusMarkAt c R)
    Γ ⊢[PRAAx] bounded (maskedWeightedRow (complement mask) R V T j m)
      (L+D) E := by
  let p := entry V j
  let w := entry T j
  let m := data R c (radiusMarkAt c R)
  let A := reflectedWeightedRow c R p w
  let B := maskedWeightedRow (complement mask) R V T j m
  have split : Γ ⊢[PRAAx] bounded (qnegative (qadd A B)) L E :=
    bound_congr (signed_weighted_affine_row_split c R V T j hp) (.eqRefl _) (.eqRefl _) hf
  have hs : Γ ⊢[PRAAx] bounded (qadd A B) L E :=
    bound_congr (negative_involution _ (qadd_canonical _ _)) (.eqRefl _) (.eqRefl _)
      (bounded_negative _ _ _ hE split)
  have hb : Γ ⊢[PRAAx] canonical B := sum_canonical _ _ _
  exact bound_congr (qadd_sub_cancel A B hb) (.eqRefl _) (.eqRefl _)
    (bounded_sum_same _ _ L D E hE hs (bounded_negative _ _ _ hE hr))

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
      (L+(num 20*K)*binCount mask R m) E :=
  exterior_row_bound_of_reflected c R V T j _ L E hE hp
    (reflected_row_bound c R (entry V j) (entry T j) K E hE hw (query_bound_at c R (entry V j) hp)) hf

/-- Pay the original omitted poles using the signed analytic row and
the sharper ten-unit reflected correction. -/
theorem exterior_row_bound_sharp (c R V T j K L E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hp : Γ ⊢[PRAAx] bounded (qsub (entry V j) c) (num 233) (num 128))
    (hw : Γ ⊢[PRAAx] bounded (entry T j) K E)
    (hf : let S := slopesAt c R
      let z := normalizedQueryAt c R (entry V j)
      Γ ⊢[PRAAx] bounded (qmul (entry T j) (qmul (inverseRadiusAt c R) (qnegative (exactSum S (length R) z)))) L E) :
    let m := data R c (radiusMarkAt c R)
    Γ ⊢[PRAAx] bounded (maskedWeightedRow (complement mask) R V T j m)
      (L+(num 10*K)*binCount mask R m) E :=
  exterior_row_bound_of_reflected c R V T j _ L E hE hp
    (reflected_row_bound_sharp c R (entry V j) (entry T j) K E hE hw hp) hf

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinReflectedBound
