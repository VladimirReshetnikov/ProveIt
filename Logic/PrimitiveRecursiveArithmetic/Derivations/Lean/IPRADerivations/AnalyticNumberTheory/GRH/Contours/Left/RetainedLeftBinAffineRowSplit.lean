import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinPoleTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftMaskedPoleFold

/-! Partition the exact affine derivative on an original weighted row. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinAffineRowSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (lt_bit_cases)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (canonical qzero qadd qmul qmul_canonical subst_qmul)
open GaussianRationalMetric (bounded qsub qnegative subst_bounded subst_qsub subst_qnegative)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qzero_add)
open GaussianReciprocalHorner (qmul_associative qadd_zero_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalNaturalScale (natScale natScale_congr subst_natScale natScale_one_canonical natScale_zero)
open GaussianRationalFiniteSum (sum multiplyBody sum_multiply termsEqual)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianDeterminantSignTransport (negative_involution)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical)
open CountedDiskMercatorDerivativeTail (exactFactor exactBody exact_at exactSum)
open RetainedHorizontalCostDiskMask (radiusNumerator radiusDenominator subst_radiusNumerator subst_radiusDenominator)
open RetainedCenteredRadiusMark (radiusMarkAt subst_radiusMarkAt distanceSquareAt radiusSquareAt)
open RetainedLeftBinMask (diskBit mask data mask_at subst_data)
open RetainedLeftBinLogSlopes (slopesAt subst_slopesAt)
open RetainedLeftBinNormalizedQuery (normalizedQueryAt subst_normalizedQueryAt)
open RetainedLeftBinPoleTransfer (outside_deficit_reciprocal_from_bin_at)
open RetainedLeftMaskedPoleFold (complement maskedWeightedRow maskedBody masked_at)
open RetainedRightContourRootSum (rootCell foldData cell_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reflectedBody : PTm 2 :=
  let x := var 1
  natScale (inst2 mask (var 0) (fstT x))
    (qmul (fstT (sndT x)) (inst2 exactBody (var 0) (sndT (sndT x))))

def inverseRadiusAt (c R : PTm n) : PTm n := radiusPoint (radiusDenominator R) (radiusNumerator R (radiusMarkAt c R))
ipra_subst inverseRadiusAt [subst_radiusPoint,subst_radiusNumerator,subst_radiusDenominator,subst_radiusMarkAt]

def reflectedData (c R p w : PTm n) : PTm n :=
  pairT (data R c (radiusMarkAt c R))
    (pairT (qmul w (inverseRadiusAt c R)) (pairT (slopesAt c R) (normalizedQueryAt c R p)))
ipra_subst reflectedData [subst_data,subst_radiusMarkAt,subst_slopesAt,subst_normalizedQueryAt]

def reflectedWeightedRow (c R p w : PTm n) : PTm n := sum reflectedBody (length R) (reflectedData c R p w)

theorem reflected_at (c R p w i : PTm n) :
    let a := radiusMarkAt c R
    let s := entry (slopesAt c R) i
    let z := normalizedQueryAt c R p
    Γ ⊢[PRAAx] inst2 reflectedBody i (reflectedData c R p w) ≐
      natScale (diskBit R c a (entry R i)) (qmul (qmul w (inverseRadiusAt c R)) (exactFactor s z)) := by
  let a := radiusMarkAt c R
  let m := data R c a
  let k := qmul w (inverseRadiusAt c R)
  let S := slopesAt c R
  let z := normalizedQueryAt c R p
  let t := pairT k (pairT S z)
  let x := pairT m t
  have hm : Γ ⊢[PRAAx] fstT x ≐ m := fst_pair _ _
  have hq : Γ ⊢[PRAAx] sndT x ≐ t := snd_pair _ _
  have hk : Γ ⊢[PRAAx] fstT (sndT x) ≐ k := (congrFst hq).eqTrans (fst_pair _ _)
  have hz : Γ ⊢[PRAAx] sndT (sndT x) ≐ pairT S z := (congrSnd hq).eqTrans (snd_pair _ _)
  change Γ ⊢[PRAAx] Syn.subst ![i,x] reflectedBody ≐ _
  simp only [reflectedBody,subst_natScale,subst_qmul,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact natScale_congr ((congrInst2 mask (.eqRefl i) hm).eqTrans (mask_at R c a i))
    (qmul_congr hk ((congrInst2 exactBody (.eqRefl i) hz).eqTrans (exact_at S z i)))

private theorem negative_right (u v : PTm n) : Γ ⊢[PRAAx] qmul u (qnegative v) ≐ qnegative (qmul u v) := by
  have swap : Γ ⊢[PRAAx] qnegative (qmul v u) ≐ qnegative (qmul u v) := by
    ipra_congr (qnegative (var 0) : PTm 1) with [qmul_commutative v u] using [subst_qnegative]
  exact (qmul_commutative u (qnegative v)).eqTrans
    ((GaussianInverseBinomialRows.negative_product v u).eqSymm.eqTrans swap)

private theorem exterior_at (c R p i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hp : Γ ⊢[PRAAx] bounded (qsub p c) (num 233) (num 128))
    (hm : Γ ⊢[PRAAx] diskBit R c (radiusMarkAt c R) (entry R i) ≐ zero) :
    Γ ⊢[PRAAx] qmul (inverseRadiusAt c R) (exactFactor (entry (slopesAt c R) i) (normalizedQueryAt c R p)) ≐
      reciprocal (qsub p (entry R i)) := by
  let u := inverseRadiusAt c R
  let t := exactFactor (entry (slopesAt c R) i) (normalizedQueryAt c R p)
  let w := reciprocal (qsub p (entry R i))
  have e : Γ ⊢[PRAAx] qnegative (qmul u t) ≐ qnegative w :=
    (negative_right u t).eqSymm.eqTrans (outside_deficit_reciprocal_from_bin_at c R p i hi hm hp)
  have read : Γ ⊢[PRAAx] qnegative (qnegative (qmul u t)) ≐ qnegative (qnegative w) := by
    ipra_congr (qnegative (var 0) : PTm 1) with [e] using [subst_qnegative]
  exact (negative_involution _ (qmul_canonical _ _)).eqSymm.eqTrans
    (read.eqTrans (negative_involution _ (reciprocal_canonical _)))

private theorem split_cell (c R V T j i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hp : Γ ⊢[PRAAx] bounded (qsub (entry V j) c) (num 233) (num 128)) :
    let p := entry V j
    let w := entry T j
    let k := qmul w (inverseRadiusAt c R)
    let a := radiusMarkAt c R
    let S := slopesAt c R
    let z := normalizedQueryAt c R p
    Γ ⊢[PRAAx] inst2 (multiplyBody exactBody) i (pairT k (pairT S z)) ≐
      qadd (inst2 reflectedBody i (reflectedData c R p w))
        (natScale (inst2 (complement mask) i (data R c a)) (inst3 rootCell j i (foldData R V T))) := by
  let p := entry V j
  let w := entry T j
  let u := inverseRadiusAt c R
  let k := qmul w u
  let a := radiusMarkAt c R
  let m := data R c a
  let b := diskBit R c a (entry R i)
  let S := slopesAt c R
  let z := normalizedQueryAt c R p
  let g := exactFactor (entry S i) z
  let f := qmul k g
  let v := inst3 rootCell j i (foldData R V T)
  have read := (GaussianRationalFiniteSum.multiply_body_at (Γ := Γ) exactBody k i (pairT S z)).eqTrans
    (qmul_congr (.eqRefl k) (exact_at S z i))
  have inside := reflected_at (Γ := Γ) c R p w i
  have canon : Γ ⊢[PRAAx] canonical v :=
    GaussianRationalHorner.canonical_congr (cell_at R V T j i) (qmul_canonical _ _)
  have outside : Γ ⊢[PRAAx] inst2 (complement mask) i m ≐ monus one b := by
    have e : inst2 (complement mask) i m = monus one (inst2 mask i m) := by
      simp only [complement,inst2,PTm.subst_monus,one,PTm.subst_succ,PTm.subst_zero]
    rw [e]
    exact congrMonus (.eqRefl one) (mask_at R c a i)
  have bits : Γ ⊢[PRAAx] b ≐ zero ⋎ b ≐ one :=
    lt_bit_cases (distanceSquareAt c R (entry R i)) (radiusSquareAt c R a (entry R i))
  refine read.eqTrans (.orE bits ?_ ?_)
  · let E := b ≐ zero
    have hb : E :: Γ ⊢[PRAAx] E := Prf.hyp0
    have no : E :: Γ ⊢[PRAAx] inst2 reflectedBody i (reflectedData c R p w) ≐ qzero :=
      inside.wk.eqTrans ((natScale_congr hb (.eqRefl _)).eqTrans (natScale_zero _))
    have use : E :: Γ ⊢[PRAAx] natScale (inst2 (complement mask) i m) v ≐ v :=
      (natScale_congr (outside.wk.eqTrans (monus_eq_of_right_zero hb)) (.eqRefl _)).eqTrans (natScale_one_canonical _ canon.wk)
    have eq : E :: Γ ⊢[PRAAx] f ≐ v :=
      (qmul_associative w u g).eqTrans
        ((qmul_congr (.eqRefl _) (exterior_at c R p i hi.wk hp.wk hb)).eqTrans (cell_at R V T j i).eqSymm)
    exact eq.eqTrans ((qadd_congr no use).eqTrans (qzero_add _ canon.wk)).eqSymm
  · let E := b ≐ one
    have hb : E :: Γ ⊢[PRAAx] E := Prf.hyp0
    have yes : E :: Γ ⊢[PRAAx] inst2 reflectedBody i (reflectedData c R p w) ≐ f :=
      inside.wk.eqTrans ((natScale_congr hb (.eqRefl _)).eqTrans (natScale_one_canonical _ (qmul_canonical _ _)))
    have no : E :: Γ ⊢[PRAAx] natScale (inst2 (complement mask) i m) v ≐ qzero :=
      (natScale_congr (outside.wk.eqTrans (monus_eq_zero_of_eq hb)) (.eqRefl _)).eqTrans (natScale_zero _)
    exact ((qadd_congr yes no).eqTrans (qadd_zero_right _ (qmul_canonical _ _))).eqSymm

/-- The exact weighted affine derivative sum uses the literal stored
weight and equals the reflected row plus the original complementary pole row. -/
theorem weighted_affine_row_split (c R V T j : PTm n)
    (hp : Γ ⊢[PRAAx] bounded (qsub (entry V j) c) (num 233) (num 128)) :
    let p := entry V j
    let w := entry T j
    let u := inverseRadiusAt c R
    let S := slopesAt c R
    let z := normalizedQueryAt c R p
    Γ ⊢[PRAAx] qmul w (qmul u (exactSum S (length R) z)) ≐
      qadd (reflectedWeightedRow c R p w) (maskedWeightedRow (complement mask) R V T j (data R c (radiusMarkAt c R))) := by
  let p := entry V j
  let w := entry T j
  let u := inverseRadiusAt c R
  let k := qmul w u
  let m := data R c (radiusMarkAt c R)
  let X := pairT (slopesAt c R) (normalizedQueryAt c R p)
  let Y := reflectedData c R p w
  let Z := pairT m (pairT j (foldData R V T))
  let f := multiplyBody exactBody
  let g := reflectedBody
  let h := maskedBody (complement mask)
  have rows : Γ ⊢[PRAAx] termsEqual f (GaussianInverseBinomialRows.pairAddBody g h)
      (length R) (pairT k X) (pairT Y Z) := by
    refine .allI (.impI ?_)
    let sh (a : PTm n) := Syn.shift a
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift (length R)) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (length (sh R)) := by
      simpa only [Δ,sh,Syn.shift,subst_length] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift (length R)))
    have near : Δ ⊢[PRAAx] bounded (qsub (entry (sh V) (sh j)) (sh c)) (num 233) (num 128) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_bounded,subst_qsub,subst_entry,PTm.subst_num,
        PTm.subst_zero,PTm.subst_succ] using hp.shift.wk
    have split := split_cell (sh c) (sh R) (sh V) (sh T) (sh j) i hi near
    have outside := masked_at (Γ := Δ) (complement mask) (sh R) (sh V) (sh T) (sh j)
      (data (sh R) (sh c) (radiusMarkAt (sh c) (sh R))) i
    have added := GaussianInverseBinomialRows.pair_add_at (Γ := Δ) g h i
      (reflectedData (sh c) (sh R) (entry (sh V) (sh j)) (entry (sh T) (sh j)))
      (pairT (data (sh R) (sh c) (radiusMarkAt (sh c) (sh R))) (pairT (sh j) (foldData (sh R) (sh V) (sh T))))
    have both := added.eqTrans (qadd_congr (.eqRefl _) outside)
    simpa only [p,w,u,k,m,X,Y,Z,f,g,h,Δ,sh,i,Syn.shift,subst_pairT,subst_entry,subst_qmul,subst_inverseRadiusAt,subst_data,
      subst_radiusMarkAt,subst_slopesAt,subst_normalizedQueryAt,subst_reflectedData,RetainedRightContourRootSum.subst_foldData]
      using split.eqTrans both.eqSymm
  have source := (qmul_associative (Γ := Γ) w u (exactSum (slopesAt c R) (length R) (normalizedQueryAt c R p))).eqSymm.eqTrans
    (sum_multiply exactBody k (length R) X).eqSymm
  exact source.eqTrans ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ rows).eqTrans
    (GaussianInverseBinomialRows.pair_sum_add _ _ _ _ _))

/-- The negative exact sum approximating the deficit derivative has
the same original partition with the overall sign retained. -/
theorem signed_weighted_affine_row_split (c R V T j : PTm n)
    (hp : Γ ⊢[PRAAx] bounded (qsub (entry V j) c) (num 233) (num 128)) :
    let p := entry V j
    let w := entry T j
    let u := inverseRadiusAt c R
    let S := slopesAt c R
    let z := normalizedQueryAt c R p
    Γ ⊢[PRAAx] qmul w (qmul u (qnegative (exactSum S (length R) z))) ≐
      qnegative (qadd (reflectedWeightedRow c R p w)
        (maskedWeightedRow (complement mask) R V T j (data R c (radiusMarkAt c R)))) := by
  let p := entry V j
  let w := entry T j
  let u := inverseRadiusAt c R
  let F := exactSum (slopesAt c R) (length R) (normalizedQueryAt c R p)
  have split := weighted_affine_row_split c R V T j hp
  have neg : Γ ⊢[PRAAx] qnegative (qmul w (qmul u F)) ≐
      qnegative (qadd (reflectedWeightedRow c R p w)
        (maskedWeightedRow (complement mask) R V T j (data R c (radiusMarkAt c R)))) := by
    ipra_congr (qnegative (var 0) : PTm 1) with [split] using [subst_qnegative]
  exact (qmul_congr (.eqRefl w) (negative_right u F)).eqTrans ((negative_right w (qmul u F)).eqTrans neg)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinAffineRowSplit
