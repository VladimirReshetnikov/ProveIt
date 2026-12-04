import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRealWeightDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightEulerCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRawDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonRowError
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquarePrefixDistance

/-! The real forward quotient of the original principal prefix at one common cutoff and phase clock. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRealPrefixDifference

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexPhase (logSample sample)
open ComplexQuarticVariation (weight weightedPhase)
open CorrectedCharacterScheduledTail (body_at tableData subst_tableData)
open CorrectedCharacterWeightedTail (body)
open GaussianCoefficientNameBounds (bounded_radius_mono_one unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same)
open GaussianRationalFiberRightInverse (multiply_negative_right)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_canonical sum_multiply)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub subst_qnegative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalRoundedPower (distance_mul_left_one multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianReciprocalSquarePrefixDistance (liveRows prefix_distance)
open PrincipalRightEulerCutoff (cutoffDerivative derivativeBody derivative_body_at)
open PrincipalRightPrimePowerConvolution (dirichletRow)
open PrincipalRightRawDifference (adjacentQuotient)
open PrincipalRightRealLogStep (logStep)
open PrincipalRightRealWeightDifference (real_weight_forward weightFloor subst_weightFloor)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open PrincipalTaylorCommonHead (unitSample unit_table_at unitTable subst_unitTable)
open PrincipalTaylorCommonRowError (rawHead)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_row_forward (q K p N S D B tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hden : Γ ⊢[PRAAx] le one den) (hB : Γ ⊢[PRAAx] le N (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hK : Γ ⊢[PRAAx] le (weightFloor p S D) K) :
    let T := S*D
    let A := (D*D)*pw N two
    Γ ⊢[PRAAx] distanceBounded
      (qsub (unitDirichletRow q K p N (two*T+S) T tpos tneg den) (dirichletRow q K p tpos tneg den N))
      (qmul (qnegative (radiusPoint one D)) (qmul (dirichletRow q K p tpos tneg den N) (logSample p N)))
      (num 3*((B*B)*unit p+num 29*A)) (A*unit p) := by
  intro T A
  let U := unitSample q N
  let P := sample p N tpos tneg den
  let c := qmul U P
  let W := weight K two one N
  let V := weight K (two*T+S) T N
  let Z := qnegative (radiusPoint one D)
  let L := logSample p N
  let R := dirichletRow q K p tpos tneg den N
  have hA : Γ ⊢[PRAAx] le one A :=
    positive_product _ _ (positive_product _ _ hD hD) (pw_one_le hN two)
  have denPos := positive_product _ _ hA (unit_positive p)
  have unitBound : Γ ⊢[PRAAx] bounded U one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  have cap : Γ ⊢[PRAAx] bounded c (num 3) one :=
    bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
      (bounded_product_one unitBound (ComplexPhaseMagnitude.sample_bound_three p N tpos tneg den (.andI hN hden)))
  have commute (z : PTm n) : Γ ⊢[PRAAx] qmul U (qmul z P) ≐ qmul c z :=
    (qmul_congr (.eqRefl U) (qmul_commutative z P)).eqTrans (qmul_associative U P z).eqSymm
  have first := (qsub_congr (commute V) (commute W)).eqTrans (multiplication_difference c V W)
  have second : Γ ⊢[PRAAx] qmul c (qmul W (logStep p N D)) ≐ qmul Z (qmul R L) := by
    let b := qmul c W
    exact ((qmul_associative c W (qmul Z L)).eqSymm.eqTrans
      ((qmul_associative b Z L).eqSymm.eqTrans (qmul_congr (qmul_commutative b Z) (.eqRefl L)))).eqTrans
        ((qmul_associative Z b L).eqTrans (qmul_congr (.eqRefl Z) (qmul_congr (commute W).eqSymm (.eqRefl L))))
  exact distance_congr first.eqSymm second (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one denPos cap (real_weight_forward K p N S D B hN hS hD hB hBD hK))

/-- Both physical queries use the same original principal cutoff. Its
size is chosen before the real step and the observation clock. -/
theorem real_prefix_forward (q K p S D B tpos tneg den r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hden : Γ ⊢[PRAAx] le one den) (hB : Γ ⊢[PRAAx] le (succ r) (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hK : Γ ⊢[PRAAx] le (weightFloor p S D) K) :
    let X := succ r
    let T := S*D
    Γ ⊢[PRAAx] distanceBounded
      (adjacentQuotient (rawHead X q K p two one tpos tneg den)
        (rawHead X q K p (two*T+S) T tpos tneg den) D)
      (qnegative (cutoffDerivative q p K p tpos tneg den X))
      (num 6*(B*B)*unit p+num 174*(D*D)*(X*X)) (D*unit p) := by
  intro X T
  let U := unit p
  let G := (D*D)*U
  let C := num 3*((B*B)*U+num 29*((D*D)*(X*X)))
  let c := qnegative (radiusPoint one D)
  let x := tableData (unitTable q) q K p (two*T+S) T tpos tneg den
  let y := tableData (unitTable q) q K p two one tpos tneg den
  let z := PrincipalRightEulerCutoff.data q p K p tpos tneg den
  let F := differenceBody body body
  let H := multiplyBody derivativeBody
  let V := cutoffDerivative q p K p tpos tneg den X
  have hp := unit_positive (Γ := Γ) p
  have hG : Γ ⊢[PRAAx] le one G := positive_product _ _ (positive_product _ _ hD hD) hp
  have rows : Γ ⊢[PRAAx] liveRows F H X C G (pairT x y) (pairT c z) := by
    refine .allI (.impI ?_)
    simp only [x,y,z,c,C,G,U,X,T,Syn.shift,subst_tableData,subst_unitTable,PrincipalRightEulerCutoff.subst_data,
      subst_pairT,subst_qnegative,subst_radiusPoint,subst_unit,PTm.subst_num,PTm.subst_add,PTm.subst_mul,
      one,two,PTm.subst_succ,PTm.subst_zero]
    let s (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let n' := succ i
    let T' := s S*s D
    let Δ := lt i (succ (s r)) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (succ (s r)) := Prf.hyp0
    have hx : Δ ⊢[PRAAx] le (succ (s r)) (unit (s B)) := by
      simpa only [s,Δ,Syn.shift,PTm.subst_succ,subst_unit] using (Order.shift_le hB).wk
    have hK' : Δ ⊢[PRAAx] le (weightFloor (s p) (s S) (s D)) (s K) := by
      simpa only [s,Δ,Syn.shift,subst_weightFloor] using (Order.shift_le hK).wk
    have hbd := (Order.shift_le hBD).wk (ψ := lt i (succ (s r)))
    have hs := (Order.shift_one_le hS).wk (ψ := lt i (succ (s r)))
    have hd := (Order.shift_one_le hD).wk (ψ := lt i (succ (s r)))
    have hdn := (Order.shift_one_le hden).wk (ψ := lt i (succ (s r)))
    have hq' := Common.pos_of_one_le ((Order.shift_one_le hq).wk (ψ := lt i (succ (s r))))
    have rate := unit_row_forward (s q) (s K) (s p) n' (s S) (s D) (s B) (s tpos) (s tneg) (s den)
      (Common.one_le_succ _) hs hd hdn (le_trans hi hx) hbd hK'
    let x' := tableData (unitTable (s q)) (s q) (s K) (s p) (two*T'+s S) T' (s tpos) (s tneg) (s den)
    let y' := tableData (unitTable (s q)) (s q) (s K) (s p) two one (s tpos) (s tneg) (s den)
    let c' := qnegative (radiusPoint one (s D))
    let z' := PrincipalRightEulerCutoff.data (s q) (s p) (s K) (s p) (s tpos) (s tneg) (s den)
    have read (a b : PTm (n+1)) :
        Δ ⊢[PRAAx] inst2 body i (tableData (unitTable (s q)) (s q) (s K) (s p) a b (s tpos) (s tneg) (s den)) ≐
          unitDirichletRow (s q) (s K) (s p) n' a b (s tpos) (s tneg) (s den) :=
      (body_at (unitTable (s q)) (s q) (s K) (s p) a b (s tpos) (s tneg) (s den) i).eqTrans
        (qmul_congr (unit_table_at (s q) n' hq') (.eqRefl _))
    have left := (difference_body_at body body i x' y').eqTrans
      (qsub_congr (read (two*T'+s S) T') (read two one))
    have right := (multiply_body_at (Γ := Δ) derivativeBody c' i z').eqTrans
      (qmul_congr (.eqRefl _) (derivative_body_at (s q) (s p) (s K) (s p) (s tpos) (s tneg) (s den) i))
    let A := (s D*s D)*pw n' two
    let D' := ((s D*s D)*unit (s p))*(n'*n')
    have square : Δ ⊢[PRAAx] le (pw n' two) (succ (s r)*succ (s r)) :=
      le_congr (Common.pw_two n').eqSymm (.eqRefl _) (Common.mul_le_mul hi hi)
    have pay := mul_le_mul_left (num 3) (add_le_add_left ((s B*s B)*unit (s p))
      (mul_le_mul_left (num 29) (mul_le_mul_left (s D*s D) square)))
    have de : Δ ⊢[PRAAx] A*unit (s p) ≐ D' :=
      (congrMul (congrMul (.eqRefl _) (Common.pw_two n')) (.eqRefl _)).eqTrans
        (by dsimp only [D']; ipra_ring)
    have hG' : Δ ⊢[PRAAx] le one D' :=
      positive_product _ _ (positive_product _ _ (positive_product _ _ hd hd) (unit_positive _))
        (positive_product _ _ (Common.one_le_succ _) (Common.one_le_succ _))
    exact distance_radius_mono_same hG' pay (distance_congr left.eqSymm right.eqSymm (.eqRefl _) de rate)
  have dist := distance_congr (finite_sum_difference body body X x y)
    (sum_multiply derivativeBody c X z) (.eqRefl _) (.eqRefl _)
    (prefix_distance F H r C G (pairT x y) (pairT c z) hG rows)
  have vCan : Γ ⊢[PRAAx] GaussianRationalHorner.canonical V := sum_canonical _ _ _
  let d := radiusPoint D one
  let inv := radiusPoint one D
  have negUnit : Γ ⊢[PRAAx] qmul d c ≐ qnegative GaussianRationalReciprocal.qone :=
    (multiply_negative_right d inv).eqTrans (negative_congr (inverse_radius one D (le_refl one) hD))
  have cancel : Γ ⊢[PRAAx] qmul d (qmul c V) ≐ qnegative V :=
    (qmul_associative d c V).eqSymm.eqTrans ((qmul_congr negUnit (.eqRefl V)).eqTrans
      ((negative_product _ V).eqSymm.eqTrans (negative_congr ((qmul_commutative _ _).eqTrans (qmul_one_right V vCan)))))
  have scaled := distance_congr (.eqRefl _) cancel (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hG (radius_bounded D one (le_refl one)) dist)
  have hDU := positive_product _ _ hD hp
  have paid := distance_radius_mono _ _ _ _ (two*C) (D*U) hG hDU
    (le_of_eq_add (d := zero) (by dsimp only [G]; ipra_ring)) scaled
  have err : Γ ⊢[PRAAx] two*C ≐ num 6*(B*B)*unit p+num 174*(D*D)*(X*X) := by
    dsimp only [C,U]
    ipra_ring
  exact distance_congr (.eqRefl _) (.eqRefl _) err (.eqRefl _) paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRealPrefixDifference
