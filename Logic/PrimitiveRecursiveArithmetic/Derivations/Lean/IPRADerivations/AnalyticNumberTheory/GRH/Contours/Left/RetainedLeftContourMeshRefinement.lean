import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftKernelMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourClearance

/-! # Object mesh refinement for the exact upward retained left quotient -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourMeshRefinement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalMetric (bounded qsub distanceBounded bounded_of_same_denominator)
open GaussianRationalHorner (qmul ofGaussian positive_product qmul_represents ofGaussian_represents
  ofGaussian_canonical qmul_canonical canonical_unique represents_congr)
open GaussianRationalLowerBounds (inverse_bound)
open GaussianRationalReciprocal (reciprocal bounded_product bound_congr)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_scale)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply sum_congr_bounded sum_index_congr)
open GaussianRationalFubini (column columnBody columnSumBody column_entry column_sum_at)
open GaussianRationalRiemannRefinement (termsDistance cellDistances fine_coarse_sum sum_distance)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaFiniteApproximantName (logF)
open RetainedHorizontalContourGeometry (centered)
open RetainedHorizontalContourKernel (kernel subst_kernel)
open RetainedHorizontalContourFold (retained_fold_eq_of_guard)
open RetainedRightContourRootSum (contourStep subst_contourStep rootCell foldData subst_foldData cell_at rootContribution perRootFold)
open RetainedLeftContourFold (queryRows weightRows weight_lookup query_lookup subst_queryRows subst_weightRows quotientSample)
open RetainedLeftContourClearance (left_denominator_guard)
open RetainedVerticalMeshCells (pole_distance scale_real_gap)
open RetainedVerticalContourClearance (realGuard subst_realGuard real_guard_at factor_real_lower)
open RetainedLeftContourPowerMesh (errorDenominator error_denominator_positive)
open RetainedLeftKernelMesh (kernelCost kernel_cell_distance kernel_bound)
open RetainedRightContourKernelError (phaseBudget)
open GeneratedExponentTables (block)
open NonprincipalExponentTaylorSplit (roots status)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def cell (p y h J S L U r j : PTm n) : PTm n :=
  qmul (kernel p y h L S j U) (reciprocal (qsub (centered J L S j U) r))

private def cellData (p y h J S L U r : PTm n) : PTm n :=
  pairT (pairT p (pairT y h)) (pairT (pairT J S) (pairT (pairT L U) r))

private def cellBody : PTm 2 :=
  let x := fstT (var 1)
  let z := sndT (var 1)
  let d := fstT z
  let w := sndT z
  cell (fstT x) (fstT (sndT x)) (sndT (sndT x)) (fstT d) (sndT d) (fstT (fstT w)) (sndT (fstT w))
    (sndT w) (var 0)

ipra_subst cell [RetainedHorizontalContourGeometry.subst_centered]
ipra_subst cellData

private theorem cell_body_at (p y h J S L U r j : PTm n) :
    Γ ⊢[PRAAx] inst2 cellBody j (cellData p y h J S L U r) ≐ cell p y h J S L U r j := by
  simp only [inst2,cellBody,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have x := fst_pair (Γ := Γ) (pairT p (pairT y h)) (pairT (pairT J S) (pairT (pairT L U) r))
  have z := snd_pair (Γ := Γ) (pairT p (pairT y h)) (pairT (pairT J S) (pairT (pairT L U) r))
  have d := z.fstE
  have w := z.sndE
  ipra_congr (cell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [x.fstE,x.sndE.fstE,x.sndE.sndE,d.fstE,d.sndE,w.fstE.fstE,w.fstE.sndE,w.sndE,.eqRefl j]
    using [cellData]

private theorem step_bound (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (contourStep S) one S := by
  let I := ComplexPhase.numerator (one : PTm n) zero
  have e : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq I ≐ one := by
    apply deriveNat
    rw [ComplexLogarithmRemainder.normSq_eval]
    dsimp only [I,ComplexPhase.numerator]
    rw [ComplexLogarithmRemainder.eval_re_code,ComplexLogarithmRemainder.eval_im_code]
    simp only [ZT.toZ,ZT.ofNat]
    ipra_simps
    ring
  exact bounded_of_same_denominator hS (ofGaussian_represents I S hS)
    (le_congr e.eqSymm (one_mul one).eqSymm (le_refl one))

private theorem step_scaled (S K : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] qmul (contourStep (K*S)) (naturalPoint K) ≐ contourStep S := by
  let I := ComplexPhase.numerator (one : PTm n) zero
  let X := ComplexLogarithmRemainder.scale K I
  let Y := ComplexLogarithmRemainder.scale K ComplexLogarithmRemainder.oneCode
  have hKS := positive_product _ _ hK hS
  have rp := qmul_represents (contourStep (K*S)) (naturalPoint K) I Y (K*S) one hKS (le_refl _)
    (ofGaussian_represents _ _ hKS) (natural_point_represents K)
  have target := GaussianRationalSyntheticDivision.rescale_to (contourStep S) I S K (K*S)
    (ofGaussian_represents _ _ hS) (mul_comm _ _)
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.mul I Y) X := by
    apply GaussianRootAlgebra.equal_of_values <;>
    simp only [X,Y,GaussianRootAlgebra.re_mul,GaussianRootAlgebra.im_mul,GaussianRootAlgebra.re_scale,
      GaussianRootAlgebra.im_scale,GaussianRootAlgebra.re_one,GaussianRootAlgebra.im_one] <;> ring
  exact canonical_unique _ _ X (K*S) (qmul_canonical _ _) (ofGaussian_canonical _ _ hS) hKS
    (represents_congr (.eqRefl _) eq (Common.mul_one_right _) rp) target

private theorem contribution_exact (p y h J S L U R i : PTm n) :
    let V := queryRows J S L U
    let W := weightRows p y h S L U
    Γ ⊢[PRAAx] rootContribution R V W (two*U) i ≐
      qmul (contourStep S) (sum cellBody (two*U) (cellData p y h J S L U (entry R i))) := by
  let V := queryRows J S L U
  let W := weightRows p y h S L U
  let X := cellData p y h J S L U (entry R i)
  let M := two*U
  refine (GaussianRationalFiniteSum.sum_congr_bounded (columnBody rootCell) (multiplyBody cellBody) M
    (pairT i (foldData R V W)) (pairT (contourStep S) X) (.allI (.impI ?_))).eqTrans
      (sum_multiply cellBody (contourStep S) M X)
  let s (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let Δ := lt j (two*s U) :: Γ.map Fm.shift
  let r := entry (s R) (s i)
  let k := kernel (s p) (s y) (s h) (s L) (s S) j (s U)
  let q := reciprocal (qsub (centered (s J) (s L) (s S) j (s U)) r)
  let c := contourStep (s S)
  let d := foldData (s R) (Syn.shift V) (Syn.shift W)
  have f := column_entry (Γ := Δ) rootCell j (s i) d
  have u := cell_at (Γ := Δ) (s R) (s V) (s W) j (s i)
  have w := weight_lookup (Γ := Δ) (s p) (s y) (s h) (s S) (s L) (s U) j Prf.hyp0
  have v := query_lookup (Γ := Δ) (s J) (s S) (s L) (s U) j Prf.hyp0
  have w' : Δ ⊢[PRAAx] entry (s W) j ≐ qmul c k := by
    simpa only [s,W,Syn.shift,subst_weightRows,k,c,RetainedLeftContourKernel.rowWeight] using w
  have v' : Δ ⊢[PRAAx] reciprocal (qsub (entry (s V) j) r) ≐ q := by
    have ve : Δ ⊢[PRAAx] entry (s V) j ≐ centered (s J) (s L) (s S) j (s U) := by
      simpa only [s,V,Syn.shift,subst_queryRows] using v
    ipra_congr (reciprocal (qsub (var 0) (var 1)) : PTm 2) with [ve,.eqRefl r] using [q]
  have m := multiply_body_at (Γ := Δ) cellBody c j (cellData (s p) (s y) (s h) (s J) (s S) (s L) (s U) r)
  have ce := cell_body_at (Γ := Δ) (s p) (s y) (s h) (s J) (s S) (s L) (s U) r j
  have e := f.eqTrans (u.eqTrans ((qmul_congr w' v').eqTrans
    ((GaussianReciprocalHorner.qmul_associative c k q).eqTrans ((qmul_congr (.eqRefl c) ce).eqSymm.eqTrans m.eqSymm))))
  simpa only [s,j,Δ,d,r,c,X,M,Syn.shift,subst_foldData,subst_cellData,subst_contourStep,subst_entry,
    subst_pairT,PTm.subst_mul,two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using e

def cellCost (p y h S H A B : PTm n) : PTm n :=
  (kernelCost p y h S H*B)*A+(num 12*phaseBudget y h)*(B*B*unit p*unit p)

def cellDenominator (p S A : PTm n) : PTm n := (A*A)*(errorDenominator p S)

ipra_subst cellCost [RetainedLeftKernelMesh.kernelCost,RetainedLeftContourPowerMesh.powerCost,
  RetainedLeftKernelMesh.denominatorCost,RetainedRightContourKernelError.subst_phaseBudget,GaussianCoefficientNameBounds.subst_unit,GaussianNameBounds.subst_U]
ipra_subst cellDenominator [RetainedLeftContourPowerMesh.errorDenominator,GaussianCoefficientNameBounds.subst_unit]

private theorem cell_denominator_positive (p S A : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le one (cellDenominator p S A) :=
  positive_product _ _ (positive_product _ _ hA hA) (error_denominator_positive p S hS)

private theorem cell_distance (p y h J S L U K H r j A B : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hL : Γ ⊢[PRAAx] le L (two*S)) (hquarter : Γ ⊢[PRAAx] le S (num 4*L))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hj : Γ ⊢[PRAAx] lt j (K*(two*U)))
    (hylog : Γ ⊢[PRAAx] le (GaussianNameBounds.U logF y) S)
    (hYlog : Γ ⊢[PRAAx] le (GaussianNameBounds.U logF (y+h)) S)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (gap : Γ ⊢[PRAAx] le (A*RetainedHorizontalContourClearance.rootGapDenominator S r)
      (B*RetainedVerticalContourClearance.realGapNumerator J L S r)) :
    Γ ⊢[PRAAx] distanceBounded (cell p y h J (K*S) (K*L) (K*U) r j)
      (cell p y h J S L U r (quo j K)) (cellCost p y h S H A B) (cellDenominator p S A) := by
  let f := kernel p y h (K*L) (K*S) j (K*U)
  let c := kernel p y h L S (quo j K) U
  let u := reciprocal (qsub (centered J (K*L) (K*S) j (K*U)) r)
  let v := reciprocal (qsub (centered J L S (quo j K) U) r)
  let E := cellDenominator p S A
  let C := num 12*phaseBudget y h
  let D := errorDenominator p S
  let P := B*B*unit p*unit p
  let X := kernelCost p y h S H
  have hD := error_denominator_positive p S hS
  have hE := cell_denominator_positive p S A hS hA
  have kd := kernel_cell_distance p y h L S U K j H hy hh hS hK hL hquarter hU hj hylog hYlog
  have pd := pole_distance J L S U K j r A B hS hK hA hB gap
  have up : Γ ⊢[PRAAx] bounded u B A :=
    inverse_bound _ _ _ hA hB (factor_real_lower J (K*L) (K*S) j (K*U) r A B
      (positive_product _ _ hK hS) hB (scale_real_gap J L S r K A B gap))
  have rawFirst : Γ ⊢[PRAAx] bounded (qmul (qsub f c) u) (X*B) (D*A) :=
    bounded_product _ _ _ _ _ _ hD hA kd up
  have first : Γ ⊢[PRAAx] bounded (qmul (qsub f c) u) (X*B*A) E :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD hA) hE
      (le_of_eq_add (d := zero) (by dsimp only [E,cellDenominator,D]; ipra_ring)) rawFirst
  have rawSecond := distance_radius_scale (positive_product _ _ (positive_product _ _ hA hA) hS) (unit_positive p) pd
  have pd' : Γ ⊢[PRAAx] distanceBounded u v P E :=
    distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by dsimp only [E,cellDenominator,errorDenominator]; ipra_ring)
      (distance_radius_scale (positive_product _ _ (positive_product _ _ (positive_product _ _ hA hA) hS)
        (unit_positive p)) (unit_positive p) rawSecond)
  have cb := kernel_bound p y h L S (quo j K) U hy hh hS hquarter
  have second := GaussianRationalReciprocal.bounded_product_one_left hE cb pd'
  exact bound_congr (GaussianRationalPowerDifference.product_difference f c u v).eqSymm
    (.eqRefl _) (.eqRefl _)
    (GaussianRationalPowerDifference.bounded_sum_same _ _ _ _ _ hE first second)

private theorem contribution_distance (p y h J S L U K H R i A B : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hL : Γ ⊢[PRAAx] le L (two*S)) (hquarter : Γ ⊢[PRAAx] le S (num 4*L))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hylog : Γ ⊢[PRAAx] le (GaussianNameBounds.U logF y) S)
    (hYlog : Γ ⊢[PRAAx] le (GaussianNameBounds.U logF (y+h)) S)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hi : Γ ⊢[PRAAx] lt i (length R)) (hg : Γ ⊢[PRAAx] realGuard R J L S A B) :
    Γ ⊢[PRAAx] distanceBounded
      (rootContribution R (queryRows J (K*S) (K*L) (K*U)) (weightRows p y h (K*S) (K*L) (K*U)) (two*(K*U)) i)
      (rootContribution R (queryRows J S L U) (weightRows p y h S L U) (two*U) i)
      ((two*U)*cellCost p y h S H A B) (S*cellDenominator p S A) := by
  let r := entry R i
  let M := two*U
  let E := cellDenominator p S A
  let C := cellCost p y h S H A B
  let X := cellData p y h J (K*S) (K*L) (K*U) r
  let Y := cellData p y h J S L U r
  have hE := cell_denominator_positive p S A hS hA
  have hKS := positive_product _ _ hK hS
  have cells : Γ ⊢[PRAAx] cellDistances cellBody cellBody M K X Y C E := by
    refine .allI (.impI ?_)
    let s (z : PTm n) := Syn.shift z
    let j : PTm (n+1) := var 0
    let Δ := lt j (s K*(two*s U)) :: Γ.map Fm.shift
    have hL' : Δ ⊢[PRAAx] le (s L) (two*s S) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,two,ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero] using hL.shift.wk
    have hq' : Δ ⊢[PRAAx] le (s S) (num 4*s L) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,PTm.subst_num] using hquarter.shift.wk
    have hU' : Δ ⊢[PRAAx] le (s U) (s S*s H) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul] using hU.shift.wk
    have yl : Δ ⊢[PRAAx] le (GaussianNameBounds.U logF (s y)) (s S) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,GaussianNameBounds.subst_U] using hylog.shift.wk
    have Yl : Δ ⊢[PRAAx] le (GaussianNameBounds.U logF (s y+s h)) (s S) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,GaussianNameBounds.subst_U,PTm.subst_add] using hYlog.shift.wk
    have g : Δ ⊢[PRAAx] realGuard (s R) (s J) (s L) (s S) (s A) (s B) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_realGuard] using hg.shift.wk
    have hi' : Δ ⊢[PRAAx] lt (s i) (length (s R)) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_lt,subst_length] using hi.shift.wk
    have d := cell_distance (s p) (s y) (s h) (s J) (s S) (s L) (s U) (s K) (s H) (entry (s R) (s i)) j (s A) (s B)
      (Order.shift_one_le hy).wk (Order.shift_one_le hh).wk (Order.shift_one_le hS).wk (Order.shift_one_le hK).wk
      hL' hq' hU' Prf.hyp0 yl Yl (Order.shift_one_le hA).wk (Order.shift_one_le hB).wk
      (real_guard_at _ _ _ _ _ _ (s i) g hi')
    have f := cell_body_at (Γ := Δ) (s p) (s y) (s h) (s J) (s K*s S) (s K*s L) (s K*s U) (entry (s R) (s i)) j
    have c := cell_body_at (Γ := Δ) (s p) (s y) (s h) (s J) (s S) (s L) (s U) (entry (s R) (s i)) (quo j (s K))
    simpa only [s,j,Δ,C,E,X,Y,M,r,Syn.shift,PTm.subst_mul,subst_cellCost,subst_cellDenominator,
      subst_cellData,subst_entry,two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      distance_congr f.eqSymm c.eqSymm (.eqRefl _) (.eqRefl _) d
  have raw := fine_coarse_sum cellBody cellBody M K X Y C E hK hE cells
  have weighted := distance_mul_left hKS hE (step_bound (K*S) hKS) raw
  have e₀ := contribution_exact (Γ := Γ) p y h J (K*S) (K*L) (K*U) R i
  have e₁ := contribution_exact (Γ := Γ) p y h J S L U R i
  have m : Γ ⊢[PRAAx] K*M ≐ two*(K*U) := by dsimp only [M]; ipra_ring
  have f := e₀.eqTrans (qmul_congr (.eqRefl _) (sum_index_congr cellBody m.eqSymm (.eqRefl X)))
  have c := (GaussianReciprocalHorner.qmul_associative (contourStep (K*S)) (naturalPoint K) (sum cellBody M Y)).eqSymm.eqTrans
    ((qmul_congr (step_scaled S K hS hK) (.eqRefl _)).eqTrans e₁.eqSymm)
  have out := distance_congr f.eqSymm c (one_mul _) (.eqRefl _) weighted
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hKS hE) (positive_product _ _ hS hE)
    (le_of_eq_add (d := zero) (by dsimp only [M,C,E]; ipra_ring)) out

theorem real_guard_scale (R J S L K A B : PTm n) (h : Γ ⊢[PRAAx] realGuard R J L S A B) :
    Γ ⊢[PRAAx] realGuard R J (K*L) (K*S) A B := by
  refine .allI (.impI ?_)
  let s (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  have g : Δ ⊢[PRAAx] realGuard (s R) (s J) (s L) (s S) (s A) (s B) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_realGuard] using h.shift.wk
  simpa only [Δ,s,i,Syn.shift,PTm.subst_mul] using
    scale_real_gap (s J) (s L) (s S) (entry (s R) i) (s K) (s A) (s B)
      (real_guard_at _ _ _ _ _ _ i g Prf.hyp0)

private theorem fold_distance (p y h J S L U K H R A B : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hL : Γ ⊢[PRAAx] le L (two*S)) (hq : Γ ⊢[PRAAx] le S (num 4*L))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hylog : Γ ⊢[PRAAx] le (GaussianNameBounds.U logF y) S)
    (hYlog : Γ ⊢[PRAAx] le (GaussianNameBounds.U logF (y+h)) S)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) (hg : Γ ⊢[PRAAx] realGuard R J L S A B) :
    Γ ⊢[PRAAx] distanceBounded
      (perRootFold R (queryRows J (K*S) (K*L) (K*U)) (weightRows p y h (K*S) (K*L) (K*U)) (two*(K*U)))
      (perRootFold R (queryRows J S L U) (weightRows p y h S L U) (two*U))
      (length R*((two*U)*cellCost p y h S H A B)) (S*cellDenominator p S A) := by
  let X := pairT (two*(K*U)) (foldData R (queryRows J (K*S) (K*L) (K*U)) (weightRows p y h (K*S) (K*L) (K*U)))
  let Y := pairT (two*U) (foldData R (queryRows J S L U) (weightRows p y h S L U))
  have hE := cell_denominator_positive p S A hS hA
  refine sum_distance (columnSumBody rootCell) (columnSumBody rootCell) (length R) X Y _ _
    (positive_product _ _ hS hE) (.allI (.impI ?_))
  let s (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  have hL' : Δ ⊢[PRAAx] le (s L) (two*s S) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,two,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hL.shift.wk
  have hq' : Δ ⊢[PRAAx] le (s S) (num 4*s L) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,PTm.subst_num] using hq.shift.wk
  have hU' : Δ ⊢[PRAAx] le (s U) (s S*s H) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul] using hU.shift.wk
  have yl : Δ ⊢[PRAAx] le (GaussianNameBounds.U logF (s y)) (s S) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,GaussianNameBounds.subst_U] using hylog.shift.wk
  have Yl : Δ ⊢[PRAAx] le (GaussianNameBounds.U logF (s y+s h)) (s S) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,GaussianNameBounds.subst_U,PTm.subst_add] using hYlog.shift.wk
  have g : Δ ⊢[PRAAx] realGuard (s R) (s J) (s L) (s S) (s A) (s B) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_realGuard] using hg.shift.wk
  have d := contribution_distance (s p) (s y) (s h) (s J) (s S) (s L) (s U) (s K) (s H) (s R) i (s A) (s B)
    (Order.shift_one_le hy).wk (Order.shift_one_le hh).wk (Order.shift_one_le hS).wk (Order.shift_one_le hK).wk
    hL' hq' hU' yl Yl (Order.shift_one_le hA).wk (Order.shift_one_le hB).wk Prf.hyp0 g
  have e (u v w : PTm (n+1)) := column_sum_at (Γ := Δ) rootCell i (two*w)
    (foldData (s R) (queryRows (s J) u v w) (weightRows (s p) (s y) (s h) u v w))
  simpa only [termsDistance,s,i,Δ,X,Y,Syn.shift,subst_length,subst_foldData,subst_pairT,subst_queryRows,
    subst_weightRows,subst_cellCost,subst_cellDenominator,PTm.subst_mul,two,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
    distance_congr (e (s K*s S) (s K*s L) (s K*s U)).eqSymm (e (s S) (s L) (s U)).eqSymm
      (.eqRefl _) (.eqRefl _) d

/-- The original upward left quotient has a finite object error bound
under a positive common refinement. All rows and root multiplicities
are those of the two literal selected meshes. -/
theorem left_quotient_refines (p y h q ordinal J k S L U K H A B : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hL : Γ ⊢[PRAAx] le L (two*S)) (hq : Γ ⊢[PRAAx] le S (num 4*L))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hylog : Γ ⊢[PRAAx] le (GaussianNameBounds.U logF y) S)
    (hYlog : Γ ⊢[PRAAx] le (GaussianNameBounds.U logF (y+h)) S)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hg : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] realGuard (roots (sndT T) q (fstT T) J k) J L S A B) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    Γ ⊢[PRAAx] distanceBounded
      (quotientSample p y h q ordinal J k (K*S) (K*L) (K*U)) (quotientSample p y h q ordinal J k S L U)
      (length R*((two*U)*cellCost p y h S H A B)) (S*cellDenominator p S A) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  have d := fold_distance p y h J S L U K H R A B hy hh hS hK hL hq hU hylog hYlog hA hB hg
  have hc := left_denominator_guard q ordinal J k S L U A B hS hA hB hs hg
  have hf := left_denominator_guard q ordinal J k (K*S) (K*L) (K*U) A B
    (positive_product _ _ hK hS) hA hB hs (real_guard_scale R J S L K A B hg)
  have f := retained_fold_eq_of_guard q ordinal J k _ (weightRows p y h (K*S) (K*L) (K*U)) _ hs hf
  have c := retained_fold_eq_of_guard q ordinal J k _ (weightRows p y h S L U) _ hs hc
  exact distance_congr f.eqSymm c.eqSymm (.eqRefl _) (.eqRefl _) d

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourMeshRefinement
