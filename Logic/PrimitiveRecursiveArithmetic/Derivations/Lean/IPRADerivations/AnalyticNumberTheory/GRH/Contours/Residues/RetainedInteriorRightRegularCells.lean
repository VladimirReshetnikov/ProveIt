import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorRegularCells
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightKernelAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRegularContourColumns

/-! # The literal right window and the stored regular quotient -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorRightRegularCells

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_le_of)
open ComplexLogarithmRemainder (code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values)
open GaussianRationalHorner (qmul evaluate canonical ofGaussian ofGaussian_represents
  ofGaussian_canonical canonical_unique represents_congr)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalL1 (rawDen)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalReconstruction (evaluate_congr)
open GaussianRationalSumSegments (segment_lookup)
open RetainedHorizontalContourGeometry (point centered)
open RetainedHorizontalContourKernel (kernel)
open RetainedExteriorPoleRectangleGeometry (vertical_distance vertical_displacement)
open RetainedInteriorRootSquare (strictInterior)
open RetainedInteriorRegularCells (storedRegular weighted_cell)
open RetainedInteriorWeightedPole (window_query)
open RetainedRightContourPrecision (windowQueries)
open RetainedRegularContourColumns (windowWeights)
open RetainedRightContourRootSum (contourStep)
open RetainedRectangleResidueSampling (rootKernel)
open RetainedRectanglePhysicalBounds (point_radius)
open RetainedKernelNumeratorPolynomial (requiredClock)
open RetainedKernelSyntheticRegular (sampleGuard)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRightKernelAgreement (kernel_at_right)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ordinate_translation (X : ZT n) (S H U j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H)) :
    let a := monus (S*H) U
    Γ ⊢[PRAAx] ofGaussian (code X (⟨a+j,S*H⟩ : ZT n)) S ≐
      ofGaussian (code X (⟨j,U⟩ : ZT n)) S := by
  let a := monus (S*H) U
  let A := code X (⟨a+j,S*H⟩ : ZT n)
  let B := code X (⟨j,U⟩ : ZT n)
  have E : Γ ⊢[PRAAx] GaussianRootAlgebra.equal A B := by
    apply equal_of_values
    · simp only [A,B,eval_re_code]
    · dsimp only [A,B]
      rw [eval_im_code,eval_im_code]
      simp only [ZT.toZ]
      have h := natEq (eq_add_of_le hU)
      change Groth.ι (Q.mk Γ (S*H)) = Groth.ι (Q.mk Γ (U+a)) at h
      simp only [Q.mk_mul,Q.mk_add,map_mul,map_add] at h
      try ipra_simps
      linear_combination -h
  exact canonical_unique _ _ B S (ofGaussian_canonical _ _ hS) (ofGaussian_canonical _ _ hS) hS
    (represents_congr (.eqRefl _) E (.eqRefl _) (ofGaussian_represents A S hS)) (ofGaussian_represents B S hS)

theorem window_weight_at (K y h S H U j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H)) (hj : Γ ⊢[PRAAx] lt j (two*U)) :
    let a := monus (S*H) U
    Γ ⊢[PRAAx] entry (windowWeights K y h S H U) j ≐
      qmul (contourStep S) (kernel K y h (two*S) S (a+j) (S*H)) := by
  let a := monus (S*H) U
  have endp : Γ ⊢[PRAAx] le (a+two*U) (RetainedRightContourRootSum.rowCount S H) := by
    apply le_of_eq_add (d:=a)
    unfold RetainedRightContourRootSum.rowCount
    exact (congrMul (.eqRefl _) (eq_add_of_le hU)).eqTrans (by ipra_ring)
  have hj' : Γ ⊢[PRAAx] lt (a+j) (RetainedRightContourRootSum.rowCount S H) :=
    le_trans (le_congr (add_succ a j) (.eqRefl _) (add_le_add_left a hj)) endp
  have weight := (segment_lookup _ _ _ _ hj).eqTrans (RetainedRightContourRootSum.weight_lookup K y h S H (a+j) hj')
  exact weight.eqTrans (qmul_congr (.eqRefl _) (kernel_at_right K y h S H (a+j) hS))

/-- The actual right-window column compares at the same row to the
stored synthetic quotient without replacing the original special sampler. -/
theorem right_cell (p K B y h J S₀ L₀ U₀ H R i S U H₀ j G E : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hB : Γ ⊢[PRAAx] le (y+h) (unit B))
    (hS₀ : Γ ⊢[PRAAx] le one S₀) (hL₀ : Γ ⊢[PRAAx] le S₀ (num 4*L₀))
    (hU₀ : Γ ⊢[PRAAx] le U₀ (S₀*H))
    (hi : Γ ⊢[PRAAx] strictInterior J S₀ L₀ U₀ (entry R i))
    (hr : Γ ⊢[PRAAx] canonical (entry R i))
    (hK : Γ ⊢[PRAAx] le (requiredClock p B (H+two) (rawDen (entry R i))) K)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H)) (hU' : Γ ⊢[PRAAx] le U (S*H₀))
    (hj : Γ ⊢[PRAAx] lt j (two*U))
    (hclock : Γ ⊢[PRAAx] le (requiredClock p B (H+two) S) K)
    (hG : Γ ⊢[PRAAx] le one G) (hE : Γ ⊢[PRAAx] le one E)
    (gap : Γ ⊢[PRAAx] lower (qsub (centered J (two*S) S j U) (entry R i)) G E) :
    let r := entry R i
    let W := windowWeights K y h S H₀ U
    let V := windowQueries J S H₀ U
    Γ ⊢[PRAAx] distanceBounded
      (qmul (qsub (entry W j) (qmul (contourStep S) (rootKernel K y h J r))) (reciprocal (qsub (entry V j) r)))
      (ap3 RetainedPolynomialContourCells.verticalF j (two*S) (RetainedPolynomialContourCells.data
        (storedRegular p B H y h J r) S U)) (num 166*E*phaseBudget y h) (S*(G*unit p)) := by
  let r := entry R i
  let δ := contourStep S
  let x := two*S
  let a := monus (S*H₀) U
  let k := a+j
  let b := S*H₀
  let C := storedRegular p B H y h J r
  have eu : Γ ⊢[PRAAx] a+U ≐ b := (add_comm _ _).eqTrans (eq_add_of_le hU').eqSymm
  have im0 : Γ ⊢[PRAAx] le b (k+U) :=
    le_congr eu (by dsimp [k]; ipra_ring) (le_add_right (a+U) j)
  have im1 : Γ ⊢[PRAAx] le k (b+U) :=
    le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] a+two*U ≐ (a+U)+U).eqTrans
      (congrAdd eu (.eqRefl U))) (add_le_add_left a (le_of_lt hj))
  have bnd : Γ ⊢[PRAAx] le (ad b k) U := ad_le_of im0 im1
  have im : Γ ⊢[PRAAx] le (ad b k) (S*H) := le_trans bnd hU
  have cap : Γ ⊢[PRAAx] le (x+S) ((H+num 3)*S) :=
    le_congr (by dsimp [x]; ipra_ring) (.eqRefl _) (mul_le_mul_right S (le_add_left (num 3) H))
  have low : Γ ⊢[PRAAx] le S (num 4*x) := le_of_eq_add (d:=num 7*S) (by dsimp [x]; ipra_ring)
  have norm : Γ ⊢[PRAAx] bounded (point x S k b) (H+two) one :=
    point_radius x S k b (H+two) hS (le_congr (.eqRefl _) (by dsimp [x]; ipra_ring) (add_le_add₂ (le_refl x) im))
  have im' : Γ ⊢[PRAAx] le (ad b k) ((H+num 3)*S) :=
    le_trans im (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_right S (le_add_right H (num 3))))
  have q : Γ ⊢[PRAAx] sampleGuard p K B (H+two) (H+num 3) x S k b :=
    .andI hS (.andI low (.andI (le_refl _) (.andI cap (.andI im' (.andI norm hclock)))))
  have moved : Γ ⊢[PRAAx] centered J x S k b ≐ centered J x S j U :=
    ordinate_translation (⟨x,S*QuarticTaylorCoefficientProgram.anchor J⟩ : ZT n) S H₀ U j hS hU'
  have phys : Γ ⊢[PRAAx] point x S k b ≐ point x S j U :=
    ordinate_translation (ZT.ofNat x) S H₀ U j hS hU'
  have apart := lower_congr (qsub_congr moved.eqSymm (.eqRefl r)) (.eqRefl _) (.eqRefl _) gap
  have dh : Γ ⊢[PRAAx] bounded δ one S :=
    bound_congr (vertical_displacement x S j U hS) (.eqRefl _) (.eqRefl _) (vertical_distance x S j U hS)
  have d := weighted_cell p K B y h J S₀ L₀ U₀ H r x S k b δ G E hy hh hB hS₀ hL₀ hU₀ hi hr hK q dh hG hE apart
  have weight := window_weight_at K y h S H₀ U j hS hU' hj
  have z := (window_query J S H₀ U j hS hU' hj).eqTrans moved.eqSymm
  have re : Γ ⊢[PRAAx] reciprocal (qsub (entry (windowQueries J S H₀ U) j) r) ≐
      reciprocal (qsub (centered J x S k b) r) := by
    ipra_congr (reciprocal (qsub (var 0) (var 1)) : PTm 2) with [z,.eqRefl r]
  have exactCell := qmul_congr (qsub_congr weight (.eqRefl (qmul δ (rootKernel K y h J r)))) re
  have target := (qmul_congr (.eqRefl δ) (evaluate_congr (.eqRefl C) phys)).eqTrans
    (RetainedPolynomialContourCells.vertical_at x j C S U).eqSymm
  exact distance_congr exactCell.eqSymm target (.eqRefl _) (.eqRefl _) d

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorRightRegularCells
