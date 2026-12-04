import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftLowBinNumerator
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftReportCellTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourFold
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftPowerAmplitude
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelDenominatorPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourKernelError

/-! Use the actual smoothing point to recover the three report weight branches. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftKernelBinBounds

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open ComplexLogarithmRemainder (code normSq)
open GaussianRationalHorner (qmul qmul_canonical positive_product ofGaussian_represents)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalLowerBounds (lower lower_from_representation inverse_bound reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical bounded_product bound_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open RetainedHorizontalContourGeometry (point subst_point kernelDenominator point_im_lower_of_le kernel_denominator_bin_lower point_norm_sq)
open RetainedHorizontalContourKernel (kernel subst_kernel)
open RetainedHorizontalCostSample (roundedNumerator)
open RetainedHorizontalMarkedResidual (height_mesh_positive safety_positive)
open RetainedHorizontalPassingMark (valueRounding)
open RetainedHorizontalReturnedCost (rounded_reciprocal_bound)
open RetainedKernelDividedDifference (numerator)
open RetainedKernelDenominatorPolynomial (reciprocal_kernel_product)
open RetainedLeftPowerAmplitude (ceilingNumerator ceiling_eighth_enclosure refined_left_abscissa_cap)
open RetainedLeftLowBinNumerator (numerator_linear_bound)
open RetainedLeftBinWeights (weightNumerator weightDenominator weight_denominator_positive
  weight_numerator_at_zero weight_numerator_below weight_numerator_above)
open RetainedLeftContourFold (queryRows weightRows weight_lookup)
open RetainedLeftReportCellTransport (reportIndex actual_left_report_ordinate actual_left_report_cell actual_left_pole_lower)
open RetainedRealKernelPrecision (point_real_lower)
open RetainedRectangleRootSelection (heightNumerator leftNumerator meshDenominator)
open RetainedRightContourKernelError (contour_step_bound)
open RetainedRightContourRootSum (contourStep rootCell foldData cell_at)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedVerticalContourClearance (realGuard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The part of the actual smoothing sample after canceling its physical
point denominator. It is the quantity to estimate in the first two branches. -/
def firstNumerator (p y h L S a b : PTm n) : PTm n :=
  qmul (kernel p y h L S a b) (point L S a b)

ipra_subst firstNumerator [subst_kernel,subst_point]

/-- At the original positive-real-part query, the first numerator has
exactly the remaining two factors of the smoothing denominator. -/
theorem first_numerator_eq_reduced (p y h L S a b : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hL : Γ ⊢[PRAAx] le S (num 4*L)) :
    Γ ⊢[PRAAx] firstNumerator p y h L S a b ≐ qmul (numerator p y h L S a b)
      (qmul (reciprocal (point h one zero zero)) (reciprocal (point (L+S) S a b))) := by
  let z := point L S a b
  let u := reciprocal (point h one zero zero)
  let r := reciprocal z
  let t := reciprocal (point (L+S) S a b)
  let N := numerator p y h L S a b
  have four : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have zReal := point_real_lower (Γ := Γ) L S a b one (num 4) hS four
    (le_congr (one_mul _).eqSymm (.eqRefl _) hL)
  have zInv := (qmul_commutative (Γ := Γ) r z).eqTrans (reciprocal_identity_of_lower z one (num 4)
    (le_refl one) four zReal)
  have cancel : Γ ⊢[PRAAx] qmul (qmul r t) z ≐ t :=
    (qmul_associative r t z).eqTrans ((qmul_congr (.eqRefl _) (qmul_commutative t z)).eqTrans
      ((qmul_associative r z t).eqSymm.eqTrans ((qmul_congr zInv (.eqRefl _)).eqTrans
        ((qmul_commutative _ _).eqTrans (qmul_one_right t (reciprocal_canonical _))))))
  have unfoldK : Γ ⊢[PRAAx] kernel p y h L S a b ≐ qmul N (qmul u (qmul r t)) :=
    qmul_congr (.eqRefl N) (reciprocal_kernel_product h L S a b hh hS hL)
  exact (qmul_congr unfoldK (.eqRefl z)).eqTrans
    ((qmul_associative N (qmul u (qmul r t)) z).eqTrans
      (qmul_congr (.eqRefl N) ((qmul_associative u (qmul r t) z).eqTrans
        (qmul_congr (.eqRefl u) cancel))))

/-- The endpoint difference budget uses the real part and the ordinate
jointly in the shifted denominator, keeping the first two bin weights at 2. -/
theorem first_numerator_of_linear_budget (p y h L S a b C D : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hL : Γ ⊢[PRAAx] le S (num 4*L)) (hD : Γ ⊢[PRAAx] le one D)
    (budget : Γ ⊢[PRAAx] bounded (numerator p y h L S a b)
      (h*C*(num 72*S+num 45*ad a b)) (num 40*S*D)) :
    Γ ⊢[PRAAx] bounded (firstNumerator p y h L S a b) (two*C) D := by
  let v := ad a b
  let x := L+S
  let G := num 72*S+num 45*v
  let B := num 80*S
  let W := num 40*S*D
  let g := code (ZT.ofNat x) (⟨a,b⟩ : ZT n)
  have h80 : Γ ⊢[PRAAx] le one (num 80) := Common.one_le_succ (num 79)
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ h80 hS
  have hW : Γ ⊢[PRAAx] le one W :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 39)) hS) hD
  have hG : Γ ⊢[PRAAx] le one G :=
    le_trans (positive_product _ _ (Common.one_le_succ (num 71)) hS) (le_add_right _ _)
  have square : Γ ⊢[PRAAx] le (G*G) ((num 100*S)*(num 100*S)+num 80*num 80*(v*v)) := by
    refine le_of_eq_add (d := num 3240*(ad S v*ad S v)+num 1576*(S*S)+num 1135*(v*v)) ?_
    dsimp only [G]
    ipra_lc -3240 * natEq (LeanProofs.IPRA.Probability.Variance.ad_sq (Γ := Γ) S v)
  have real : Γ ⊢[PRAAx] le (num 100*S) (num 80*x) :=
    le_congr (by ipra_ring) (by dsimp only [x]; ipra_ring)
      (add_le_add_left (num 80*S) (mul_le_mul_left (num 20) hL))
  have realSq := Common.mul_le_mul real real
  have normCompare : Γ ⊢[PRAAx] le (G*G*(S*S)) (B*B*normSq g) :=
    le_congr (.eqRefl _)
      ((by dsimp only [B]; ipra_ring : Γ ⊢[PRAAx]
        (((num 80*x)*(num 80*x)+num 80*num 80*(v*v))*(S*S)) ≐
          B*B*(x*x+v*v)).eqTrans (congrMul (.eqRefl _) (point_norm_sq x a b).eqSymm))
      (mul_le_mul_right (S*S) (le_trans square
        (add_le_add_right (num 80*num 80*(v*v)) realSq)))
  have shiftLower := lower_from_representation (point x S a b) g S G B hS hB
    (ofGaussian_represents _ _ hS) normCompare
  have hLower := point_real_lower (Γ := Γ) h one zero zero h one (le_refl one)
    (le_refl one) (le_congr (Common.mul_one_right h).eqSymm (one_mul h).eqSymm (le_refl h))
  have invs := bounded_product _ _ _ _ _ _ hh hG
    (inverse_bound _ h one hh (le_refl one) hLower) (inverse_bound _ G B hG hB shiftLower)
  have denominatorPos := positive_product _ _ hW (positive_product _ _ hh hG)
  have reduced := bounded_product _ _ _ _ _ _ hW (positive_product _ _ hh hG) budget invs
  exact bound_congr (first_numerator_eq_reduced p y h L S a b hh hS hL).eqSymm
    (.eqRefl _) (.eqRefl _) (bounded_radius_mono _ _ _ _ _ denominatorPos hD
      (le_congr (.eqRefl _) (by dsimp only [W,B,G,v]; ipra_ring) (le_refl _)) reduced)

private theorem first_recovers_kernel (p y h L S a b : PTm n)
    (pos : Γ ⊢[PRAAx] lower (point L S a b) one (num 4)) :
    Γ ⊢[PRAAx] qmul (firstNumerator p y h L S a b) (reciprocal (point L S a b)) ≐
      kernel p y h L S a b := by
  let f := kernel p y h L S a b
  let z := point L S a b
  let q := reciprocal z
  have zInv := reciprocal_identity_of_lower z one (num 4) (le_refl one) (Common.one_le_succ (num 3)) pos
  exact (qmul_associative f z q).eqTrans ((qmul_congr (.eqRefl _) zInv).eqTrans
    (qmul_one_right f (qmul_canonical _ _)))

/-- The inverse-square weight uses the endpoint numerator bound alone. -/
theorem kernel_le_high_bin_weight (p y h L S a b J H j C D : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hJ : Γ ⊢[PRAAx] le j J) (height : Γ ⊢[PRAAx] le (S*j) (ad a b))
    (pos : Γ ⊢[PRAAx] le one j) (high : Γ ⊢[PRAAx] le H j)
    (tail : Γ ⊢[PRAAx] bounded (numerator p y h L S a b) (h*(num 4*H*C)) D) :
    Γ ⊢[PRAAx] bounded (kernel p y h L S a b)
      (C*weightNumerator J H j) (D*weightDenominator J) := by
  let E := weightDenominator J
  let w := weightNumerator J H j
  let R := h*(j*j)
  let N := h*(num 4*H*C)
  let div := kernelDenominator h L S a b
  have hE : Γ ⊢[PRAAx] le one (D*E) := positive_product _ _ hD (weight_denominator_positive J)
  have rPos : Γ ⊢[PRAAx] le one R := positive_product _ _ hh (positive_product _ _ pos pos)
  have wEq : Γ ⊢[PRAAx] (j*j)*w ≐ (num 4*H)*E := weight_numerator_above J H j pos high hJ
  have inv := inverse_bound div R one rPos (le_refl one)
    (kernel_denominator_bin_lower h L S a b j hS height)
  have A₂ : Γ ⊢[PRAAx] bounded (kernel p y h L S a b) (N*one) (D*R) :=
    bounded_product _ _ _ _ _ _ hD rPos tail inv
  have cross : Γ ⊢[PRAAx] (N*one)*(D*E) ≐ (C*w)*(D*R) := by
    refine (by dsimp only [N]; ipra_ring : Γ ⊢[PRAAx] (N*one)*(D*E) ≐ (h*C*D)*((num 4*H)*E)).eqTrans ?_
    exact (congrMul (.eqRefl _) wEq.eqSymm).eqTrans (by dsimp only [R]; ipra_ring)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD rPos) hE
    (le_congr (.eqRefl _) cross (le_refl _)) A₂

/-- Convert the two numerator estimates at a physical sample to the
original three-branch weight, using the report's encoded factorial scale. -/
theorem kernel_le_bin_weight (p y h L S a b J H j C D : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hL : Γ ⊢[PRAAx] le S (num 4*L)) (hD : Γ ⊢[PRAAx] le one D)
    (hJ : Γ ⊢[PRAAx] le j J) (height : Γ ⊢[PRAAx] le (S*j) (ad a b))
    (first : Γ ⊢[PRAAx] bounded (firstNumerator p y h L S a b) (two*C) D)
    (tail : Γ ⊢[PRAAx] bounded (numerator p y h L S a b) (h*(num 4*H*C)) D) :
    Γ ⊢[PRAAx] bounded (kernel p y h L S a b) (C*weightNumerator J H j) (D*weightDenominator J) := by
  let f := kernel p y h L S a b
  let z := point L S a b
  let E := weightDenominator J
  let w := weightNumerator J H j
  have hE : Γ ⊢[PRAAx] le one (D*E) := positive_product _ _ hD (weight_denominator_positive J)
  have four : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have zReal : Γ ⊢[PRAAx] lower z one (num 4) :=
    point_real_lower L S a b one (num 4) hS four (le_congr (one_mul _).eqSymm (.eqRefl _) hL)
  have recovered := first_recovers_kernel p y h L S a b zReal
  refine .orE (zero_or_succ j) ?_ ?_
  · let Δ := (j ≐ zero) :: Γ
    have fixed : Δ ⊢[PRAAx] w ≐ num 8*E := weight_numerator_at_zero J H j .hyp0
    have inv := inverse_bound (Γ := Δ) z one (num 4) (le_refl one) four.wk zReal.wk
    have A₀ : Δ ⊢[PRAAx] bounded f ((two*C)*num 4) (D*one) :=
      bound_congr recovered.wk (.eqRefl _) (.eqRefl _)
        (bounded_product _ _ _ _ _ _ hD.wk (le_refl one) first.wk inv)
    have cross : Δ ⊢[PRAAx] ((two*C)*num 4)*(D*E) ≐ (C*w)*(D*one) := by
      refine (by ipra_ring : Δ ⊢[PRAAx] ((two*C)*num 4)*(D*E) ≐ (C*D)*(num 8*E)).eqTrans ?_
      exact (congrMul (.eqRefl _) fixed.eqSymm).eqTrans (by ipra_ring)
    exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD.wk (le_refl one)) hE.wk
      (le_congr (.eqRefl _) cross (le_refl _)) A₀
  · let Δ := (j ≐ succ (pred j)) :: Γ
    have pos : Δ ⊢[PRAAx] le one j := Common.one_le_of_pos .hyp0
    refine .orE (Γ := Δ) (lt_or_le j H) ?_ ?_
    · let D₁ := lt j H :: Δ
      have wEq : D₁ ⊢[PRAAx] j*w ≐ two*E := weight_numerator_below J H j pos.wk .hyp0 hJ.wk.wk
      have zHeight : D₁ ⊢[PRAAx] lower z j one :=
        point_im_lower_of_le L S a b j one hS.wk.wk (le_refl one)
          (le_congr (mul_comm _ _) (one_mul _).eqSymm height.wk.wk)
      have inv := inverse_bound z j one pos.wk (le_refl one) zHeight
      have A₁ : D₁ ⊢[PRAAx] bounded f ((two*C)*one) (D*j) :=
        bound_congr recovered.wk.wk (.eqRefl _) (.eqRefl _)
          (bounded_product _ _ _ _ _ _ hD.wk.wk pos.wk first.wk.wk inv)
      have cross : D₁ ⊢[PRAAx] ((two*C)*one)*(D*E) ≐ (C*w)*(D*j) := by
        refine (by ipra_ring : D₁ ⊢[PRAAx] ((two*C)*one)*(D*E) ≐ (C*D)*(two*E)).eqTrans ?_
        exact (congrMul (.eqRefl _) wEq.eqSymm).eqTrans (by ipra_ring)
      exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD.wk.wk pos.wk) hE.wk.wk
        (le_congr (.eqRefl _) cross (le_refl _)) A₁
    · exact kernel_le_high_bin_weight p y h L S a b J H j C D
        hh.wk.wk hS.wk.wk hD.wk.wk hJ.wk.wk height.wk.wk pos.wk Prf.hyp0 tail.wk.wk

/-- Apply the weight conversion to the literal refined left query and its
computed signed report index. The original mesh ensures the required real
lower bound and the index stays in the factorial denominator range. -/
theorem actual_left_kernel_le_bin_weight (p y h J H R N a b A j C D : PTm n) (top : Bool)
    (hh : Γ ⊢[PRAAx] le one h) (hD : Γ ⊢[PRAAx] le one D)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (side : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] if top then le U j else le j U)
    (first : let Q := reportHeightDivisions R
      let U := A*heightNumerator J N Q b
      let S := A*meshDenominator N Q
      let L := A*leftNumerator N Q a
      Γ ⊢[PRAAx] bounded (firstNumerator p y h L S j U) (two*C) D)
    (tail : let Q := reportHeightDivisions R
      let U := A*heightNumerator J N Q b
      let S := A*meshDenominator N Q
      let L := A*leftNumerator N Q a
      Γ ⊢[PRAAx] bounded (numerator p y h L S j U) (h*(num 4*H*C)) D) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let U := A*heightNumerator J N Q b
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let t := quo (reportIndex F j U top) Q
    Γ ⊢[PRAAx] bounded (kernel p y h L S j U) (C*weightNumerator J H t) (D*weightDenominator J) ⋏
      bounded (entry (weightRows p y h S L U) j) (C*weightNumerator J H t) (S*(D*weightDenominator J)) := by
  intro Q F U S L t
  have hS : Γ ⊢[PRAAx] le one S :=
    positive_product _ _ hA (positive_product _ _
      (positive_product _ _ (Common.one_le_succ (num 7)) hN) (height_mesh_positive R))
  have hL : Γ ⊢[PRAAx] le S (num 4*L) :=
    le_congr (by dsimp only [S,meshDenominator]; ipra_ring) (by dsimp only [L,leftNumerator]; ipra_ring)
      (mul_le_mul_left (num 4*(A*Q)) (le_add_right (two*N) a))
  have hi := Common.le_of_lt_succ (actual_left_report_cell J R N a b A j top hA hN hb hj side).andE₁
  have height := (actual_left_report_ordinate J R N b A j top hA hN side).andE₁
  have bound := kernel_le_bin_weight p y h L S j U J H t C D hh hS hL hD hi height first tail
  have row : Γ ⊢[PRAAx] entry (weightRows p y h S L U) j ≐ qmul (contourStep S) (kernel p y h L S j U) :=
    weight_lookup p y h S L U j hj
  exact .andI bound (bound_congr row.eqSymm (one_mul _) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ hS (positive_product _ _ hD (weight_denominator_positive J))
      (contour_step_bound S hS) bound))

/-- The original weighted high-bin row is paid at the computed
three-eighths amplitude scale. -/
theorem actual_left_high_bin_weight (p k y h J H R N a b A j : PTm n) (top : Bool)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (side : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] if top then le U j else le j U)
    (high : let Q := reportHeightDivisions R
      let U := A*heightNumerator J N Q b
      let t := quo (reportIndex (A*(num 8*N)) j U top) Q
      Γ ⊢[PRAAx] le one t ⋏ le H t)
    (hsmall : Γ ⊢[PRAAx] le (num 8*h) y) (hH : Γ ⊢[PRAAx] le y (h*H))
    (hp : Γ ⊢[PRAAx] le (num 3) p) :
    let Q := reportHeightDivisions R
    let U := A*heightNumerator J N Q b
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let t := quo (reportIndex (A*(num 8*N)) j U top) Q
    let C := RetainedLeftPowerAmplitude.ceilingNumerator k y
    let D := GaussianCoefficientNameBounds.unit k
    Γ ⊢[PRAAx] bounded (kernel p y h L S j U) (C*weightNumerator J H t) (D*weightDenominator J) ⋏
      bounded (entry (weightRows p y h S L U) j) (C*weightNumerator J H t) (S*(D*weightDenominator J)) := by
  intro Q U S L t C D
  have hQ := height_mesh_positive (Γ := Γ) R
  have hD := GaussianCoefficientNameBounds.unit_positive (Γ := Γ) k
  have hS : Γ ⊢[PRAAx] le one S := positive_product _ _ hA
    (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) hQ)
  have hi := Common.le_of_lt_succ (actual_left_report_cell J R N a b A j top hA hN hb hj side).andE₁
  have height := (actual_left_report_ordinate J R N b A j top hA hN side).andE₁
  have tail := RetainedLeftPowerAmplitude.refined_numerator_bound_at_ceiling p k y h N Q A a j U H
    hy hN hQ hA ha hsmall hH hp
  have bound := kernel_le_high_bin_weight p y h L S j U J H t C D hh hS hD hi height high.andE₁ high.andE₂ tail
  have row := weight_lookup (Γ := Γ) p y h S L U j hj
  exact .andI bound (bound_congr row.eqSymm (one_mul _) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ hS (positive_product _ _ hD (weight_denominator_positive J))
      (contour_step_bound S hS) bound))

/-- The original low-bin row has the computed three-eighths amplitude
scale. The floor of the report ordinate supplies the phase guard and the
single dyadic clock covers both radial and phase rounding. -/
theorem actual_left_low_bin_weight (p k y h J H R N a b A j : PTm n) (top : Bool)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (side : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] if top then le U j else le j U)
    (low : let Q := reportHeightDivisions R
      let U := A*heightNumerator J N Q b
      Γ ⊢[PRAAx] lt (quo (reportIndex (A*(num 8*N)) j U top) Q) H)
    (hsmall : Γ ⊢[PRAAx] le (num 8*h) y) (hH : Γ ⊢[PRAAx] le H h)
    (hscale : Γ ⊢[PRAAx] le y (h*H)) (hp : Γ ⊢[PRAAx] le (num 3) p)
    (clock : Γ ⊢[PRAAx] le (num 64*pw (y+h) (num 3)) (unit p)) :
    let Q := reportHeightDivisions R
    let U := A*heightNumerator J N Q b
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let t := quo (reportIndex (A*(num 8*N)) j U top) Q
    let C := ceilingNumerator k y
    let D := unit k
    Γ ⊢[PRAAx] bounded (kernel p y h L S j U) (C*weightNumerator J H t) (D*weightDenominator J) ⋏
      bounded (entry (weightRows p y h S L U) j) (C*weightNumerator J H t) (S*(D*weightDenominator J)) := by
  intro Q U S L t C D
  have hQ := height_mesh_positive (Γ := Γ) R
  have hD := unit_positive (Γ := Γ) k
  have hS : Γ ⊢[PRAAx] le one S :=
    positive_product _ _ hA
      (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) hQ)
  have height : Γ ⊢[PRAAx] le (ad j U) (S*succ t) := (actual_left_report_ordinate J R N b A j top hA hN side).andE₂
  have tSmall : Γ ⊢[PRAAx] le (num 8*succ t) y :=
    le_trans (mul_le_mul_left (num 8) (le_trans (show Γ ⊢[PRAAx] le (succ t) H from low) hH)) hsmall
  have phase : Γ ⊢[PRAAx] le (num 8*ad j U) (S*y) :=
    le_trans (mul_le_mul_left (num 8) height)
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left S tSmall))
  have scale : Γ ⊢[PRAAx] le (pw y (num 3)*pw D (num 8)) (pw C (num 8)) :=
    (ceiling_eighth_enclosure k y hy).andE₂
  have hY := le_trans hy (le_add_right (Γ := Γ) y h)
  have cubeAbove : Γ ⊢[PRAAx] le y (pw (y+h) (num 3)) :=
    le_trans (le_add_right y h)
      (le_congr (one_mul _) (pw_succ (y+h) two).eqSymm
        (mul_le_mul_right (y+h) (BlockChain.one_le_pw' hY two)))
  have hCD : Γ ⊢[PRAAx] le D C :=
    PowerCleared.pw_le_cancel (k := num 7) (le_trans
      (le_congr (one_mul _) (.eqRefl _)
        (mul_le_mul_right (pw D (num 8)) (BlockChain.one_le_pw' hy (num 3)))) scale)
  have clockY := le_trans (mul_le_mul_left (num 64) cubeAbove) clock
  have hHC : Γ ⊢[PRAAx] le D (h*C) :=
    le_trans hCD (le_congr (one_mul C) (.eqRefl _) (mul_le_mul_right C hh))
  have radialRounding : Γ ⊢[PRAAx] le (num 64*D*pw (y+h) (num 3)) (h*C*unit p) :=
    le_congr (by ipra_ring) (.eqRefl _)
      (Common.mul_le_mul hHC clock)
  have numBudget := numerator_linear_bound p y h L S j U C D hy hS hD
    (refined_left_abscissa_cap N Q A a ha) hsmall phase scale clockY radialRounding
  have hL : Γ ⊢[PRAAx] le S (num 4*L) :=
    le_congr (by dsimp only [S,meshDenominator]; ipra_ring) (by dsimp only [L,leftNumerator]; ipra_ring)
      (mul_le_mul_left (num 4*(A*Q)) (le_add_right (two*N) a))
  exact actual_left_kernel_le_bin_weight p y h J H R N a b A j C D top hh hD hA hN hb hj side
    (first_numerator_of_linear_budget p y h L S j U C D hh hS hL hD numBudget)
    (RetainedLeftPowerAmplitude.refined_numerator_bound_at_ceiling p k y h N Q A a j U H
      hy hN hQ hA ha hsmall hscale hp)

/-- Pay one exact cell of the literal returned-root fold by its stored
kernel weight bound and the original rounded reciprocal at that query. -/
theorem actual_left_cell_cost_bound (p y h J R N a b A j k K D : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hD : Γ ⊢[PRAAx] le one D)
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (hk : Γ ⊢[PRAAx] lt k (length R))
    (guard : let Q := reportHeightDivisions R
      Γ ⊢[PRAAx] realGuard R J (leftNumerator N Q a) (meshDenominator N Q) one (safetyDenominator R))
    (weight : let Q := reportHeightDivisions R
      let S := A*meshDenominator N Q
      let L := A*leftNumerator N Q a
      let U := A*heightNumerator J N Q b
      Γ ⊢[PRAAx] bounded (entry (weightRows p y h S L U) j) K D) :
    let Q := reportHeightDivisions R
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let V := queryRows J S L U
    let T := weightRows p y h S L U
    let q := qsub (entry V j) (entry R k)
    Γ ⊢[PRAAx] bounded (inst3 rootCell j k (foldData R V T))
      (K*roundedNumerator (valueRounding R) (safetyDenominator R) q) (D*valueRounding R) := by
  intro Q S L U V T q
  have hW : Γ ⊢[PRAAx] le one (valueRounding R) := Common.one_le_succ _
  have lo := actual_left_pole_lower J R N a b A j k hA hN hj hk guard
  have pole := rounded_reciprocal_bound (valueRounding R) (safetyDenominator R) q hW (safety_positive R) lo
  exact bound_congr (cell_at R V T j k).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ hD hW weight pole)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftKernelBinBounds
