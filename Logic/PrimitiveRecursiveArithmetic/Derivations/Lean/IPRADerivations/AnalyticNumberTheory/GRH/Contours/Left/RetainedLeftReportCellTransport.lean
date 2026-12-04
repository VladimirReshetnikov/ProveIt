import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftPoleGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedVerticalMeshCells
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReturnedCost
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostGridBounds

/-! The report bin associated to each literal row of the marked left contour. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftReportCellTransport

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_le_of₁ ad_le_of₂)
open GaussianRationalHorner (positive_product)
open GaussianNameArithmetic (sum_difference_cancel_right)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (distanceBounded qsub qnegative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open RetainedHorizontalContourGeometry (centered subst_centered point point_im_lower_of_le
  kernelDenominator kernel_denominator_bin_lower)
open RetainedHorizontalCostGridBounds (quadrature_count_eq_height_divisions)
open RetainedHorizontalCostSample (roundedNumerator)
open RetainedHorizontalMarkedResidual (height_mesh_positive safety_positive)
open RetainedHorizontalPassingMark (valueRounding quadratureCount)
open RetainedHorizontalReturnedCost (rounded_pole_variation)
open RetainedLeftContourFold (queryRows query_lookup)
open RetainedLeftPoleGrid (gridPoint poleAt)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedVerticalContourClearance (realGuard real_guard_at factor_real_lower)
open RetainedVerticalMeshCells (centered_rescale centered_ordinate_distance scale_real_gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The absolute ordinate numerator on the indicated side of zero. -/
def rowMagnitude (j U : PTm n) (top : Bool) : PTm n :=
  if top then monus j U else monus U j

/-- A positive boundary point belongs to the preceding bin cell.
The initial point is assigned to the first cell. -/
def reportIndex (F j U : PTm n) (top : Bool) : PTm n :=
  quo (pred (rowMagnitude j U top)) F

@[simp] theorem subst_rowMagnitude {m : ℕ} (σ : Fin n → PTm m) (j U : PTm n) (top : Bool) :
    Syn.subst σ (rowMagnitude j U top) = rowMagnitude (Syn.subst σ j) (Syn.subst σ U) top := by
  cases top <;> simp only [rowMagnitude, Bool.false_eq_true, if_false, if_true, PTm.subst_monus]

ipra_subst reportIndex [subst_rowMagnitude, quo, PTm.subst_pred]

/-- Reflecting the lower half of the literal row list puts every positive
magnitude in its quotient block, starting with magnitude one. -/
theorem lower_reflected_report_index (F U k : PTm n) (hk : Γ ⊢[PRAAx] lt k U) :
    let j := monus U (succ k)
    Γ ⊢[PRAAx] lt j U ⋏ (reportIndex F j U false ≐ quo k F) := by
  intro j
  have split : Γ ⊢[PRAAx] U ≐ j+succ k :=
    (eq_add_of_le hk).eqTrans (add_comm _ _)
  refine .andI (le_of_eq_add (d := k) (split.eqTrans (by ipra_ring))) ?_
  change Γ ⊢[PRAAx] quo (pred (monus U j)) F ≐ quo k F
  exact congrAp2 quoF
    ((congrPred (Common.monus_monus_of_le (a := succ k) (b := U) hk)).eqTrans (pred_succ k))
    (.eqRefl F)

/-- Above zero the literal row offset starts one step after the center.
Its report index is the same quotient as on the reflected lower half. -/
theorem upper_shifted_report_index (F U k : PTm n) (hk : Γ ⊢[PRAAx] lt (succ k) U) :
    let j := U+succ k
    Γ ⊢[PRAAx] lt j (two*U) ⋏ le U j ⋏ (reportIndex F j U true ≐ quo k F) := by
  intro j
  have inside : Γ ⊢[PRAAx] le (succ j) (U+U) :=
    le_congr (add_succ U (succ k)) (.eqRefl _) (add_le_add_left U hk)
  refine .andI (lt_congr (.eqRefl j) (by ipra_ring) inside) (.andI (le_add_right _ _) ?_)
  change Γ ⊢[PRAAx] quo (pred (monus (U+succ k) U)) F ≐ quo k F
  exact congrAp2 quoF ((congrPred (add_monus' (succ k) U)).eqTrans (pred_succ k)) (.eqRefl F)

/-- Zero is the first report index for either sign convention. -/
theorem center_report_index (F U : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] reportIndex F U U top ≐ zero := by
  have center : rowMagnitude U U top = monus U U := by cases top <;> rfl
  rw [reportIndex, center]
  exact (congrAp2 quoF ((congrPred (monus_self U)).eqTrans pred_zero) (.eqRefl F)).eqTrans (quo_zero F)

private theorem closed_cell (x D B : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B) (hx : Γ ⊢[PRAAx] le x (D*B)) :
    let i := quo (pred x) D
    Γ ⊢[PRAAx] lt i B ⋏ le (D*i) x ⋏ le x (D*i+D) := by
  let i := quo (pred x) D
  have prod := positive_product D B hD hB
  have bounds : Γ ⊢[PRAAx] lt (pred x) (D*B) ⋏ le (pred x) x ⋏ le x (succ (pred x)) := by
    refine .orE (zero_or_succ x) ?_ ?_
    · have z : (x ≐ zero) :: Γ ⊢[PRAAx] x ≐ zero := .hyp0
      have pd := (congrPred z).eqTrans pred_zero
      exact .andI (lt_congr pd.eqSymm (.eqRefl _) prod.wk)
        (.andI (le_congr pd.eqSymm z.eqSymm (le_refl zero))
          (le_congr z.eqSymm (congrSucc pd).eqSymm (zero_le one)))
    · have s : (x ≐ succ (pred x)) :: Γ ⊢[PRAAx] x ≐ succ (pred x) := .hyp0
      have h := Common.pred_lt s
      exact .andI (le_trans h hx.wk)
        (.andI (le_congr (.eqRefl _) s.eqSymm (le_succ_self _)) (le_congr s.eqSymm (.eqRefl _) (le_refl _)))
  have pos := Common.pos_of_one_le hD
  have div := div_mod_at (x := pred x) pos
  have next : Γ ⊢[PRAAx] le (succ (pred x)) (D*i+D) :=
    le_congr ((congrSucc div.andE₁).eqTrans (add_succ _ _).eqSymm).eqSymm (.eqRefl _)
      (add_le_add_left (D*i) div.andE₂)
  exact .andI (Division.quo_lt_of_lt_mul pos bounds.andE₁)
    (.andI (le_trans (Division.mul_quo_le pos) bounds.andE₂.andE₁) (le_trans bounds.andE₂.andE₂ next))

/-- The magnitude of the literal ordinate lies in the closed unit bin used
by its report-node quotient. Express both endpoints in the refined mesh
denominator, including the row at zero and exact bin boundaries. -/
theorem report_index_ordinate (F Q j U : PTm n) (top : Bool)
    (hF : Γ ⊢[PRAAx] le one F) (hQ : Γ ⊢[PRAAx] le one Q) :
    let m := rowMagnitude j U top
    let x := reportIndex F j U top
    let t := quo x Q
    Γ ⊢[PRAAx] le ((F*Q)*t) m ⋏ le m ((F*Q)*succ t) := by
  intro m x t
  have wide : Γ ⊢[PRAAx] le m (F*succ m) :=
    le_trans (le_succ_self m)
      (le_congr (one_mul (succ m)) (.eqRefl _) (mul_le_mul_right (succ m) hF))
  have cell := closed_cell m F (succ m) hF (Common.one_le_succ m) wide
  have pos := Common.pos_of_one_le hQ
  have low : Γ ⊢[PRAAx] le ((F*Q)*t) (F*x) := by
    have mul : Γ ⊢[PRAAx] F*(Q*t) ≐ (F*Q)*t := by ipra_ring
    exact le_congr mul (.eqRefl _) (mul_le_mul_left F (Division.mul_quo_le (x := x) pos))
  let r := rem x Q
  have div := div_mod_at (x := x) pos
  have next : Γ ⊢[PRAAx] le (succ x) (Q*succ t) :=
    le_congr ((congrSucc div.andE₁).eqTrans (add_succ (Q*t) r).eqSymm).eqSymm
      (by ipra_ring : Γ ⊢[PRAAx] Q*t+Q ≐ Q*succ t) (add_le_add_left (Q*t) div.andE₂)
  have high : Γ ⊢[PRAAx] le (F*x+F) ((F*Q)*succ t) := by
    have start : Γ ⊢[PRAAx] F*succ x ≐ F*x+F := by ipra_ring
    have stop : Γ ⊢[PRAAx] F*(Q*succ t) ≐ (F*Q)*succ t := by ipra_ring
    exact le_congr start stop (mul_le_mul_left F next)
  exact .andI (le_trans low cell.andE₂.andE₁) (le_trans cell.andE₂.andE₂ high)

/-- Give the bin bounds in terms of the actual denominator and the absolute
imaginary numerator read by the left smoothing kernel. -/
theorem actual_left_report_ordinate (J R N b A j : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (side : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] if top then le U j else le j U) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let U := A*heightNumerator J N Q b
    let S := A*meshDenominator N Q
    let t := quo (reportIndex F j U top) Q
    Γ ⊢[PRAAx] le (S*t) (ad j U) ⋏ le (ad j U) (S*succ t) := by
  intro Q F U S t
  have hF : Γ ⊢[PRAAx] le one F :=
    positive_product _ _ hA (positive_product _ _ (Common.one_le_succ (num 7)) hN)
  have bounds := report_index_ordinate F Q j U top hF (height_mesh_positive R)
  have magnitude : Γ ⊢[PRAAx] rowMagnitude j U top ≐ ad j U := by
    cases top
    · exact ((congrAdd side (.eqRefl _)).eqTrans (zero_add _)).eqSymm
    · exact ((congrAdd (.eqRefl _) side).eqTrans (add_zero _)).eqSymm
  have mesh : Γ ⊢[PRAAx] F*Q ≐ S := by dsimp only [F,S,meshDenominator]; ipra_ring
  exact .andI (le_congr (congrMul mesh (.eqRefl _)) magnitude bounds.andE₁)
    (le_congr magnitude (congrMul mesh (.eqRefl _)) bounds.andE₂)

/-- The original smoothing point and denominator have lower norms given
by the exact index of the assigned report bin. -/
theorem actual_left_report_kernel_lower (h J R N a b A j : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (side : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] if top then le U j else le j U) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let U := A*heightNumerator J N Q b
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let t := quo (reportIndex F j U top) Q
    Γ ⊢[PRAAx] lower (point L S j U) t one ⋏
      lower (kernelDenominator h L S j U) (h*(t*t)) one := by
  intro Q F U S L t
  have hS : Γ ⊢[PRAAx] le one S :=
    positive_product _ _ hA (positive_product _ _
      (positive_product _ _ (Common.one_le_succ (num 7)) hN) (height_mesh_positive R))
  have ord := (actual_left_report_ordinate J R N b A j top hA hN side).andE₁
  have jHeight : Γ ⊢[PRAAx] le (t*S) (one*ad j U) :=
    le_congr (mul_comm _ _) (one_mul _).eqSymm ord
  exact .andI (point_im_lower_of_le L S j U t one hS (le_refl one) jHeight)
    (kernel_denominator_bin_lower h L S j U t hS ord)

private theorem signed_gap (j U m W D : PTm n) (top : Bool)
    (side : Γ ⊢[PRAAx] if top then le U j else le j U)
    (hm : Γ ⊢[PRAAx] m ≐ rowMagnitude j U top)
    (lo : Γ ⊢[PRAAx] le W m) (hi : Γ ⊢[PRAAx] le m (W+D)) :
    Γ ⊢[PRAAx] le (ad (j+(if top then zero else W)) (U+(if top then W else zero))) D := by
  cases top
  · have height : Γ ⊢[PRAAx] U ≐ j+m :=
      (eq_add_of_le side).eqTrans (congrAdd (.eqRefl j) hm.eqSymm)
    have lower : Γ ⊢[PRAAx] le (j+W) U := le_congr (.eqRefl _) height.eqSymm (add_le_add_left j lo)
    have upper : Γ ⊢[PRAAx] le U (j+W+D) :=
      le_congr height.eqSymm (by ipra_ring) (add_le_add_left j hi)
    exact ad_le_of₁ (le_congr (.eqRefl _) (add_zero U).eqSymm lower)
      (le_congr (add_zero U).eqSymm (.eqRefl _) upper)
  · have height : Γ ⊢[PRAAx] j ≐ U+m :=
      (eq_add_of_le side).eqTrans (congrAdd (.eqRefl U) hm.eqSymm)
    have lower : Γ ⊢[PRAAx] le (U+W) j := le_congr (.eqRefl _) height.eqSymm (add_le_add_left U lo)
    have upper : Γ ⊢[PRAAx] le j (U+W+D) :=
      le_congr height.eqSymm (by ipra_ring) (add_le_add_left U hi)
    exact ad_le_of₂ (le_congr (.eqRefl _) (add_zero j).eqSymm lower)
      (le_congr (add_zero j).eqSymm (.eqRefl _) upper)

/-- The actual left row is at most one report mesh step from its associated
report node. Bin and within-bin indices are in range even at the two
outer endpoints allowed by the height mark. -/
theorem actual_left_report_cell (J R N a b A j : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (side : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] if top then le U j else le j U) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let x := reportIndex F j U top
    let t := quo x Q
    let i := rem x Q
    Γ ⊢[PRAAx] lt t (succ J) ⋏ lt i Q ⋏
      distanceBounded (entry (queryRows J S L U) j) (gridPoint J t R N a i top) one Q := by
  intro Q F S L U x t i
  let S₀ := meshDenominator N Q
  let L₀ := leftNumerator N Q a
  let m := rowMagnitude j U top
  let w := F*x
  let o := num 8*N*(t*Q+i)
  have eight : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have hQ := height_mesh_positive (Γ := Γ) R
  have hN₈ := positive_product _ _ eight hN
  have hF := positive_product _ _ hA hN₈
  have hS₀ : Γ ⊢[PRAAx] le one S₀ := positive_product _ _ hN₈ hQ
  have hS : Γ ⊢[PRAAx] le one S := positive_product _ _ hA hS₀
  have mag : Γ ⊢[PRAAx] le m U := by
    cases top
    · exact Common.monus_le_self U j
    · have below : Γ ⊢[PRAAx] le j (two*U) := le_of_lt hj
      exact Order.monus_le_of_le_add (le_congr (.eqRefl _) (by ipra_ring) below)
  have hU : Γ ⊢[PRAAx] le U (F*(Q*succ J)) :=
    le_congr (by dsimp only [U,F,heightNumerator]; ipra_ring) (by ipra_ring)
      (mul_le_mul_left F (add_le_add_left (J*Q) hb))
  have region := closed_cell m F (Q*succ J) hF
    (positive_product _ _ hQ (Common.one_le_succ J)) (le_trans mag hU)
  have ht := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hQ) region.andE₁
  have div := div_mod_at (x := x) (Common.pos_of_one_le hQ)
  have ord : Γ ⊢[PRAAx] A*o ≐ w := by
    have e := ((congrAdd (mul_comm t Q) (.eqRefl i)).eqTrans div.andE₁.eqSymm)
    exact (congrMul (.eqRefl A) (congrMul (.eqRefl (num 8*N)) e)).eqTrans
      (by dsimp only [w,F]; ipra_ring)
  have grid : Γ ⊢[PRAAx] gridPoint J t R N a i top ≐
      centered J L S (if top then w else zero) (if top then zero else w) := by
    have moved := centered_rescale J L₀ S₀ (if top then o else zero) (if top then zero else o) A hS₀ hA
    refine moved.eqTrans ?_
    cases top
    · ipra_congr (centered (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl J,.eqRefl L,.eqRefl S,mul_zero A,ord] using [subst_centered]
    · ipra_congr (centered (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl J,.eqRefl L,.eqRefl S,ord,mul_zero A] using [subst_centered]
  have close := centered_ordinate_distance J L S j U (if top then w else zero) (if top then zero else w) F hS
    (signed_gap j U m w F top side (.eqRefl m) region.andE₂.andE₁ region.andE₂.andE₂)
  have row := distance_congr (query_lookup J S L U j hj).eqSymm grid.eqSymm (.eqRefl _) (.eqRefl _) close
  exact .andI ht (.andI div.andE₂ (distance_radius_mono _ _ _ _ one Q hS hQ
    (le_congr (.eqRefl _) (by dsimp only [S,F,meshDenominator]; ipra_ring) (le_refl (F*Q))) row))

/-- Transfer the original real clearance to the literal refined query for
each live returned root. -/
theorem actual_left_pole_lower (J R N a b A j k : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (hk : Γ ⊢[PRAAx] lt k (length R))
    (guard : let Q := reportHeightDivisions R
      Γ ⊢[PRAAx] realGuard R J (leftNumerator N Q a) (meshDenominator N Q) one (safetyDenominator R)) :
    let Q := reportHeightDivisions R
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    Γ ⊢[PRAAx] lower (qsub (entry (queryRows J S L U) j) (entry R k)) one (safetyDenominator R) := by
  intro Q S L U
  let Rₖ := entry R k
  let S₀ := meshDenominator N Q
  let L₀ := leftNumerator N Q a
  let G := safetyDenominator R
  have hS₀ : Γ ⊢[PRAAx] le one S₀ :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) (height_mesh_positive R)
  have hS : Γ ⊢[PRAAx] le one S := positive_product _ _ hA hS₀
  have cleared := real_guard_at R J L₀ S₀ one G k guard hk
  exact lower_congr (qsub_congr (query_lookup J S L U j hj).eqSymm (.eqRefl Rₖ)) (.eqRefl _) (.eqRefl _)
    (factor_real_lower J L S j U Rₖ one G hS (safety_positive R) (scale_real_gap J L₀ S₀ Rₖ A one G cleared))

/-- The cleared left mark makes the literal rounded pole cost at each
fine row at most its report-node cost plus one. The same clearance
pays both denominators. -/
theorem actual_left_pole_cost_le_report (J R N a b A j k : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (hk : Γ ⊢[PRAAx] lt k (length R))
    (side : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] if top then le U j else le j U)
    (guard : let Q := reportHeightDivisions R
      Γ ⊢[PRAAx] realGuard R J (leftNumerator N Q a) (meshDenominator N Q) one (safetyDenominator R)) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let x := reportIndex F j U top
    let t := quo x Q
    let i := rem x Q
    let r := entry R k
    let f := qsub (entry (queryRows J S L U) j) r
    Γ ⊢[PRAAx] lt t (succ J) ⋏ lt i Q ⋏
      le (roundedNumerator (valueRounding R) (safetyDenominator R) f)
        (poleAt J t R N a i r top+one) := by
  intro Q F S L U x t i r f
  let S₀ := meshDenominator N Q
  let L₀ := leftNumerator N Q a
  let V := entry (queryRows J S L U) j
  let C := gridPoint J t R N a i top
  let o := num 8*N*(t*Q+i)
  let W := valueRounding R
  let G := safetyDenominator R
  have eight : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have hQ := height_mesh_positive (Γ := Γ) R
  have hG := safety_positive (Γ := Γ) R
  have hW : Γ ⊢[PRAAx] le one W := Common.one_le_succ _
  have hS₀ : Γ ⊢[PRAAx] le one S₀ := positive_product _ _ (positive_product _ _ eight hN) hQ
  have cleared := real_guard_at R J L₀ S₀ one G k guard hk
  have lowC : Γ ⊢[PRAAx] lower (qsub C r) one G :=
    factor_real_lower J L₀ S₀ (if top then o else zero) (if top then zero else o) r one G hS₀ hG cleared
  have lowF := actual_left_pole_lower J R N a b A j k hA hN hj hk guard
  have cell := actual_left_report_cell J R N a b A j top hA hN hb hj side
  have close : Γ ⊢[PRAAx] distanceBounded f (qsub C r) one Q :=
    bound_congr (sum_difference_cancel_right V C (qnegative r)).eqSymm (.eqRefl _) (.eqRefl _) cell.andE₂.andE₂
  have paid : Γ ⊢[PRAAx] le ((G*G*one)*W) (one*Q) := by
    have e : Γ ⊢[PRAAx] (G*G*one)*W ≐ quadratureCount R := by
      dsimp only [G,W,quadratureCount]
      ipra_ring
    exact le_congr (e.eqTrans (quadrature_count_eq_height_divisions R)).eqSymm (one_mul Q).eqSymm (le_refl Q)
  exact .andI cell.andE₁ (.andI cell.andE₂.andE₁
    (rounded_pole_variation W G f (qsub C r) one Q one hW hG hQ lowF lowC close paid))


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftReportCellTransport
