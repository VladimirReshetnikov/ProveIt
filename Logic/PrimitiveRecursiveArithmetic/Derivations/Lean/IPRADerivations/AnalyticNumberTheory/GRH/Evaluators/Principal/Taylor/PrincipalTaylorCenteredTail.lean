import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreeTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterTaylorAbelWindow

/-! The centered principal Taylor sum has an arbitrary-length suffix
bound at the original report radius, with its finite terminal boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCenteredTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qadd qmul qmul_canonical subst_qmul)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_sub_cancel)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left power)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_canonical sum_multiply termsEqual)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianAbelVariation (weightDifference weight_at prefixRadius positive_variation_bound)
open ComplexQuarticAbel (productBody dropBody finite_abel_eq)
open GaussianPositiveRadiusFiniteSum (boundBy rowBounds row_at)
open GaussianPeriodicSums (periodic_window_body_at)
open CharacterMeanZeroTable (rowBody row_body_at)
open PrincipalMeanFreeTable
  (centeredTable subst_centeredTable centered_window_bound windowData windowBody window_row window_sum subst_windowData)
open NonprincipalOuterTaylorAbelWindow
  (windowWeightBodyAt windowWeightData windowDropDataAt subst_windowWeightData subst_windowDropDataAt
    window_row_bounds_at window_weight_at_at window_scaled_drop_bound_at)
open NonprincipalOuterTaylorAbelRows (scaledWeightAt scaledDropBodyAt dropFactor)
open NonprincipalOuterExponentialStep (outerScale outerScaleAt)
open NonprincipalOuterGainDrop (numeratorAt denominatorAt denominator_positive_at)
open NonprincipalOuterGainDyadicRate (gain_bound_at blockWidth)
open NonprincipalTaylorCoefficientProgram (coefficient)
open QuarticTaylorCoefficientProgram (anchor)
open GammaEulerConstantName (mesh mesh_positive)
open RationalCubeMidpoint (fraction fraction_represents)
open RationalGaussianEmbedding (embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def weightsAt (f : ℕ) : PTm 2 := inst2 (windowWeightBodyAt f) (var 0) (sndT (var 1))

private def packet (q H p J j : PTm n) : PTm n :=
  windowData q (succ H) (windowWeightData p J j H)

ipra_subst packet [subst_windowData,subst_windowWeightData]

private theorem weights_at_at (f : ℕ) (q H p J j i : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightsAt f) i (packet q H p J j) ≐ scaledWeightAt f p J j (succ (H+i)) := by
  let y := windowWeightData p J j H
  have e : Γ ⊢[PRAAx] inst2 (weightsAt f) i (packet q H p J j) ≐ inst2 (windowWeightBodyAt f) i y := by
    change Γ ⊢[PRAAx] Syn.subst ![i,packet q H p J j] (weightsAt f) ≐ _
    simp only [weightsAt,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrInst2 (windowWeightBodyAt f) (.eqRefl _) (snd_pair _ _)
  exact e.eqTrans (window_weight_at_at f p J j H i)

private theorem weight_windows_at (f : ℕ) (q H p J j L : PTm n) :
    Γ ⊢[PRAAx] rowBounds (weightDifference (weightsAt f)) (scaledDropBodyAt f) L (packet q H p J j)
      (windowDropDataAt f p J H) := by
  refine .allI (.impI ?_)
  let s (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (s L) :: Γ.map Fm.shift
  let y := windowWeightData (s p) (s J) (s j) (s H)
  let x := packet (s q) (s H) (s p) (s J) (s j)
  let d := windowDropDataAt f (s p) (s J) (s H)
  have a : Δ ⊢[PRAAx] inst2 (weightsAt f) i x ≐ inst2 (windowWeightBodyAt f) i y :=
    (weights_at_at f _ _ _ _ _ _).eqTrans (window_weight_at_at f _ _ _ _ _).eqSymm
  have b : Δ ⊢[PRAAx] inst2 (weightsAt f) (succ i) x ≐ inst2 (windowWeightBodyAt f) (succ i) y :=
    (weights_at_at f _ _ _ _ _ _).eqTrans (window_weight_at_at f _ _ _ _ _).eqSymm
  have e : Δ ⊢[PRAAx] inst2 (weightDifference (weightsAt f)) i x ≐ inst2 (weightDifference (windowWeightBodyAt f)) i y := by
    rw [weight_at,weight_at]
    exact qsub_congr a b
  have raw := row_at _ _ _ _ _ i (window_row_bounds_at f (Γ := Δ) (s p) (s J) (s j) (s H) (s L)) Prf.hyp0
  simpa only [Δ,s,i,d,x,Syn.shift,subst_packet,subst_windowDropDataAt] using
    GaussianPositiveRadiusFiniteSum.bound_congr e.eqSymm (.eqRefl _) raw

private theorem prefix_radius (q H p J j L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] prefixRadius windowBody L (packet q H p J j) (two*(q*two)) one := by
  refine .allI (.impI ?_)
  let s (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (s L) :: Γ.map Fm.shift
  let y := windowWeightData (s p) (s J) (s j) (s H)
  have e := window_sum (Γ := Δ) (s q) (succ (s H)) y (succ i)
  have r := centered_window_bound (Γ := Δ) (s q) (succ (s H)) (succ i) (Order.shift_one_le hq).wk
  simpa only [Δ,s,i,y,Syn.shift,subst_packet,packet,subst_windowData,subst_windowWeightData,PTm.subst_mul,two,one,ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] using bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) r

private theorem terminal_bound_at (f : ℕ) (q H p J j L s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hH : Γ ⊢[PRAAx] le (unit (blockWidth f*s)) (succ H)) :
    Γ ⊢[PRAAx] bounded (qmul (sum windowBody L (packet q H p J j)) (inst2 (weightsAt f) L (packet q H p J j)))
      (two*(q*two)) (unit s) := by
  let Q := mesh p
  let N := succ (H+L)
  let y := windowWeightData p J j H
  let C := two*(q*two)
  have start : Γ ⊢[PRAAx] le (succ H) N :=
    Order.succ_le_succ (le_add_right H L)
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_succ _
  have hd := denominator_positive_at (Γ := Γ) f Q N
  have hunit := unit_positive (Γ := Γ) s
  have sample : Γ ⊢[PRAAx] bounded (scaledWeightAt f p J j N) (numeratorAt f Q N) (denominatorAt f Q N) :=
    NonprincipalOuterTaylorWeight.report_scaled_weight_bound_at f p J j N hN
  have weight : Γ ⊢[PRAAx] bounded (inst2 (weightsAt f) L (packet q H p J j)) one (unit s) :=
    bound_congr (weights_at_at f q H p J j L).eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hd hunit
        (le_congr (mul_comm _ _) (one_mul _).eqSymm (gain_bound_at f Q s N (mesh_positive p) (le_trans hH start))) sample)
  have cap : Γ ⊢[PRAAx] bounded (sum windowBody L (packet q H p J j)) C one :=
    bound_congr (window_sum q (succ H) y L).eqSymm (.eqRefl _) (.eqRefl _)
      (centered_window_bound q (succ H) L hq)
  exact bound_congr (.eqRefl _) (Common.mul_one_right C) (.eqRefl _)
    (bounded_product_one_left hunit cap weight)

/-- Finite literal Abel window, of any length and at the same fractional
outer radius used by the report. -/
theorem centered_window_tail_at (f : ℕ) (q H p J j L s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hH : Γ ⊢[PRAAx] le (unit (blockWidth f*s)) (succ H)) :
    Γ ⊢[PRAAx] bounded (sum (productBody windowBody (weightsAt f)) L (packet q H p J j))
      (two*(q*two)*(dropFactor f*anchor J)+two*(q*two)) (unit s) := by
  let z := packet q H p J j
  let d := windowDropDataAt f p J H
  let C := two*(q*two)
  let r := qmul (embed (fraction C one)) (sum (scaledDropBodyAt f) L d)
  let M := C*(dropFactor f*anchor J)
  let U := unit s
  have hU := unit_positive (Γ := Γ) s
  have tail := positive_variation_bound _ _ _ _ _ _ C one (le_refl _)
    (prefix_radius q H p J j L hq) (weight_windows_at f q H p J j L)
  have cap : Γ ⊢[PRAAx] bounded (embed (fraction C one)) C one :=
    bound_congr (GaussianEulerWeightedHalfDecay.radius_embedding C one (le_refl _)).eqSymm (.eqRefl _) (.eqRefl _)
      (radius_bounded C one (le_refl _))
  have b : Γ ⊢[PRAAx] bounded r M U :=
    bounded_product_one_left hU cap (window_scaled_drop_bound_at f p J H L s hH)
  have o := (GaussianPositiveAxisBound.bounded_iff_scalar_le r M U (qmul_canonical _ _) tail.andE₁ hU).iffMp b
  have loose := GaussianPositiveRadiusFiniteSum.enlarge_radius _ _ _ M U zero one tail hU (le_refl _)
    (fraction_represents _ _ hU) (RationalValueBounds.upper_of_order _ _ zero one o)
  have drop : Γ ⊢[PRAAx] bounded (sum (dropBody windowBody (weightsAt f)) L z) M U :=
    bound_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] M*one+zero*U ≐ M) (Common.mul_one_right _) loose
  have endpoint := terminal_bound_at f q H p J j L s hq hH
  exact bound_congr (finite_abel_eq windowBody (weightsAt f) z L).eqSymm (add_comm _ _) (.eqRefl _)
    (GaussianRationalPowerDifference.bounded_sum_same _ _ _ _ _ hU endpoint drop)

private def scaledDataAt (f : ℕ) (q p J j : PTm n) : PTm n :=
  pairT (power (outerScaleAt (num f) (pred (anchor J))) j)
    (NonprincipalTaylorCoefficientProgram.data (centeredTable q) p q (anchor J) j)

ipra_subst scaledDataAt [NonprincipalOuterExponentialStep.outerScaleAt,PTm.subst_num,QuarticTaylorCoefficientProgram.subst_anchor,
  NonprincipalTaylorCoefficientProgram.subst_data,subst_centeredTable]

private theorem scaled_row_at (f : ℕ) (q p J j i : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiplyBody NonprincipalTaylorCoefficientProgram.body) i (scaledDataAt f q p J j) ≐
      qmul (entry (centeredTable q) (rem (succ i) q)) (scaledWeightAt f p J j (succ i)) := by
  let Z := power (outerScaleAt (num f) (pred (anchor J))) j
  let T := centeredTable q
  let W := NonprincipalTaylorWeightBounds.weight p (anchor J) j (succ i)
  have row := (NonprincipalTaylorCoefficientProgram.body_at (Γ := Γ) i T p q (anchor J) j).eqTrans
    (NonprincipalTaylorWeightBounds.summand_factor T p q (anchor J) j (succ i))
  have shuffle : Γ ⊢[PRAAx] qmul Z (qmul (entry T (rem (succ i) q)) W) ≐
      qmul (entry T (rem (succ i) q)) (qmul Z W) :=
    (GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans
        (GaussianReciprocalHorner.qmul_associative _ _ _))
  exact (multiply_body_at NonprincipalTaylorCoefficientProgram.body Z i _).eqTrans
    ((qmul_congr (.eqRefl _) row).eqTrans shuffle)

private theorem term_centered_at (q H p J j i : PTm n) :
    Γ ⊢[PRAAx] inst2 windowBody i (packet q H p J j) ≐ entry (centeredTable q) (rem (succ (H+i)) q) := by
  let T := centeredTable q
  have address : Γ ⊢[PRAAx] rem (succ H+i) q ≐ rem (succ (H+i)) q :=
    congrAp2 remF (succ_add H i) (.eqRefl q)
  have read : Γ ⊢[PRAAx] inst2 (offB (GaussianPeriodicSums.periodicBody rowBody)) i
      (pairT (succ H) (pairT q T)) ≐ entry T (rem (succ (H+i)) q) := by
    refine (periodic_window_body_at rowBody (succ H) q i T).eqTrans ?_
    rw [row_body_at]
    exact LeanProofs.IPRA.Foundations.MasterCertificate.entry_congr (.eqRefl T) address
  exact (window_row q (succ H) (windowWeightData p J j H) i).eqTrans read

private theorem read_weighted_window_at (f : ℕ) (q H p J j L : PTm n) :
    let T := centeredTable q
    let Z := power (outerScaleAt (num f) (pred (anchor J))) j
    Γ ⊢[PRAAx] sum (productBody windowBody (weightsAt f)) L (packet q H p J j) ≐
      qmul Z (qsub (coefficient T (H+L) p q (anchor J) j) (coefficient T H p q (anchor J) j)) := by
  let g := multiplyBody NonprincipalTaylorCoefficientProgram.body
  let X := scaledDataAt f q p J j
  let T := centeredTable q
  let Z := power (outerScaleAt (num f) (pred (anchor J))) j
  have rows : Γ ⊢[PRAAx] termsEqual (productBody windowBody (weightsAt f)) (offB g) L (packet q H p J j) (pairT H X) := by
    refine .allI (.impI ?_)
    let s (z : PTm n) := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (s L) :: Γ.map Fm.shift
    let N := succ (s H+i)
    let W := scaledWeightAt f (s p) (s J) (s j) N
    let V := entry (centeredTable (s q)) (rem N (s q))
    let x := packet (s q) (s H) (s p) (s J) (s j)
    have left : Δ ⊢[PRAAx] inst2 (productBody windowBody (weightsAt f)) i x ≐ qmul V W := by
      change Δ ⊢[PRAAx] Syn.subst ![i,x] (productBody windowBody (weightsAt f)) ≐ _
      simp only [productBody,subst_qmul]
      exact qmul_congr (term_centered_at _ _ _ _ _ _) (weights_at_at f _ _ _ _ _ _)
    have right := (GaussianRationalFiniteProduct.offset_at (Γ := Δ) g (s H) i
      (scaledDataAt f (s q) (s p) (s J) (s j))).eqTrans (scaled_row_at f (s q) (s p) (s J) (s j) (s H+i))
    simpa only [Δ,s,i,X,g,x,Syn.shift,subst_packet,subst_scaledDataAt,subst_pairT] using left.eqTrans right.eqSymm
  have raw := GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ rows
  have split := (qsub_congr (GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) g H L X) (.eqRefl _)).eqTrans
    (qadd_sub_cancel _ _ (sum_canonical (offB g) L (pairT H X)))
  have extract (M : PTm n) :=
    sum_multiply (Γ := Γ) NonprincipalTaylorCoefficientProgram.body Z M
      (NonprincipalTaylorCoefficientProgram.data T p q (anchor J) j)
  have mulEq := GaussianRationalRoundedPower.multiplication_difference (Γ := Γ) Z
    (coefficient T (H+L) p q (anchor J) j) (coefficient T H p q (anchor J) j)
  exact raw.eqTrans (mulEq.eqSymm.eqTrans ((qsub_congr (extract (H+L)).eqSymm (extract H).eqSymm).eqTrans split)).eqSymm

/-- The centered suffix is the literal difference of two anchored
coefficient-program executions, scaled by the original radial power. -/
theorem centered_cutoff_distance_at (f : ℕ) (q H p J j L s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hH : Γ ⊢[PRAAx] le (unit (blockWidth f*s)) (succ H)) :
    let T := centeredTable q
    let Z := power (outerScaleAt (num f) (pred (anchor J))) j
    Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded
      (qmul Z (coefficient T (H+L) p q (anchor J) j))
      (qmul Z (coefficient T H p q (anchor J) j))
      (two*(q*two)*(dropFactor f*anchor J)+two*(q*two)) (unit s) := by
  let T := centeredTable q
  let Z := power (outerScaleAt (num f) (pred (anchor J))) j
  have e := read_weighted_window_at (Γ := Γ) f q H p J j L
  have factor := GaussianRationalRoundedPower.multiplication_difference (Γ := Γ) Z
    (coefficient T (H+L) p q (anchor J) j) (coefficient T H p q (anchor J) j)
  exact bound_congr (e.eqTrans factor.eqSymm) (.eqRefl _) (.eqRefl _)
    (centered_window_tail_at f q H p J j L s hq hH)

private def weights : PTm 2 := weightsAt 127

theorem centered_window_tail (q H p J j L s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hH : Γ ⊢[PRAAx] le (unit (num 257*s)) (succ H)) :
    Γ ⊢[PRAAx] bounded (sum (productBody windowBody weights) L (packet q H p J j))
      (two*(q*two)*(num 514*anchor J)+two*(q*two)) (unit s) := by
  have h : Γ ⊢[PRAAx] le (unit (blockWidth 127*s)) (succ H) :=
    le_congr (congrAp2 powF (by change Γ ⊢[PRAAx] num 257*s ≐ succ (two*succ (num 127))*s; ipra_ring)
      (.eqRefl two)) (.eqRefl _) hH
  exact centered_window_tail_at 127 q H p J j L s hq h

theorem centered_cutoff_distance (q H p J j L s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hH : Γ ⊢[PRAAx] le (unit (num 257*s)) (succ H)) :
    let T := centeredTable q
    let Z := power (outerScale (pred (anchor J))) j
    Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded
      (qmul Z (coefficient T (H+L) p q (anchor J) j))
      (qmul Z (coefficient T H p q (anchor J) j))
      (two*(q*two)*(num 514*anchor J)+two*(q*two)) (unit s) := by
  have h : Γ ⊢[PRAAx] le (unit (blockWidth 127*s)) (succ H) :=
    le_congr (congrAp2 powF (by change Γ ⊢[PRAAx] num 257*s ≐ succ (two*succ (num 127))*s; ipra_ring)
      (.eqRefl two)) (.eqRefl _) hH
  exact centered_cutoff_distance_at 127 q H p J j L s hq h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCenteredTail
