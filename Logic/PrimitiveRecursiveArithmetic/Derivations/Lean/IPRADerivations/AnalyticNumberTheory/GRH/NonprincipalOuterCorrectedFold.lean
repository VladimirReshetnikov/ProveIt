import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalOuterTaylorAbelRows
import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalOuterMeanCorrection

/-! # Uniform bound at the outer radius for the exact mean-corrected Taylor fold -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterCorrectedFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CharacterMeanZeroTable (correctedTable corrected_cycle_zero rowBody row_body_at subst_correctedTable)
open CorrectedCharacterAbel (correctedBody corrected_prefix_radius)
open GaussianAbelVariation (prefixRadius subst_prefixRadius prefix_at weightDifference zero_boundary_positive_bound)
open ComplexQuarticAbel (productBody)
open GaussianPeriodicSums (rowRadius whole_window_zero periodic_window_body_at)
open GaussianRationalFiniteSum
  (sum sum_canonical sum_congr_bounded termsEqual multiplyBody sum_multiply)
open GaussianRationalHorner (qzero qmul subst_qmul qmul_canonical canonical_unique ofGaussian_canonical)
open GaussianRationalMetric (bounded comparison_to_cleared)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianPositiveRadiusFiniteSum (boundBy rowBounds row_at)
open GaussianPositiveRealArithmetic (numerator natural_representation)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint radius_bounded radius_represents)
open RationalCubeMidpoint (fraction fraction_represents)
open RationalGaussianEmbedding (embed embed_canonical embed_from_representation)
open RationalSupMetric (denominatorOf)
open NonprincipalOuterTaylorAbelRows
  (weightBody weightData subst_weightData scaledWeight dropData subst_dropData
   dropScale scaledDropBody weight_at row_bounds scaled_drop_sum)
open NonprincipalOuterGainDrop (sumDrop sumDrop_bounded_one)
open NonprincipalOuterMeanCorrection (scale scaledData subst_scaledData scaled_row_at)
open NonprincipalTaylorCoefficientProgram (coefficient)
open NonprincipalExponentCoefficient (valueTable)
open RetainedCharacterCycle (cycleSum)
open QuarticTaylorCoefficientProgram (anchor)
open GammaEulerConstantName (mesh mesh_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def characterSide : PTm 2 := inst2 correctedBody (var 0) (fstT (var 1))
private def weightSide : PTm 2 := inst2 weightBody (var 0) (sndT (var 1))

private def packet (C q h t p J j : PTm n) : PTm n :=
  pairT (CorrectedCharacterAbel.data one C q h t) (weightData p J j)

ipra_subst packet [CorrectedCharacterAbel.subst_data,one]

private theorem character_side_at (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 characterSide i (pairT x y) ≐ inst2 correctedBody i x := by
  have e : inst2 characterSide i (pairT x y) = inst2 correctedBody i (fstT (pairT x y)) := by
    simp only [characterSide,inst2,Syn.subst_subst]
    congr 1
    funext a
    fin_cases a <;> simp
  rw [e]
  exact congrInst2 correctedBody (.eqRefl _) (fst_pair _ _)

private theorem weight_side_at (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 weightSide i (pairT x y) ≐ inst2 weightBody i y := by
  have e : inst2 weightSide i (pairT x y) = inst2 weightBody i (sndT (pairT x y)) := by
    simp only [weightSide,inst2,Syn.subst_subst]
    congr 1
    funext a
    fin_cases a <;> simp
  rw [e]
  exact congrInst2 weightBody (.eqRefl _) (snd_pair _ _)

private theorem character_sum (N x y : PTm n) :
    Γ ⊢[PRAAx] sum characterSide N (pairT x y) ≐ sum correctedBody N x := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  simpa only [Syn.shift,subst_pairT] using character_side_at (var 0) (Syn.shift x) (Syn.shift y)

private theorem weight_rows (L x p J j : PTm n) :
    Γ ⊢[PRAAx] rowBounds (weightDifference weightSide) scaledDropBody L
      (pairT x (weightData p J j)) (dropData p J) := by
  refine .allI (.impI ?_)
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (s L) :: Γ.map Fm.shift
  let y := weightData (s p) (s J) (s j)
  have rows := row_bounds (Γ := Δ) (s p) (s J) (s j) (s L)
  have h := row_at _ _ _ _ _ i rows (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s L))
  have e : Δ ⊢[PRAAx] inst2 (weightDifference weightSide) i (pairT (s x) y) ≐
      inst2 (weightDifference weightBody) i y := by
    rw [GaussianAbelVariation.weight_at,GaussianAbelVariation.weight_at]
    exact qsub_congr (weight_side_at i (s x) y) (weight_side_at (succ i) (s x) y)
  simpa only [s,i,Δ,y,Syn.shift,subst_pairT,subst_weightData,subst_dropData] using
    GaussianPositiveRadiusFiniteSum.bound_congr e.eqSymm (.eqRefl _) h

private theorem read_weighted_fold (C q h t p J j N : PTm n) :
    Γ ⊢[PRAAx] sum (productBody characterSide weightSide) N (packet C q h t p J j) ≐
      qmul (scale J j) (coefficient (correctedTable C q h t) N p q (anchor J) j) := by
  let U := correctedTable C q h t
  have eq : Γ ⊢[PRAAx] termsEqual (productBody characterSide weightSide)
      (multiplyBody NonprincipalTaylorCoefficientProgram.body) N (packet C q h t p J j)
      (scaledData U p q J j) := by
    refine .allI (.impI ?_)
    let s (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (s N) :: Γ.map Fm.shift
    let V := correctedTable (s C) (s q) (s h) (s t)
    let x := CorrectedCharacterAbel.data one (s C) (s q) (s h) (s t)
    let y := weightData (s p) (s J) (s j)
    let k := rem (succ i) (s q)
    let w := scaledWeight (s p) (s J) (s j) (succ i)
    have he : Δ ⊢[PRAAx] rem (one+i) (s q) ≐ k := congrAp2 remF (by ipra_ring) (.eqRefl _)
    have c : Δ ⊢[PRAAx] inst2 characterSide i (pairT x y) ≐ entry V k :=
      (character_side_at i x y).eqTrans
        ((periodic_window_body_at rowBody one (s q) i V).eqTrans
          (by rw [row_body_at]; exact LeanProofs.IPRA.Foundations.MasterCertificate.entry_congr (.eqRefl V) he))
    have g : Δ ⊢[PRAAx] inst2 weightSide i (pairT x y) ≐ w :=
      (weight_side_at i x y).eqTrans (weight_at (s p) (s J) (s j) i)
    have prod : Δ ⊢[PRAAx] inst2 (productBody characterSide weightSide) i (pairT x y) ≐ qmul (entry V k) w := by
      change Δ ⊢[PRAAx] Syn.subst ![i,pairT x y] (productBody characterSide weightSide) ≐ _
      simp only [productBody,subst_qmul]
      exact qmul_congr c g
    simpa only [s,i,Δ,U,V,x,y,Syn.shift,subst_packet,subst_scaledData,subst_correctedTable,packet,subst_pairT,
      CorrectedCharacterAbel.subst_data,subst_weightData,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using
      prod.eqTrans ((qmul_commutative (entry V k) w).eqTrans
        (scaled_row_at V (s p) (s q) (s J) (s j) i).eqSymm)
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ eq).eqTrans
    (sum_multiply NonprincipalTaylorCoefficientProgram.body (scale J j) N
      (NonprincipalTaylorCoefficientProgram.data U p q (anchor J) j))

private theorem numerical_radius (z r A : PTm n)
    (hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical r)
    (h : Γ ⊢[PRAAx] boundBy z r) (hr : Γ ⊢[PRAAx] bounded r A one) :
    Γ ⊢[PRAAx] bounded z A one := by
  let a := fstT r
  let M := numerator a
  let E := denominatorOf a
  let b := fraction A one
  have hE := RationalArgmin.denominator_positive (Γ := Γ) a
  have ord : Γ ⊢[PRAAx] RationalArgmin.rationalLE a b :=
    (GaussianPositiveAxisBound.bounded_iff_scalar_le r A one hc h.andE₁ (le_refl one)).iffMp hr
  have cross := comparison_to_cleared a b M A E one (natural_representation a h.andE₁.andE₂)
    (fraction_represents A one (le_refl one)) ord
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hE (le_refl one)
    (le_congr (mul_comm one M) (.eqRefl _) cross) h.andE₂

private theorem embedded_cap (A : PTm n) : Γ ⊢[PRAAx] bounded (embed (fraction A one)) A one := by
  have h := le_refl (Γ := Γ) (one : PTm n)
  have e : Γ ⊢[PRAAx] embed (fraction A one) ≐ radiusPoint A one :=
    canonical_unique _ _ _ _ (embed_canonical _) (ofGaussian_canonical _ _ h) h
      (embed_from_representation _ _ _ (fraction_represents A one h)) (radius_represents A one h)
  exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded A one h)

/-- The actual corrected Taylor fold uses its original positive indices.
Exact periodic cancellation removes its Abel boundary at every whole-period cutoff. -/
theorem corrected_scaled_bound (C q h t p J j L R A D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le A D)
    (hRows : Γ ⊢[PRAAx] rowRadius rowBody q (valueTable C q h t) R one)
    (hCycle : Γ ⊢[PRAAx] bounded (cycleSum C q h t) (q*A) D) :
    Γ ⊢[PRAAx] bounded
      (qmul (scale J j) (coefficient (correctedTable C q h t) (q*L) p q (anchor J) j))
      ((two*(q*(R+one)))*(num 514*anchor J)) one := by
  let N := q*L
  let x := CorrectedCharacterAbel.data one C q h t
  let y := weightData p J j
  let cap := two*(q*(R+one))
  let B := num 514*anchor J
  let U := correctedTable C q h t
  have hz : Γ ⊢[PRAAx] sum characterSide N (pairT x y) ≐ qzero :=
    (character_sum N x y).eqTrans (whole_window_zero rowBody one L q U hq (corrected_cycle_zero C q h t hq))
  have hp := corrected_prefix_radius one N C q h t R A D hq hD hA hRows hCycle
  have pfx : Γ ⊢[PRAAx] prefixRadius characterSide N (pairT x y) cap one := by
    refine .allI (.impI ?_)
    let s (a : PTm n) := Syn.shift a
    let i : PTm (n+1) := var 0
    let Δ := Γ.map Fm.shift
    let Δi := lt i (s N) :: Δ
    have shift : Δ ⊢[PRAAx] prefixRadius correctedBody (s N) (s x) (s cap) (s one) := by
      simpa only [s,Δ,Fm.shift,Syn.shift,subst_prefixRadius] using hp.shift
    have h := prefix_at correctedBody _ _ _ _ i shift.wk (Prf.hyp0 : Δi ⊢[PRAAx] lt i (s N))
    have e := character_sum (Γ := Δi) (succ i) (s x) (s y)
    simpa only [i,Δi,Δ,s,Syn.shift,subst_pairT] using bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) h
  let z := sum (productBody characterSide weightSide) N (pairT x y)
  let f := sum scaledDropBody N (dropData p J)
  let r := qmul (embed (fraction cap one)) f
  have raw : Γ ⊢[PRAAx] boundBy z r :=
    zero_boundary_positive_bound _ _ _ N (pairT x y) (dropData p J) cap one (le_refl one) hz pfx
      (weight_rows N x p J j)
  have fbound : Γ ⊢[PRAAx] bounded f B one :=
    bound_congr (scaled_drop_sum p J N).eqSymm (Common.mul_one_right B) (one_mul one)
      (bounded_product _ _ B one one one (le_refl one) (le_refl one)
        (radius_bounded B one (le_refl one)) (sumDrop_bounded_one (mesh p) N (mesh_positive p)))
  have rbound : Γ ⊢[PRAAx] bounded r (cap*B) one :=
    bound_congr (.eqRefl _) (.eqRefl _) (one_mul one)
      (bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one) (embedded_cap cap) fbound)
  exact bound_congr (read_weighted_fold C q h t p J j N) (.eqRefl _) (.eqRefl _)
    (numerical_radius z r (cap*B) (qmul_canonical _ _) raw rbound)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterCorrectedFold
