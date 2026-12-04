import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterGrowingWeightName
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterStridedName

/-!
# Prune the original raw Dirichlet observation before retiming the rows

A geometric cutoff can be fixed independently of the precision of the
short fold. Use the later original observation to discard its tail,
then compare the retained rows at the requested input clocks.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterPrunedSampling

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ComplexQuarticDyadicTail (dyadic)
open CorrectedCharacterScheduledTail (rawFiniteValue)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count block)
open RawCharacterPrecision (cutoffClock)
open RawCharacterWeightPrecision (weightClock cofinalWeightSample rowWeightCost)
open RetainedCharacterDyadicCycle (cyclePrecision cycleSamplePrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shortCutoff (q t : PTm n) : PTm n := q*dyadic t

def shortPrefix (N q ordinal c K p a b tpos tneg den : PTm n) : PTm n :=
  let T := entry (block q) ordinal
  rawFiniteValue N (sndT T) q (fstT T) c K p a b tpos tneg den

def inputPrecision (s H : PTm n) : PTm n := s+binaryLength H

def comparisonCost (q R : PTm n) : PTm n :=
  (one+two*RawCharacterCofinalTail.cost q R)+(RawCharacterPrecision.rowCost+rowWeightCost)

private theorem cutoff_clock_later (q t : PTm n) : Γ ⊢[PRAAx] le t (cutoffClock q t) := by
  have h := mul_le_mul_right (Γ := Γ) t
    (le_trans (le_succ_self (one : PTm n)) (le_succ_self two))
  exact le_trans (le_congr (one_mul t) (.eqRefl _) h) (le_add_left (num 3*t) q)

private theorem cycle_clock_later (q u : PTm n) : Γ ⊢[PRAAx] le u (cycleSamplePrecision q u) := by
  unfold cycleSamplePrecision phasePrecisionFloor cyclePrecision
  exact le_trans (le_add_left u _) (le_add_right _ _)

private theorem cutoff_congr (q : PTm n) {t T : PTm n} (h : Γ ⊢[PRAAx] t ≐ T) :
    Γ ⊢[PRAAx] shortCutoff q t ≐ shortCutoff q T := by
  ipra_congr (shortCutoff (var 0) (var 1) : PTm 2) with [.eqRefl _,h]
    using [shortCutoff,ComplexQuarticDyadicTail.subst_dyadic]

theorem prune_at_later_clocks (t T q ordinal a b tpos tneg den R : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterCauchyName.source q ordinal a b tpos tneg den R)
    (ht : Γ ⊢[PRAAx] le t T) (hStart : Γ ⊢[PRAAx] le R (shortCutoff q t)) :
    Γ ⊢[PRAAx] distanceBounded
      (cofinalWeightSample T q ordinal a b tpos tneg den)
      (shortPrefix (shortCutoff q t) q ordinal (cycleSamplePrecision q (cutoffClock q T)) (weightClock q T)
        (cutoffClock q T) a b tpos tneg den)
      (two*RawCharacterCofinalTail.cost q R) (unit t) := by
  let j := monus T t
  let p := cutoffClock q T
  let K := weightClock q T
  let c := cycleSamplePrecision q p
  have split : Γ ⊢[PRAAx] T ≐ t+j := eq_add_of_le ht
  have hP : Γ ⊢[PRAAx] le (two*(t+j)) p :=
    le_congr (congrMul (.eqRefl _) split) (.eqRefl _)
      (le_trans (mul_le_mul_right T (le_succ_self two)) (le_add_left (num 3*T) q))
  have hC : Γ ⊢[PRAAx] le (num 3*(t+j)) p :=
    le_congr (congrMul (.eqRefl _) split) (.eqRefl _) (le_add_left (num 3*T) q)
  have tail := RawCharacterCofinalTail.literal_raw_cofinal t j q ordinal p K p a b tpos tneg den R
    h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₁
    h.andE₂.andE₂.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₂ hStart hP hC
  have index := cutoff_congr q split.eqSymm
  have read := GaussianRationalFiniteSum.sum_index_congr CorrectedCharacterWeightedTail.body index
    (.eqRefl (CorrectedCharacterScheduledTail.tableData
      (NonprincipalExponentCoefficient.valueTable (sndT (entry (block q) ordinal)) q (fstT (entry (block q) ordinal)) c)
      q K p a b tpos tneg den))
  exact distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) tail

private theorem accumulated_error (s H C : PTm n) :
    Γ ⊢[PRAAx] le ((H*C)*unit s) (C*unit (inputPrecision s H)) := by
  have cap := (binary_length_correct (Γ := Γ) H).andE₁
  have eq : Γ ⊢[PRAAx] unit (inputPrecision s H) ≐ unit s*unit (binaryLength H) :=
    pw_add two s (binaryLength H)
  exact le_congr (by ipra_ring) (congrMul (.eqRefl C) eq.eqSymm)
    (mul_le_mul_left C (mul_le_mul_left (unit s) cap))

/-- An original observation at precision s and the short raw fold
with independently supplied clocks. The cutoff and its input precision
remain fixed while a later original observation is used in the proof. -/
theorem original_against_prefix (s t q ordinal c K p a b tpos tneg den R : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterCauchyName.source q ordinal a b tpos tneg den R)
    (hst : Γ ⊢[PRAAx] le s t) (hStart : Γ ⊢[PRAAx] le R (shortCutoff q t))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (inputPrecision s (shortCutoff q t))) c)
    (hK : Γ ⊢[PRAAx] le (inputPrecision s (shortCutoff q t)) K)
    (hp : Γ ⊢[PRAAx] le (inputPrecision s (shortCutoff q t)) p) :
    Γ ⊢[PRAAx] distanceBounded
      (RawCharacterGrowingWeightName.sample s q ordinal a b tpos tneg den R)
      (shortPrefix (shortCutoff q t) q ordinal c K p a b tpos tneg den) (comparisonCost q R) (unit s) := by
  let H := shortCutoff q t
  let P := inputPrecision s H
  let v := s+t+c+K+p
  let T := RawCharacterGrowingWeightName.stage v q R
  let p' := cutoffClock q T
  let K' := weightClock q T
  let c' := cycleSamplePrecision q p'
  have hq := h.andE₁
  have ho := h.andE₂.andE₁
  have hb := h.andE₂.andE₂.andE₁
  have hd := h.andE₂.andE₂.andE₂.andE₂.andE₁
  have hvT : Γ ⊢[PRAAx] le v T := le_add_right _ _
  have hsv : Γ ⊢[PRAAx] le s v := le_of_eq_add (d := t+c+K+p) (by dsimp only [v]; ipra_ring)
  have htT : Γ ⊢[PRAAx] le t T := le_trans
    (le_of_eq_add (d := s+c+K+p) (by dsimp only [v]; ipra_ring)) hvT
  have hvp' := le_trans hvT (cutoff_clock_later q T)
  have hpp' : Γ ⊢[PRAAx] le p p' := le_trans
    (le_of_eq_add (d := s+t+c+K) (by dsimp only [v]; ipra_ring)) hvp'
  have hKK' : Γ ⊢[PRAAx] le K K' := le_trans
    (le_of_eq_add (d := s+t+c+p) (by dsimp only [v]; ipra_ring))
    (le_trans hvp' (le_add_right p' T))
  have hcc' : Γ ⊢[PRAAx] le c c' := le_trans
    (le_of_eq_add (d := s+t+K+p) (by dsimp only [v]; ipra_ring))
    (le_trans hvp' (cycle_clock_later q p'))
  have first := distance_symmetric _ _ _ _ (unit_positive s)
    (RawCharacterGrowingWeightName.later_sample s v q ordinal a b tpos tneg den R h hsv)
  have cut := distance_radius_mono_den (unit_positive s) (GaussianExponentialReference.unit_monotone hst)
    (prune_at_later_clocks t T q ordinal a b tpos tneg den R h htT hStart)
  have row := RawCharacterPrecision.same_cutoff H q ordinal c c' K' p p' a b tpos tneg den P
    hq ho hd hc hcc' hp hpp'
  have weight := distance_radius_mono_den (unit_positive P) (GaussianExponentialReference.unit_monotone hK)
    (RawCharacterWeightPrecision.same_cutoff_weight H q ordinal c K K' p a b tpos tneg den hq ho hb hd hKK')
  have rows := distance_radius_mono _ _ _ _ RawCharacterPrecision.rowCost _ (unit_positive P) (unit_positive s)
    (accumulated_error s H RawCharacterPrecision.rowCost) row
  have weights := distance_radius_mono _ _ _ _ rowWeightCost _ (unit_positive P) (unit_positive s)
    (accumulated_error s H rowWeightCost) weight
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive s)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive s) first cut)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive s) rows weights)

theorem name_against_prefix (s t q ordinal c K p a b tpos tneg den R : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterCauchyName.source q ordinal a b tpos tneg den R)
    (hst : Γ ⊢[PRAAx] le s t) (hStart : Γ ⊢[PRAAx] le R (shortCutoff q t))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (inputPrecision s (shortCutoff q t))) c)
    (hK : Γ ⊢[PRAAx] le (inputPrecision s (shortCutoff q t)) K)
    (hp : Γ ⊢[PRAAx] le (inputPrecision s (shortCutoff q t)) p) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 RawCharacterGrowingWeightName.nameF s (RawCharacterGrowingWeightName.data q ordinal a b tpos tneg den R))
      (shortPrefix (shortCutoff q t) q ordinal c K p a b tpos tneg den) (comparisonCost q R) (unit s) :=
  distance_congr (RawCharacterGrowingWeightName.sample_at s q ordinal a b tpos tneg den R).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (original_against_prefix s t q ordinal c K p a b tpos tneg den R h hst hStart hc hK hp)

def stridedComparisonCost (q R stride : PTm n) : PTm n :=
  (one+two*RawCharacterCofinalTail.geometricCost q R (two*stride))+(RawCharacterPrecision.rowCost+rowWeightCost)

ipra_subst stridedComparisonCost [RawCharacterCofinalTail.subst_geometricCost,RawCharacterPrecision.subst_rowCost,
  RawCharacterWeightPrecision.subst_rowWeightCost,two,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

/-- Shorten an actual later raw sample to an earlier cutoff of the same
strided schedule, keeping its later root and phase clocks. -/
theorem prune_strided_at_later_clocks (t T q ordinal a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride)
    (ht : Γ ⊢[PRAAx] le t T) (hStart : Γ ⊢[PRAAx] le R (shortCutoff q (stride*t))) :
    let U := stride*T
    Γ ⊢[PRAAx] distanceBounded
      (cofinalWeightSample U q ordinal a b tpos tneg den)
      (shortPrefix (shortCutoff q (stride*t)) q ordinal (cycleSamplePrecision q (cutoffClock q U)) (weightClock q U)
        (cutoffClock q U) a b tpos tneg den)
      (two*RawCharacterCofinalTail.geometricCost q R (two*stride)) (unit t) := by
  dsimp only
  let j := monus T t
  let U := stride*T
  let p := cutoffClock q U
  let K := weightClock q U
  let c := cycleSamplePrecision q p
  let d := two*stride
  have hstride := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have split : Γ ⊢[PRAAx] T ≐ t+j := eq_add_of_le ht
  have split' : Γ ⊢[PRAAx] U ≐ stride*(t+j) := congrMul (.eqRefl stride) split
  have hU : Γ ⊢[PRAAx] le (t+j) U :=
    le_congr split (.eqRefl _) (le_congr (one_mul T) (.eqRefl _) (mul_le_mul_right T hstride))
  have hpEq : Γ ⊢[PRAAx] two*U ≐ d*(t+j) :=
    (congrMul (.eqRefl two) split').eqTrans (by dsimp only [d]; ipra_ring)
  have hP : Γ ⊢[PRAAx] le (d*(t+j)) p :=
    le_congr hpEq (.eqRefl _)
      (le_trans (mul_le_mul_right U (le_succ_self two)) (le_add_left (num 3*U) q))
  have hC : Γ ⊢[PRAAx] le ((d+one)*(t+j)) p :=
    le_trans (le_congr ((congrAdd hpEq (.eqRefl (t+j))).eqTrans (by ipra_ring)) (by ipra_ring)
      (add_le_add₂ (le_refl (two*U)) hU)) (le_add_left (num 3*U) q)
  have cut (x : PTm n) : Γ ⊢[PRAAx] shortCutoff q (stride*x) ≐ q*unit (d*x) :=
    congrMul (.eqRefl q) (congrAp2 powF (by dsimp only [d]; ipra_ring) (.eqRefl two))
  have tail := RawCharacterCofinalTail.literal_raw_geometric_cofinal t j q ordinal p K p a b tpos tneg den R d
    h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₁
    h.andE₂.andE₂.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    (le_congr (.eqRefl _) (cut t) hStart) hP hC
  let packet := entry (block q) ordinal
  let x := CorrectedCharacterScheduledTail.tableData
    (NonprincipalExponentCoefficient.valueTable (sndT packet) q (fstT packet) c) q K p a b tpos tneg den
  have read (u v : PTm n) (e : Γ ⊢[PRAAx] u ≐ stride*v) :=
    GaussianRationalFiniteSum.sum_index_congr CorrectedCharacterWeightedTail.body
      ((cut v).eqSymm.eqTrans (cutoff_congr q e.eqSymm)) (.eqRefl x)
  exact distance_congr (read U (t+j) split') (read (stride*t) t (.eqRefl _)) (.eqRefl _) (.eqRefl _) tail

/-- An original observation at precision s and the short raw fold
with independently supplied clocks. The cutoff and its input precision
remain fixed while a later original observation is used in the proof. -/
theorem original_strided_against_prefix (s t q ordinal c K p a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride)
    (hst : Γ ⊢[PRAAx] le s t) (hStart : Γ ⊢[PRAAx] le R (shortCutoff q (stride*t)))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (inputPrecision s (shortCutoff q (stride*t)))) c)
    (hK : Γ ⊢[PRAAx] le (inputPrecision s (shortCutoff q (stride*t))) K)
    (hp : Γ ⊢[PRAAx] le (inputPrecision s (shortCutoff q (stride*t))) p) :
    Γ ⊢[PRAAx] distanceBounded
      (RawCharacterStridedName.sample s q ordinal a b tpos tneg den R stride)
      (shortPrefix (shortCutoff q (stride*t)) q ordinal c K p a b tpos tneg den) (stridedComparisonCost q R stride) (unit s) := by
  let H := shortCutoff q (stride*t)
  let P := inputPrecision s H
  let v := s+t+c+K+p
  let U := RawCharacterStridedName.stage v q R stride
  let T := stride*U
  let p' := cutoffClock q T
  let K' := weightClock q T
  let c' := cycleSamplePrecision q p'
  have hq := h.andE₁
  have ho := h.andE₂.andE₁
  have hb := h.andE₂.andE₂.andE₁
  have hd := h.andE₂.andE₂.andE₂.andE₂.andE₁
  have hstride := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hvU : Γ ⊢[PRAAx] le v U := le_add_right _ _
  have hvT : Γ ⊢[PRAAx] le v T :=
    le_trans hvU (le_congr (one_mul U) (.eqRefl _) (mul_le_mul_right U hstride))
  have hsv : Γ ⊢[PRAAx] le s v := le_of_eq_add (d := t+c+K+p) (by dsimp only [v]; ipra_ring)
  have htU : Γ ⊢[PRAAx] le t U := le_trans
    (le_of_eq_add (d := s+c+K+p) (by dsimp only [v]; ipra_ring)) hvU
  have hvp' := le_trans hvT (cutoff_clock_later q T)
  have hpp' : Γ ⊢[PRAAx] le p p' := le_trans
    (le_of_eq_add (d := s+t+c+K) (by dsimp only [v]; ipra_ring)) hvp'
  have hKK' : Γ ⊢[PRAAx] le K K' := le_trans
    (le_of_eq_add (d := s+t+c+p) (by dsimp only [v]; ipra_ring))
    (le_trans hvp' (le_add_right p' T))
  have hcc' : Γ ⊢[PRAAx] le c c' := le_trans
    (le_of_eq_add (d := s+t+K+p) (by dsimp only [v]; ipra_ring))
    (le_trans hvp' (cycle_clock_later q p'))
  have first := distance_symmetric _ _ _ _ (unit_positive s)
    (RawCharacterStridedName.later_sample s v q ordinal a b tpos tneg den R stride h hsv)
  have cut := distance_radius_mono_den (unit_positive s) (GaussianExponentialReference.unit_monotone hst)
    (prune_strided_at_later_clocks t U q ordinal a b tpos tneg den R stride h htU hStart)
  have row := RawCharacterPrecision.same_cutoff H q ordinal c c' K' p p' a b tpos tneg den P
    hq ho hd hc hcc' hp hpp'
  have weight := distance_radius_mono_den (unit_positive P) (GaussianExponentialReference.unit_monotone hK)
    (RawCharacterWeightPrecision.same_cutoff_weight H q ordinal c K K' p a b tpos tneg den hq ho hb hd hKK')
  have rows := distance_radius_mono _ _ _ _ RawCharacterPrecision.rowCost _ (unit_positive P) (unit_positive s)
    (accumulated_error s H RawCharacterPrecision.rowCost) row
  have weights := distance_radius_mono _ _ _ _ rowWeightCost _ (unit_positive P) (unit_positive s)
    (accumulated_error s H rowWeightCost) weight
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive s)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive s) first cut)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive s) rows weights)

theorem strided_name_against_prefix (s t q ordinal c K p a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride)
    (hst : Γ ⊢[PRAAx] le s t) (hStart : Γ ⊢[PRAAx] le R (shortCutoff q (stride*t)))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (inputPrecision s (shortCutoff q (stride*t)))) c)
    (hK : Γ ⊢[PRAAx] le (inputPrecision s (shortCutoff q (stride*t))) K)
    (hp : Γ ⊢[PRAAx] le (inputPrecision s (shortCutoff q (stride*t))) p) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 RawCharacterStridedName.nameF s (RawCharacterStridedName.data q ordinal a b tpos tneg den R stride))
      (shortPrefix (shortCutoff q (stride*t)) q ordinal c K p a b tpos tneg den) (stridedComparisonCost q R stride) (unit s) :=
  distance_congr (RawCharacterStridedName.sample_at s q ordinal a b tpos tneg den R stride).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (original_strided_against_prefix s t q ordinal c K p a b tpos tneg den R stride h hst hStart hc hK hp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterPrunedSampling
