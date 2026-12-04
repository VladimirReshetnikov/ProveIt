import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelRawSampleChain
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.ConvolutionDivisorWeights
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelCorrectionName

/-!
# The named Euler identity for arbitrary positive dividing levels

The finite sampled identity uses a dyadic numerator fixed independently
of the numerical clock. The cofinal point-name product preserves it.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelNamedEulerQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono_den)
open GaussianNameEquivalence (crossEquivalent point_at_later)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_at multiply_fast)
open GaussianFastValueCut (exponent)
open GaussianNamedDiagonalRate (diagonalRate cross_of_diagonal_rate)
open ChangedLevelNamedEulerStep (rawF)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelExponentPacketValidity (changedIndex_live)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem retimed_error (s u v x y C A B P : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN rawF x) (hy : Γ ⊢[PRAAx] pointCN rawF y)
    (hs : Γ ⊢[PRAAx] le s u) (hu : Γ ⊢[PRAAx] le u v)
    (hB : Γ ⊢[PRAAx] bounded C B one)
    (he : Γ ⊢[PRAAx] P ≐ qmul (ap2 rawF u x) C)
    (hr : Γ ⊢[PRAAx] distanceBounded (ap2 rawF v y) (qmul (ap2 rawF v x) C) A (unit v)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 rawF s y) P (two+A+B*two) (unit s) := by
  let X := ap2 rawF v x
  let Y := ap2 rawF v y
  let W := ap2 rawF u x
  have ds : Γ ⊢[PRAAx] le one (unit s) := unit_positive s
  have hs' := GaussianExponentialReference.unit_monotone hs
  have hv' := GaussianExponentialReference.unit_monotone (le_trans hs hu)
  have hdY := distance_symmetric _ _ _ _ ds (point_at_later rawF y s v hy (le_trans hs hu))
  have hdX := distance_mul_left_one (unit_positive u) hB (point_at_later rawF x u v hx hu)
  have hdP : Γ ⊢[PRAAx] distanceBounded (qmul X C) P (B*two) (unit s) :=
    distance_congr (qmul_commutative C X) ((qmul_commutative C W).eqTrans he.eqSymm)
      (.eqRefl _) (.eqRefl _) (distance_radius_mono_den ds hs' hdX)
  exact distance_triangle_same _ (qmul X C) _ _ _ _ ds
    (distance_triangle_same _ Y _ _ _ _ ds hdY (distance_radius_mono_den ds hv' hr)) hdP

abbrev correctionF := ChangedLevelCorrectionName.nameF

def sourceData (q ordinal a b tpos tneg den R stride : PTm n) : PTm n :=
  RawCharacterStridedName.data q ordinal a b tpos tneg den R stride

def targetData (q Q ordinal a b tpos tneg den R stride : PTm n) : PTm n :=
  sourceData Q (changedIndex q Q ordinal) a b tpos tneg den R stride

def correctionData (q Q ordinal a b tpos tneg den : PTm n) : PTm n :=
  ChangedLevelCorrectionName.data q (quo Q q) ordinal a b tpos tneg den

def productF : PR 2 := multiplyF rawF correctionF

def productData (q Q ordinal a b tpos tneg den R stride : PTm n) : PTm n :=
  multiplyData rawF correctionF (sourceData q ordinal a b tpos tneg den R stride)
    (correctionData q Q ordinal a b tpos tneg den)

def cost (q Q ordinal a b tpos tneg den R stride : PTm n) : PTm n :=
  two+ChangedLevelRawSampleChain.budget q (quo Q q) ordinal a b tpos tneg den R stride+
    ChangedLevelCorrectionName.radius q (quo Q q)*two

private theorem subst_changedIndex {k : ℕ} (σ : Fin n → PTm k) (q Q ordinal : PTm n) :
    Syn.subst σ (changedIndex q Q ordinal) =
      changedIndex (Syn.subst σ q) (Syn.subst σ Q) (Syn.subst σ ordinal) := by
  simp only [changedIndex,GeneratedExponentTables.indexOfRaw,LeanProofs.IPRA.Foundations.FilteredEnumeration.rank,
    subst_ap2,ChangedLevelExponentPacketValidity.subst_changedRaw]

ipra_subst sourceData [RawCharacterStridedName.subst_data]
ipra_subst targetData [subst_changedIndex]
ipra_subst correctionData [ChangedLevelCorrectionName.subst_data]
ipra_subst productData
ipra_subst cost [ChangedLevelRawSampleChain.subst_budget,ChangedLevelCorrectionName.subst_radius,
  two,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

private theorem target_source (q Q ordinal a b tpos tneg den R stride : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hd : Γ ⊢[PRAAx] dvd q Q)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride) :
    Γ ⊢[PRAAx] RawCharacterStridedName.source Q (changedIndex q Q ordinal) a b tpos tneg den R stride :=
  .andI (Common.one_le_of_pos hQ) (.andI
    (changedIndex_live (Common.pos_of_one_le h.andE₁) hQ hd h.andE₂.andE₁).andE₁ h.andE₂.andE₂)

private theorem correction_source (q ordinal a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride) :
    Γ ⊢[PRAAx] ChangedLevelCorrectionName.source q ordinal b den :=
  .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₁))
private theorem same_precision (s q Q ordinal a b tpos tneg den R stride : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hd : Γ ⊢[PRAAx] dvd q Q)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 rawF s (targetData q Q ordinal a b tpos tneg den R stride))
      (ap2 productF s (productData q Q ordinal a b tpos tneg den R stride))
      (cost q Q ordinal a b tpos tneg den R stride) (unit s) := by
  let m := quo Q q
  let x := sourceData q ordinal a b tpos tneg den R stride
  let y := targetData q Q ordinal a b tpos tneg den R stride
  let f := correctionData q Q ordinal a b tpos tneg den
  let u := exponent (multiplyModulus rawF correctionF x f) s
  let v := ChangedLevelCorrectionName.clock u q m
  let C := ap2 correctionF u f
  let Z := ChangedLevelNamedFactorTable.table v q m ordinal a b tpos tneg den
  have hx := RawCharacterStridedName.name_pointCN q ordinal a b tpos tneg den R stride h
  have hy := RawCharacterStridedName.name_pointCN Q (changedIndex q Q ordinal) a b tpos tneg den R stride
    (target_source q Q ordinal a b tpos tneg den R stride hQ hd h)
  have hf := correction_source q ordinal a b tpos tneg den R stride h
  have hC := ChangedLevelCorrectionName.name_bound u q m ordinal a b tpos tneg den hf
  have read := (multiply_at (Γ := Γ) rawF correctionF x f s).eqTrans
    (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _))
  have eQ := LeanProofs.IPRA.DiophantineNumberTheory.Coprime.eq_of_dvd' (Common.pos_of_one_le h.andE₁) hd
  have adapt : Γ ⊢[PRAAx] GaussianEulerCorrection.correction (q*m) Z ≐
      ChangedLevelRawSampleChain.correctionAt v q Q ordinal a b tpos tneg den := by
    unfold ChangedLevelRawSampleChain.correctionAt
    ipra_congr (GaussianEulerCorrection.correction (var 0) (var 1) : PTm 2)
      with [eQ.eqSymm,.eqRefl Z] using [GaussianEulerCorrection.subst_correction]
  have er := (ChangedLevelCorrectionName.name_at (Γ := Γ) u q m ordinal a b tpos tneg den).eqTrans adapt
  have sampled := ChangedLevelRawSampleChain.sampled_correction v q Q ordinal a b tpos tneg den R stride hQ hd h
  have compared := distance_congr (.eqRefl _) (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) er.eqSymm)
    (.eqRefl _) (.eqRefl _) sampled
  exact retimed_error s u v x y C _ _ _ hx hy (le_add_right _ _)
    (GaussianUniformSampledProductName.clock_later _ _ _) hC read compared

/-- The original raw name at the induced packet is cross-equivalent to
the original source name times the regular finite Euler correction. -/
theorem cross_agreement (q Q ordinal a b tpos tneg den R stride : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hd : Γ ⊢[PRAAx] dvd q Q)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride) :
    Γ ⊢[PRAAx] crossEquivalent rawF productF
      (targetData q Q ordinal a b tpos tneg den R stride)
      (productData q Q ordinal a b tpos tneg den R stride) := by
  let x := sourceData q ordinal a b tpos tneg den R stride
  let y := targetData q Q ordinal a b tpos tneg den R stride
  let f := correctionData q Q ordinal a b tpos tneg den
  let z := productData q Q ordinal a b tpos tneg den R stride
  let A := cost q Q ordinal a b tpos tneg den R stride
  have hx := RawCharacterStridedName.name_pointCN q ordinal a b tpos tneg den R stride h
  have hy := RawCharacterStridedName.name_pointCN Q (changedIndex q Q ordinal) a b tpos tneg den R stride
    (target_source q Q ordinal a b tpos tneg den R stride hQ hd h)
  have hf := ChangedLevelCorrectionName.name_pointCN q (quo Q q) ordinal a b tpos tneg den
    (correction_source q ordinal a b tpos tneg den R stride h)
  have hz := multiply_fast rawF correctionF x f hx hf
  have rate : Γ ⊢[PRAAx] diagonalRate rawF productF y z A := by
    refine .allI ?_
    let sh (v : PTm n) := Syn.shift v
    have hh : Γ.map Fm.shift ⊢[PRAAx] RawCharacterStridedName.source (sh q) (sh ordinal) (sh a) (sh b)
        (sh tpos) (sh tneg) (sh den) (sh R) (sh stride) := by
      simpa only [sh,Fm.shift,Syn.shift,RawCharacterStridedName.subst_source] using h.shift
    simpa only [diagonalRate,y,z,A,sh,Syn.shift,subst_targetData,subst_productData,subst_cost] using
      same_precision (var 0) (sh q) (sh Q) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
        (sh R) (sh stride) (Common.pos_shift hQ) (AnalyticNumberTheory.ConvolutionDivisorWeights.dvd_shift hd) hh
  exact cross_of_diagonal_rate rawF productF y z A hy hz rate

theorem quotient_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 10
    (((var 1 ≐ succ (pred (var 1))) ⋏ dvd (var 0) (var 1) ⋏
      RawCharacterStridedName.source (var 0) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9)) ⟶
    crossEquivalent rawF productF
      (targetData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9))
      (productData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9))) :=
  closeUniv 10 (.impI (cross_agreement _ _ _ _ _ _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelNamedEulerQuotient
