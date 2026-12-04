import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelAlignedRawPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelEulerFactorName
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeWeightClock
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelRepeatedPrime

/-!
# A named Euler step for the original retained raw evaluators

Both original observations use a prime-aligned finite prefix. The
omitted terms are compared with the sampled prime multiplier times a
shorter prefix, including the exact vanishing at a repeated prime.
The fixed dyadic error vanishes in the two regular point names.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelNamedEulerStep

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalHorner (qmul qzero qmul_canonical canonical canonical_congr positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (qone)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono
  distance_radius_mono_den distance_radius_mono_same)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr qmul_zero_left)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_at product_distance)
open GaussianFastValueCut (exponent distance_difference_same)
open GaussianNamedDiagonalRate (diagonalRate cross_of_diagonal_rate)
open GaussianNameEquivalence (crossEquivalent cross_diagonal_at point_at_later)
open GeneratedExponentTables (count)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelExponentPacketValidity (changedIndex_live)
open ChangedLevelAlignedRawPrefix (alignedCutoff sourceCost sharedRootClock cofinal_start shared_root_guards
  cutoffs_ordered source_name_against_aligned_prefix induced_name_against_deleted_multiples)
open ChangedLevelPrimePrefix (removedPrefix)
open ChangedLevelPrimeFactor (primeSample sampleCost removed_prefix_factor)
open ChangedLevelPrimeWeightClock (weightClockFor reserve_pays_baseline reserve_pays_clocks)
open ChangedLevelRepeatedPrime (dividing_prime_removed_zero dividing_prime_sample_zero)
open ChangedLevelEulerFactorName (factor factor_radius factor_against_name)
open RawCharacterPrunedSampling (shortCutoff shortPrefix inputPrecision stridedComparisonCost)
open RawCharacterRealWeightAgreement (rawClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev rawF := RawCharacterStridedName.nameF
abbrev factorF := ChangedLevelEulerFactorName.nameF
def productF : PR 2 := multiplyF rawF factorF

def sourceData (q ordinal a b tpos tneg den R stride : PTm n) : PTm n :=
  RawCharacterStridedName.data q ordinal a b tpos tneg den R stride

def targetData (q d ordinal a b tpos tneg den R stride : PTm n) : PTm n :=
  RawCharacterStridedName.data (q*d) (changedIndex q (q*d) ordinal) a b tpos tneg den R stride

def productData (q d ordinal a b tpos tneg den R stride : PTm n) : PTm n :=
  multiplyData rawF factorF (sourceData q ordinal a b tpos tneg den R stride)
    (ChangedLevelEulerFactorName.data q ordinal d a b tpos tneg den)

private theorem subst_changedIndex {k : ℕ} (σ : Fin n → PTm k) (q Q ordinal : PTm n) :
    Syn.subst σ (changedIndex q Q ordinal) =
      changedIndex (Syn.subst σ q) (Syn.subst σ Q) (Syn.subst σ ordinal) := by
  simp only [changedIndex,GeneratedExponentTables.indexOfRaw,LeanProofs.IPRA.Foundations.FilteredEnumeration.rank,
    subst_ap2,ChangedLevelExponentPacketValidity.subst_changedRaw]

ipra_subst sourceData [RawCharacterStridedName.subst_data]
ipra_subst targetData [RawCharacterStridedName.subst_data,subst_changedIndex]
ipra_subst productData [ChangedLevelEulerFactorName.subst_data]

private theorem target_source (q d ordinal a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] RawCharacterStridedName.source (q*d) (changedIndex q (q*d) ordinal) a b tpos tneg den R stride := by
  have hq := Common.pos_of_one_le h.andE₁
  have hQ := positive_product q d h.andE₁ hd
  have hdiv : Γ ⊢[PRAAx] dvd q (q*d) := dvd_of_eq' hq (.eqRefl _)
  have hi := changedIndex_live hq (Common.pos_of_one_le hQ) hdiv h.andE₂.andE₁
  exact .andI hQ (.andI hi.andE₁ h.andE₂.andE₂)

private theorem factor_source (q d ordinal a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] ChangedLevelEulerFactorName.source q ordinal d b den :=
  .andI h.andE₁ (.andI h.andE₂.andE₁
    (.andI hd (.andI h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₁)))

private theorem removed_close (L q ordinal c K p d a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hd : Γ ⊢[PRAAx] prime d) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (CharacterRootPhaseCutoffs.phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] ChangedLevelPrimeFactor.clocks L d K p a b tpos tneg den) :
    Γ ⊢[PRAAx] distanceBounded (removedPrefix L q d ordinal c K p a b tpos tneg den)
      (qmul (primeSample q ordinal c K p d a b tpos tneg den)
        (shortPrefix L q ordinal c K p a b tpos tneg den)) (L*sampleCost) (unit p) := by
  refine .orE (eq_or_ne (rem q d) zero) ?_ ?_
  · have e := dividing_prime_removed_zero L q ordinal c K p d a b tpos tneg den hq.wk ho.wk hd.wk Prf.hyp0
    have m := dividing_prime_sample_zero q ordinal c K p d a b tpos tneg den hq.wk ho.wk hd.wk Prf.hyp0
    let C := shortPrefix L q ordinal c K p a b tpos tneg den
    have z := (qmul_congr m (.eqRefl C)).eqTrans (qmul_zero_left C)
    have hD : (dvd d q :: Γ) ⊢[PRAAx] le one (unit p) := unit_positive p
    exact distance_radius_mono_same hD (zero_le _)
      (distance_congr e.eqSymm z.eqSymm (.eqRefl _) (.eqRefl _)
        (GaussianRationalPowerDifference.distance_refl_zero qzero (unit p) hD))
  · exact removed_prefix_factor L q ordinal c K p d a b tpos tneg den
      hq.wk ho.wk (prime_eq_succ_pred hd).wk (gcd_prime hd.wk Prf.hyp0) hb.wk hden.wk hc.wk hK.wk

private theorem finite_receiver (v y long short removed multiplier E F A B C H U D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hshort : Γ ⊢[PRAAx] canonical short)
    (hl : Γ ⊢[PRAAx] distanceBounded v long A D)
    (hs : Γ ⊢[PRAAx] distanceBounded v short B D)
    (ht : Γ ⊢[PRAAx] distanceBounded y (qsub long removed) C D)
    (hm : Γ ⊢[PRAAx] distanceBounded removed (qmul multiplier short) H D)
    (he : Γ ⊢[PRAAx] distanceBounded (qsub qone multiplier) E F D)
    (hc : Γ ⊢[PRAAx] bounded (qsub qone multiplier) ChangedLevelEulerFactorName.radius one)
    (hv : Γ ⊢[PRAAx] bounded v U one) :
    Γ ⊢[PRAAx] distanceBounded y (qmul v E) (C+(A+B+H)+(B*ChangedLevelEulerFactorName.radius+U*F)) D := by
  let z := qsub long removed
  let w := qsub short (qmul multiplier short)
  have prefixDistance := distance_triangle_same _ v _ _ _ _ hD (distance_symmetric _ _ _ _ hD hl) hs
  have difference : Γ ⊢[PRAAx] distanceBounded z w (A+B+H) D :=
    distance_difference_same _ _ _ _ _ _ _ hD prefixDistance hm
  have e : Γ ⊢[PRAAx] w ≐ qmul short (qsub qone multiplier) :=
    (qsub_congr (GaussianReciprocalHorner.qmul_one_right short hshort).eqSymm (qmul_commutative multiplier short)).eqTrans
      (GaussianRationalRoundedPower.multiplication_difference short qone multiplier)
  have prod := product_distance short v (qsub qone multiplier) E B F D _ U hD
    (distance_symmetric _ _ _ _ hD hs) he hc hv
  exact distance_triangle_same _ w _ _ _ _ hD
    (distance_triangle_same _ z _ _ _ _ hD ht difference)
    (distance_congr e.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) prod)

def comparisonCost (q d ordinal a b tpos tneg den R stride : PTm n) : PTm n :=
  let B := stridedComparisonCost q R stride
  let U := GaussianNameBounds.U rawF (sourceData q ordinal a b tpos tneg den R stride)
  two+(stridedComparisonCost (q*d) R stride+(sourceCost q d R stride+B+sampleCost)+
    (B*ChangedLevelEulerFactorName.radius+U*ChangedLevelEulerFactorName.cost))

ipra_subst comparisonCost [RawCharacterPrunedSampling.subst_stridedComparisonCost,
  ChangedLevelPrimeFactor.subst_sampleCost,ChangedLevelEulerFactorName.subst_cost,
  ChangedLevelEulerFactorName.radius,pw,subst_ap2,one,two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

theorem same_precision (s q d ordinal a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride)
    (hd : Γ ⊢[PRAAx] prime d) :
    Γ ⊢[PRAAx] distanceBounded (ap2 rawF s (targetData q d ordinal a b tpos tneg den R stride))
      (ap2 productF s (productData q d ordinal a b tpos tneg den R stride))
      (comparisonCost q d ordinal a b tpos tneg den R stride) (unit s) := by
  let x := sourceData q ordinal a b tpos tneg den R stride
  let y := targetData q d ordinal a b tpos tneg den R stride
  let f := ChangedLevelEulerFactorName.data q ordinal d a b tpos tneg den
  let U := GaussianNameBounds.U rawF x
  let u := exponent (multiplyModulus rawF factorF x f) s
  let t := u+R
  let L := shortCutoff q (stride*t)
  let N := alignedCutoff q d t stride
  let p := inputPrecision u N
  let c := sharedRootClock u q d t stride
  let K₀ := p+rawClock p b
  let K := weightClockFor L p d a b tpos tneg den K₀
  let multiplier := primeSample q ordinal c K p d a b tpos tneg den
  let C := shortPrefix L q ordinal c K p a b tpos tneg den
  have hd₁ := Common.one_le_of_pos (prime_eq_succ_pred hd)
  have hr := cofinal_start u q R stride h.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have hc := shared_root_guards (Γ := Γ) u q d t stride
  have hWeight : Γ ⊢[PRAAx] le K₀ K := reserve_pays_baseline L p d a b tpos tneg den K₀
  have hK := le_trans (le_add_right p (rawClock p b)) hWeight
  have hKu := le_trans (le_add_left (rawClock p b) p) hWeight
  have hSrc := source_name_against_aligned_prefix u t q d ordinal c K p a b tpos tneg den R stride
    h hd₁ (le_add_right u R) hr hc.andE₂ hc.andE₁ hK (le_refl p)
  have hInd := induced_name_against_deleted_multiples u t q d ordinal c K p a b tpos tneg den R stride
    h hd (le_add_right u R) hr hc.andE₁ hK (le_refl p)
  have hFactor := factor_source q d ordinal a b tpos tneg den R stride h hd₁
  have hup : Γ ⊢[PRAAx] le u p := le_add_right u _
  have hFloor : Γ ⊢[PRAAx] le (CharacterRootPhaseCutoffs.phasePrecisionFloor u) c :=
    le_trans (add_le_add_right (num 526) hup) hc.andE₁
  have hFactorClose := factor_against_name u q ordinal d a b tpos tneg den c K p hFactor hFloor hup hKu
  have hFactorRadius := factor_radius q ordinal c K p d a b tpos tneg den hFactor
  have hR := removed_close L q ordinal c K p d a b tpos tneg den
    (Common.pos_of_one_le h.andE₁) h.andE₂.andE₁ hd h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₁
    hc.andE₁ (reserve_pays_clocks L p d a b tpos tneg den K₀)
  have len : Γ ⊢[PRAAx] le L (unit (GaussianRootSchedule.binaryLength N)) :=
    le_trans (cutoffs_ordered q d t stride hd₁) (GaussianRootSchedule.binary_length_correct N).andE₁
  have pay : Γ ⊢[PRAAx] le ((L*sampleCost)*unit u) (sampleCost*unit p) :=
    le_congr (by ipra_ring) (congrMul (.eqRefl _) (pw_add two u (GaussianRootSchedule.binaryLength N)).eqSymm)
      (mul_le_mul_left sampleCost (mul_le_mul_left (unit u) len))
  have hPaid := distance_radius_mono _ _ _ _ _ _ (unit_positive p) (unit_positive u) pay hR
  have hSourcePoint := RawCharacterStridedName.name_pointCN q ordinal a b tpos tneg den R stride h
  have hBound : Γ ⊢[PRAAx] bounded (ap2 rawF u x) U one := GaussianNameBounds.sample_bound rawF x u hSourcePoint
  have hCanon : Γ ⊢[PRAAx] canonical C :=
    GaussianRationalFiniteSum.sum_canonical CorrectedCharacterWeightedTail.body _
      (ChangedLevelPrimePrefix.prefixData q ordinal c K p a b tpos tneg den)
  have near := finite_receiver (ap2 rawF u x) (ap2 rawF u y)
    (shortPrefix N q ordinal c K p a b tpos tneg den) C (removedPrefix L q d ordinal c K p a b tpos tneg den)
    multiplier (ap2 factorF u f) ChangedLevelEulerFactorName.cost (sourceCost q d R stride)
    (stridedComparisonCost q R stride) (stridedComparisonCost (q*d) R stride) sampleCost U (unit u)
    (unit_positive u) hCanon hSrc.andE₁ hSrc.andE₂ hInd hPaid hFactorClose hFactorRadius hBound
  have hFar := distance_radius_mono_den (unit_positive s)
    (GaussianExponentialReference.unit_monotone (le_add_right s _)) near
  have targetPoint := RawCharacterStridedName.name_pointCN (q*d) (changedIndex q (q*d) ordinal) a b tpos tneg den R stride
    (target_source q d ordinal a b tpos tneg den R stride h hd₁)
  have targetNear := point_at_later rawF y s u targetPoint (le_add_right s _)
  have productAt : Γ ⊢[PRAAx] ap2 productF s (productData q d ordinal a b tpos tneg den R stride) ≐
      qmul (ap2 rawF u x) (ap2 factorF u f) :=
    (multiply_at rawF factorF x f s).eqTrans (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _))
  exact distance_congr (.eqRefl _) productAt.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_triangle_same _ (ap2 rawF u y) _ _ _ _ (unit_positive s)
      (distance_symmetric _ _ _ _ (unit_positive s) targetNear) hFar)

/-- The original retained name at the induced character equals the regular
product of the source name and the literal Euler factor for every prime. -/
theorem cross_agreement (q d ordinal a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride)
    (hd : Γ ⊢[PRAAx] prime d) :
    Γ ⊢[PRAAx] crossEquivalent rawF productF
      (targetData q d ordinal a b tpos tneg den R stride)
      (productData q d ordinal a b tpos tneg den R stride) := by
  let x := sourceData q ordinal a b tpos tneg den R stride
  let y := targetData q d ordinal a b tpos tneg den R stride
  let z := productData q d ordinal a b tpos tneg den R stride
  let f := ChangedLevelEulerFactorName.data q ordinal d a b tpos tneg den
  let C := comparisonCost q d ordinal a b tpos tneg den R stride
  have hd₁ := Common.one_le_of_pos (prime_eq_succ_pred hd)
  have cx := RawCharacterStridedName.name_pointCN q ordinal a b tpos tneg den R stride h
  have cy := RawCharacterStridedName.name_pointCN (q*d) (changedIndex q (q*d) ordinal) a b tpos tneg den R stride
    (target_source q d ordinal a b tpos tneg den R stride h hd₁)
  have cf := ChangedLevelEulerFactorName.name_pointCN q ordinal d a b tpos tneg den
    (factor_source q d ordinal a b tpos tneg den R stride h hd₁)
  have cz := GaussianNameArithmetic.multiply_fast rawF factorF x f cx cf
  have diagonal : Γ ⊢[PRAAx] diagonalRate rawF productF y z C := by
    refine .allI ?_
    let sh (v : PTm n) := Syn.shift v
    have hs : Γ.map Fm.shift ⊢[PRAAx] RawCharacterStridedName.source
        (sh q) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R) (sh stride) := by
      simpa only [sh,Fm.shift,Syn.shift,RawCharacterStridedName.subst_source] using h.shift
    have hp : Γ.map Fm.shift ⊢[PRAAx] prime (sh d) := AnalyticNumberTheory.Fermat.prime_shift hd
    simpa only [diagonalRate,y,z,C,sh,Syn.shift,subst_targetData,subst_productData,subst_comparisonCost] using
      same_precision (var 0) (sh q) (sh d) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg)
        (sh den) (sh R) (sh stride) hs hp
  exact cross_of_diagonal_rate rawF productF y z C cy cz diagonal

theorem prime_step_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 10
    ((RawCharacterStridedName.source (var 0) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) ⋏
      prime (var 1)) ⟶
      crossEquivalent rawF productF
        (targetData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9))
        (productData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9))) :=
  closeUniv 10 (.impI (cross_agreement _ _ _ _ _ _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

theorem source_sample_canonical (s q ordinal a b tpos tneg den R stride : PTm n) :
    Γ ⊢[PRAAx] canonical (ap2 rawF s (sourceData q ordinal a b tpos tneg den R stride)) := by
  apply canonical_congr (RawCharacterStridedName.sample_at s q ordinal a b tpos tneg den R stride)
  unfold RawCharacterStridedName.sample RawCharacterWeightPrecision.cofinalWeightSample
    RawCharacterPrecision.cofinalSample CorrectedCharacterScheduledTail.rawFiniteValue
  exact GaussianRationalFiniteSum.sum_canonical _ _ _

def singleClockCost (q ordinal a b tpos tneg den R stride : PTm n) : PTm n :=
  two+two*ChangedLevelEulerFactorName.radius+GaussianNameBounds.U rawF (sourceData q ordinal a b tpos tneg den R stride)*two

/-- The prime-step identity at one common numerical clock, using the
literal rational product rather than the normalized product program. -/
theorem single_clock_error (s q d ordinal a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride)
    (hd : Γ ⊢[PRAAx] prime d) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 rawF s (targetData q d ordinal a b tpos tneg den R stride))
      (qmul (ap2 rawF s (sourceData q ordinal a b tpos tneg den R stride))
        (ap2 factorF s (ChangedLevelEulerFactorName.data q ordinal d a b tpos tneg den)))
      (singleClockCost q ordinal a b tpos tneg den R stride) (unit s) := by
  let x := sourceData q ordinal a b tpos tneg den R stride
  let f := ChangedLevelEulerFactorName.data q ordinal d a b tpos tneg den
  let z := productData q d ordinal a b tpos tneg den R stride
  let u := exponent (multiplyModulus rawF factorF x f) s
  let U := GaussianNameBounds.U rawF x
  let W : PTm n := ChangedLevelEulerFactorName.radius
  have hs : Γ ⊢[PRAAx] le s u := le_add_right _ _
  have hf := factor_source q d ordinal a b tpos tneg den R stride h (Common.one_le_of_pos (prime_eq_succ_pred hd))
  have cx := RawCharacterStridedName.name_pointCN q ordinal a b tpos tneg den R stride h
  have cf := ChangedLevelEulerFactorName.name_pointCN q ordinal d a b tpos tneg den hf
  have sourceBound := GaussianNameBounds.sample_bound rawF x s cx
  have factorBound := ChangedLevelEulerFactorName.name_bound u q ordinal d a b tpos tneg den hf
  have approx := product_distance (ap2 rawF u x) (ap2 rawF s x) (ap2 factorF u f) (ap2 factorF s f)
    two two (unit s) W U (unit_positive s)
    (point_at_later rawF x s u cx hs) (point_at_later factorF f s u cf hs) factorBound sourceBound
  have read := (multiply_at (Γ := Γ) rawF factorF x f s).eqTrans
    (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _))
  have near := distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) approx
  have primeStep := cross_diagonal_at s (cross_agreement q d ordinal a b tpos tneg den R stride h hd)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold singleClockCost; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ (ap2 productF s z) _ _ _ _ (unit_positive s) primeStep near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelNamedEulerStep
