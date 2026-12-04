import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimePrefix

/-!
# Common cutoff for the original and induced raw character

The prefix partition at a prime (d) uses length (dL). Choosing (L)
on the original modulus's geometric schedule puts (dL) on the induced
schedule at the same index. The original character reaches (dL) by a
whole-period Abel window with the same root, weight, and phase clocks.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelAlignedRawPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (pw_two_lt)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ChangedLevelCharacterSamples (filteredPrefix induced_short_prefix)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelExponentPacketValidity (changedIndex_live)
open ChangedLevelPrimePrefix (removedPrefix aligned_prefix_partition)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open ComplexQuarticDyadicTail (dyadic)
open CorrectedCharacterScheduledTail (tableData literal_raw_window_geometric_at_clock)
open CorrectedCharacterWeightedTail (body)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono_den distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GeneratedExponentTables (block count)
open NonprincipalExponentCoefficient (valueTable)
open RawCharacterPrunedSampling
  (shortCutoff shortPrefix inputPrecision stridedComparisonCost strided_name_against_prefix)
open RetainedCharacterDyadicCycle (cycleSamplePrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def alignedCutoff (q d t stride : PTm n) : PTm n := d*shortCutoff q (stride*t)

def extensionCost (q d R : PTm n) : PTm n :=
  let S := q*pred d
  (two*(q*(pw (num 3) (num 8)+one)))*(num 3+S*(num 9*R+two))+num 3*S

def sourceCost (q d R stride : PTm n) : PTm n :=
  stridedComparisonCost q R stride+extensionCost q d R

def sharedRootClock (s q d t stride : PTm n) : PTm n :=
  phasePrecisionFloor (inputPrecision s (alignedCutoff q d t stride))+
    cycleSamplePrecision q ((two*stride+one)*t)

ipra_subst alignedCutoff [shortCutoff,ComplexQuarticDyadicTail.subst_dyadic]
ipra_subst extensionCost [pw,subst_ap2,two,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
ipra_subst sourceCost [RawCharacterPrunedSampling.subst_stridedComparisonCost]
ipra_subst sharedRootClock [CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,inputPrecision,
  GaussianRootSchedule.subst_binaryLength,RetainedCharacterDyadicCycle.subst_cycleSamplePrecision,
  one,two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

theorem aligned_cutoff_exact (q d t stride : PTm n) :
    Γ ⊢[PRAAx] alignedCutoff q d t stride ≐ shortCutoff (q*d) (stride*t) := by
  unfold alignedCutoff shortCutoff
  ipra_ring

theorem cutoffs_ordered (q d t stride : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (shortCutoff q (stride*t)) (alignedCutoff q d t stride) :=
  le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (shortCutoff q (stride*t)) hd)

theorem shared_root_guards (s q d t stride : PTm n) :
    Γ ⊢[PRAAx] le (phasePrecisionFloor (inputPrecision s (alignedCutoff q d t stride)))
      (sharedRootClock s q d t stride) ⋏
      le (cycleSamplePrecision q ((two*stride+one)*t)) (sharedRootClock s q d t stride) :=
  .andI (le_add_right _ _) (le_add_left _ _)

private theorem exponent_le (r s : PTm n) (h : Γ ⊢[PRAAx] le (unit r) (unit s)) :
    Γ ⊢[PRAAx] le r s := by
  refine .orE (lt_or_le s r) ?_ Prf.hyp0
  exact le_lt_absurd _ h.wk (pw_two_lt Prf.hyp0)

private theorem binary_length_mono {x y : PTm n} (h : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] le (binaryLength x) (binaryLength y) := by
  refine .orE (lt_or_le (binaryLength y) (binaryLength x)) ?_ Prf.hyp0
  exact .botE _ (.impE (binary_length_minimal x (binaryLength y) Prf.hyp0)
    (le_trans h.wk (binary_length_correct y).andE₁))

private theorem short_prefix_congr (q ordinal c K p a b tpos tneg den : PTm n) {N M : PTm n}
    (e : Γ ⊢[PRAAx] N ≐ M) :
    Γ ⊢[PRAAx] shortPrefix N q ordinal c K p a b tpos tneg den ≐
      shortPrefix M q ordinal c K p a b tpos tneg den := by
  let T := entry (block q) ordinal
  let x := tableData (valueTable (sndT T) q (fstT T) c) q K p a b tpos tneg den
  exact GaussianRationalFiniteSum.sum_index_congr body e (.eqRefl x)

/-- The published strided-name cutoff at the source modulus extends
to the larger aligned cutoff under a shared root clock. -/
theorem source_prefix_extension (t q d ordinal c K p a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride)
    (hd : Γ ⊢[PRAAx] le one d) (hStart : Γ ⊢[PRAAx] le R (shortCutoff q (stride*t)))
    (hRoot : Γ ⊢[PRAAx] le (cycleSamplePrecision q ((two*stride+one)*t)) c)
    (hPhase : Γ ⊢[PRAAx] le ((two*stride)*t) p) :
    Γ ⊢[PRAAx] distanceBounded
      (shortPrefix (alignedCutoff q d t stride) q ordinal c K p a b tpos tneg den)
      (shortPrefix (shortCutoff q (stride*t)) q ordinal c K p a b tpos tneg den)
      (extensionCost q d R) (unit t) := by
  let D := two*stride
  let J := dyadic (stride*t)
  let U := (D+one)*t
  let W := pred d*J
  let S := q*pred d
  have base : Γ ⊢[PRAAx] unit (D*t) ≐ J :=
    congrAp2 powF (by dsimp only [D]; ipra_ring) (.eqRefl two)
  have jL : Γ ⊢[PRAAx] le J (q*J) :=
    le_congr (one_mul J) (.eqRefl _) (mul_le_mul_right J h.andE₁)
  have enough : Γ ⊢[PRAAx] le (unit (D*t)) (q*J) :=
    le_congr base.eqSymm (.eqRefl _) jL
  have lenEq : Γ ⊢[PRAAx] q*W ≐ S*J := by dsimp only [W,S]; ipra_ring
  have len : Γ ⊢[PRAAx] le (q*W) (S*unit (D*t)) :=
    le_congr (.eqRefl _) (lenEq.eqTrans (congrMul (.eqRefl S) base.eqSymm)) (le_refl (q*W))
  have split : Γ ⊢[PRAAx] d ≐ pred d+one :=
    (Common.pos_of_one_le hd).eqTrans (succ_eq_add_one (pred d))
  have aligned : Γ ⊢[PRAAx] q*J+q*W ≐ (pred d+one)*(q*J) := by dsimp only [W]; ipra_ring
  have cutoff : Γ ⊢[PRAAx] q*J+q*W ≐ alignedCutoff q d t stride :=
    aligned.eqTrans (congrMul split.eqSymm (.eqRefl (q*J)))
  have tail := literal_raw_window_geometric_at_clock J W q ordinal c U K p a b tpos tneg den R D t S
    h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₁
    h.andE₂.andE₂.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    hStart enough len hPhase (le_refl U) hRoot
  exact distance_congr (short_prefix_congr q ordinal c K p a b tpos tneg den cutoff)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) tail

/-- One pair of shared row clocks suffices for the original strided
name, its ordinary prefix of length (L), and its extended prefix of
length (dL). -/
theorem source_name_against_aligned_prefix (s t q d ordinal c K p a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride)
    (hd : Γ ⊢[PRAAx] le one d) (hst : Γ ⊢[PRAAx] le s t)
    (hStart : Γ ⊢[PRAAx] le R (shortCutoff q (stride*t)))
    (hRoot : Γ ⊢[PRAAx] le (cycleSamplePrecision q ((two*stride+one)*t)) c)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (inputPrecision s (alignedCutoff q d t stride))) c)
    (hK : Γ ⊢[PRAAx] le (inputPrecision s (alignedCutoff q d t stride)) K)
    (hp : Γ ⊢[PRAAx] le (inputPrecision s (alignedCutoff q d t stride)) p) :
    let y := ap2 RawCharacterStridedName.nameF s (RawCharacterStridedName.data q ordinal a b tpos tneg den R stride)
    Γ ⊢[PRAAx]
      distanceBounded y (shortPrefix (alignedCutoff q d t stride) q ordinal c K p a b tpos tneg den)
        (sourceCost q d R stride) (unit s) ⋏
      distanceBounded y (shortPrefix (shortCutoff q (stride*t)) q ordinal c K p a b tpos tneg den)
        (stridedComparisonCost q R stride) (unit s) := by
  dsimp only
  let L := shortCutoff q (stride*t)
  let N := alignedCutoff q d t stride
  let B := binaryLength N
  let D := two*stride
  let J := dyadic (stride*t)
  have increase := cutoffs_ordered (Γ := Γ) q d t stride hd
  have read : Γ ⊢[PRAAx] le (inputPrecision s L) (inputPrecision s N) :=
    add_le_add_left s (binary_length_mono increase)
  have clock : Γ ⊢[PRAAx] le (phasePrecisionFloor (inputPrecision s L)) c :=
    le_trans (add_le_add_right (num 526) read) hc
  have near := strided_name_against_prefix s t q ordinal c K p a b tpos tneg den R stride
    h hst hStart clock (le_trans read hK) (le_trans read hp)
  have base : Γ ⊢[PRAAx] unit (D*t) ≐ J :=
    congrAp2 powF (by dsimp only [D]; ipra_ring) (.eqRefl two)
  have jL : Γ ⊢[PRAAx] le J L :=
    le_congr (one_mul J) (.eqRefl _) (mul_le_mul_right J h.andE₁)
  have e : Γ ⊢[PRAAx] le (D*t) B :=
    exponent_le _ _ (le_trans (le_congr base.eqSymm (.eqRefl _) (le_trans jL increase))
      (binary_length_correct N).andE₁)
  have hPhase : Γ ⊢[PRAAx] le (D*t) p :=
    le_trans (le_trans e (le_add_left B s)) hp
  have ext := source_prefix_extension t q d ordinal c K p a b tpos tneg den R stride h hd hStart hRoot hPhase
  have far := distance_radius_mono_den (unit_positive s) (GaussianExponentialReference.unit_monotone hst)
    (distance_symmetric _ _ _ _ (unit_positive t) ext)
  exact .andI (distance_triangle_same _ _ _ _ _ _ (unit_positive s) near far) near

/-- At the very same aligned length and clocks, the filtered original
prefix is cofinal with the actual induced strided raw name. -/
theorem induced_name_against_filtered_prefix (s t q d ordinal c K p a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride)
    (hd : Γ ⊢[PRAAx] le one d) (hst : Γ ⊢[PRAAx] le s t)
    (hStart : Γ ⊢[PRAAx] le R (shortCutoff q (stride*t)))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (inputPrecision s (alignedCutoff q d t stride))) c)
    (hK : Γ ⊢[PRAAx] le (inputPrecision s (alignedCutoff q d t stride)) K)
    (hp : Γ ⊢[PRAAx] le (inputPrecision s (alignedCutoff q d t stride)) p) :
    let Q := q*d
    let j := changedIndex q Q ordinal
    Γ ⊢[PRAAx] distanceBounded
      (ap2 RawCharacterStridedName.nameF s (RawCharacterStridedName.data Q j a b tpos tneg den R stride))
      (filteredPrefix (alignedCutoff q d t stride) q Q ordinal c K p a b tpos tneg den)
      (stridedComparisonCost Q R stride) (unit s) := by
  dsimp only
  let Q := q*d
  let j := changedIndex q Q ordinal
  let N := alignedCutoff q d t stride
  have he := aligned_cutoff_exact (Γ := Γ) q d t stride
  have hq := Common.pos_of_one_le h.andE₁
  have hQ1 : Γ ⊢[PRAAx] le one Q := positive_product q d h.andE₁ hd
  have hQ := Common.pos_of_one_le hQ1
  have hdiv : Γ ⊢[PRAAx] dvd q Q := dvd_of_eq' hq (.eqRefl Q)
  have live := (changedIndex_live hq hQ hdiv h.andE₂.andE₁).andE₁
  have h' : Γ ⊢[PRAAx] RawCharacterStridedName.source Q j a b tpos tneg den R stride :=
    .andI hQ1 (.andI live h.andE₂.andE₂)
  have hP : Γ ⊢[PRAAx] inputPrecision s N ≐ inputPrecision s (shortCutoff Q (stride*t)) :=
    by ipra_congr (inputPrecision (var 0) (var 1) : PTm 2)
      with [.eqRefl s,he] using [inputPrecision,GaussianRootSchedule.subst_binaryLength]
  have hS : Γ ⊢[PRAAx] le R (shortCutoff Q (stride*t)) :=
    le_congr (.eqRefl _) he (le_trans hStart (cutoffs_ordered q d t stride hd))
  have new := strided_name_against_prefix s t Q j c K p a b tpos tneg den R stride h' hst hS
    (le_congr (congrAdd hP (.eqRefl (num 526))) (.eqRefl _) hc)
    (le_congr hP (.eqRefl _) hK) (le_congr hP (.eqRefl _) hp)
  have filtered := induced_short_prefix N q Q ordinal c K p a b tpos tneg den hq hQ hdiv h.andE₂.andE₁
  exact distance_congr (.eqRefl _)
    ((short_prefix_congr Q j c K p a b tpos tneg den he.eqSymm).eqTrans filtered)
    (.eqRefl _) (.eqRefl _) new

set_option maxHeartbeats 300000 in
/-- Subtracting the literal fold on the prime multiples at the common
cutoff is cofinal with the original induced character at the larger
modulus. The modulus and the prime may share a factor. -/
theorem induced_name_against_deleted_multiples (s t q d ordinal c K p a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride)
    (hd : Γ ⊢[PRAAx] prime d) (hst : Γ ⊢[PRAAx] le s t)
    (hStart : Γ ⊢[PRAAx] le R (shortCutoff q (stride*t)))
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (inputPrecision s (alignedCutoff q d t stride))) c)
    (hK : Γ ⊢[PRAAx] le (inputPrecision s (alignedCutoff q d t stride)) K)
    (hp : Γ ⊢[PRAAx] le (inputPrecision s (alignedCutoff q d t stride)) p) :
    let Q := q*d
    let j := changedIndex q Q ordinal
    let L := shortCutoff q (stride*t)
    let N := alignedCutoff q d t stride
    Γ ⊢[PRAAx] distanceBounded
      (ap2 RawCharacterStridedName.nameF s (RawCharacterStridedName.data Q j a b tpos tneg den R stride))
      (qsub (shortPrefix N q ordinal c K p a b tpos tneg den) (removedPrefix L q d ordinal c K p a b tpos tneg den))
      (stridedComparisonCost Q R stride) (unit s) := by
  dsimp only
  let Q := q*d
  let L := shortCutoff q (stride*t)
  let N := alignedCutoff q d t stride
  let j := changedIndex q Q ordinal
  let U := entry (block Q) j
  let x := tableData (valueTable (sndT U) Q (fstT U) c) Q K p a b tpos tneg den
  let kept := shortPrefix N Q j c K p a b tpos tneg den
  let removed := removedPrefix L q d ordinal c K p a b tpos tneg den
  have hq := Common.pos_of_one_le h.andE₁
  have hd1 := Common.one_le_of_pos (prime_eq_succ_pred hd)
  have hQ := Common.pos_of_one_le (positive_product q d h.andE₁ hd1)
  have hdiv : Γ ⊢[PRAAx] dvd q Q := dvd_of_eq' hq (.eqRefl Q)
  have raw := induced_name_against_filtered_prefix s t q d ordinal c K p a b tpos tneg den R stride
    h hd1 hst hStart hc hK hp
  have partition := aligned_prefix_partition L q d ordinal c K p a b tpos tneg den hq hd h.andE₂.andE₁
  have erased : Γ ⊢[PRAAx] qsub (shortPrefix N q ordinal c K p a b tpos tneg den) removed ≐ kept :=
    (qsub_congr (partition.eqTrans (qadd_commutative kept removed)) (.eqRefl removed)).eqTrans
      (qadd_sub_cancel removed kept (GaussianRationalFiniteSum.sum_canonical body N x))
  have filtered := induced_short_prefix N q Q ordinal c K p a b tpos tneg den hq hQ hdiv h.andE₂.andE₁
  exact distance_congr (.eqRefl _) (erased.eqTrans filtered).eqSymm (.eqRefl _) (.eqRefl _) raw

/-- A concrete geometric stage that dominates both the requested
precision and the initial ordinate threshold. -/
theorem cofinal_start (s q R stride : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hstride : Γ ⊢[PRAAx] le one stride) :
    Γ ⊢[PRAAx] le R (shortCutoff q (stride*(s+R))) := by
  have lift : Γ ⊢[PRAAx] le (s+R) (stride*(s+R)) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hstride)
  exact le_trans (RawCharacterCofinalTail.cutoff_cofinal q R hq)
    (mul_le_mul_left q (ComplexQuarticDyadicTail.dyadic_monotone (le_trans (le_add_left R s) lift)))

/-- At every requested precision there is an explicit cutoff and
shared-clock observation for the prime deletion identity. -/
theorem deleted_prefix_at_precision (s q d ordinal a b tpos tneg den R stride : PTm n)
    (h : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal a b tpos tneg den R stride)
    (hd : Γ ⊢[PRAAx] prime d) :
    let t := s+R
    let Q := q*d
    let j := changedIndex q Q ordinal
    let L := shortCutoff q (stride*t)
    let N := alignedCutoff q d t stride
    let c := sharedRootClock s q d t stride
    let p := inputPrecision s N
    Γ ⊢[PRAAx] distanceBounded
      (ap2 RawCharacterStridedName.nameF s (RawCharacterStridedName.data Q j a b tpos tneg den R stride))
      (qsub (shortPrefix N q ordinal c p p a b tpos tneg den) (removedPrefix L q d ordinal c p p a b tpos tneg den))
      (stridedComparisonCost Q R stride) (unit s) :=
  induced_name_against_deleted_multiples s (s+R) q d ordinal (sharedRootClock s q d (s+R) stride)
    _ _ a b tpos tneg den R stride h hd (le_add_right s R)
    (cofinal_start s q R stride h.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂)
    (shared_root_guards s q d (s+R) stride).andE₁ (le_refl _) (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelAlignedRawPrefix
