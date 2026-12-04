import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelSampleProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterNamedBaseProduct
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-!
# A sampled Euler factor at a single prime

Multiplication of the literal character and weighted phase rows gives
the finite Euler error after reindexing positive prime multiples.
The two divisor prefixes have exactly the cutoffs d*L and L.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeFactor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qzero_add)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalReciprocal (bounded_product_one bound_congr)
open GaussianRationalMetric (bounded distanceBounded subst_distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianNameArithmetic (product_distance sum_distance)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply)
open GaussianRationalRiemannRefinement (sum_distance termsDistance)
open GaussianRationalMultiples (strideBody stride_at successor_stride)
open ComplexQuarticVariation (weightedPhase weighted_phase_bound subst_weightedPhase)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CorrectedCharacterWeightedTail (body)
open GeneratedExponentTables (count)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelCharacterSamples (sample subst_sample)
open ChangedLevelPrimePrefix (prefixData subst_prefixData removedPrefix source_row aligned_prefix_partition)
open ChangedLevelSampleProduct (sample_radius sample_product)
open RawCharacterWeightedPhaseAgreement (coordinate)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterNamedBaseProduct (raw_product productClock)
open RawCharacterPrunedSampling (shortPrefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def primeSample (q ordinal c K p d a b tpos tneg den : PTm n) : PTm n :=
  qmul (sample q ordinal c d) (weightedPhase K p a b tpos tneg den d)

ipra_subst primeSample

def sampleCost : PTm n := num 9*cyclicProductBudget+pw (num 3) (num 8)*num 316

ipra_subst sampleCost [cyclicProductBudget,CharacterRootWrappedProduct.wrapBudget,
  CharacterRootPhaseCutoffs.productBudget,pw,subst_ap2,two]

def rowClock (p d M a b tpos tneg den : PTm n) : PTm n :=
  rawClock (productClock p d M (coordinate a b tpos tneg den)) b

ipra_subst rowClock [rawClock,RawCharacterRealWeightAgreement.comparisonBit,
  coordinate,RawCharacterWeightedPhaseAgreement.ordinate,RawCharacterNamedRationalPower.weightCoordinate,
  GaussianDominantPairAlgebra.subst_radiusPoint,ComplexPhase.subst_numerator]

def clocks (L d K p a b tpos tneg den : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift L) ⟶
    le (rowClock (Syn.shift p) (Syn.shift d) (succ (var 0)) (Syn.shift a) (Syn.shift b) (Syn.shift tpos)
      (Syn.shift tneg) (Syn.shift den)) (Syn.shift K))

ipra_subst clocks [Syn.subst_shift,Syn.shift_subst]

private theorem clock_at (L d K p a b tpos tneg den i : PTm n)
    (h : Γ ⊢[PRAAx] clocks L d K p a b tpos tneg den) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] le (rowClock p d (succ i) a b tpos tneg den) K := by
  have e := h.allE i
  simp only [Fm.subst_imp,subst_lt,subst_le,subst_rowClock,
    ConciseIPRA.PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at e
  exact .impE e hi

private theorem weight_radius (p K N a b tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p a b tpos tneg den N) (num 3) one :=
  bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) (mul_le_mul_left (num 3) (rw_le K a b N)))
    (weighted_phase_bound K p a b tpos tneg den N (.andI hN hden))

/-- The original character times weight row at d*M agrees with the
product of the two original rows within a uniform dyadic error. -/
theorem one_product_row (q ordinal c K p d M a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hd : Γ ⊢[PRAAx] le one d) (hM : Γ ⊢[PRAAx] le one M) (hu : Γ ⊢[PRAAx] gcd d q ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] le (rowClock p d M a b tpos tneg den) K) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (primeSample q ordinal c K p d a b tpos tneg den) (primeSample q ordinal c K p M a b tpos tneg den))
      (primeSample q ordinal c K p (d*M) a b tpos tneg den) sampleCost (unit p) := by
  let A (X : PTm n) := sample q ordinal c X
  let W (X : PTm n) := weightedPhase K p a b tpos tneg den X
  have hChar := sample_product q ordinal c d M p hq hi hu hc
  have hWeight := distance_symmetric _ _ _ _ (unit_positive p) (raw_product p K d M a b tpos tneg den hd hM hb hden hK)
  have wCap : Γ ⊢[PRAAx] bounded (qmul (W d) (W M)) (num 9) one :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (bounded_product_one (weight_radius p K d a b tpos tneg den hd hden)
        (weight_radius p K M a b tpos tneg den hM hden))
  have product := product_distance (qmul (A d) (A M)) (A (d*M)) (qmul (W d) (W M)) (W (d*M))
    cyclicProductBudget (num 316) (unit p) (num 9) (pw (num 3) (num 8)) (unit_positive p)
    hChar hWeight wCap (sample_radius q ordinal c (d*M) hq hi)
  exact distance_congr (qmul_shuffle (A d) (W d) (A M) (W M)).eqSymm (.eqRefl _)
    (by unfold sampleCost; ipra_ring) (.eqRefl _) product

private theorem stride_product_row (q ordinal c K p d a b tpos tneg den i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hu : Γ ⊢[PRAAx] gcd d q ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] le (rowClock p d (succ i) a b tpos tneg den) K) :
    let X := prefixData q ordinal c K p a b tpos tneg den
    let u := primeSample q ordinal c K p d a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (inst2 (strideBody body) i (pairT d X))
      (inst2 (multiplyBody body) i (pairT u X)) sampleCost (unit p) := by
  let M := succ i
  let X := prefixData q ordinal c K p a b tpos tneg den
  let u := primeSample q ordinal c K p d a b tpos tneg den
  let out := primeSample q ordinal c K p (d*M) a b tpos tneg den
  have hraw := one_product_row q ordinal c K p d M a b tpos tneg den hq hi
    (Common.one_le_of_pos hd) (Common.one_le_succ i) hu hb hden hc hK
  have er := source_row q ordinal c K p a b tpos tneg den (pred (d*M)) hq
  have turn : Γ ⊢[PRAAx] inst2 body (pred (d*M)) X ≐ out := by
    refine er.eqTrans ?_
    change Γ ⊢[PRAAx] primeSample q ordinal c K p (succ (pred (d*M))) a b tpos tneg den ≐ out
    ipra_congr (primeSample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
      (var 6) (var 7) (var 8) (var 9) (var 10) : PTm 11)
      with [.eqRefl q,.eqRefl ordinal,.eqRefl c,.eqRefl K,.eqRefl p,successor_stride d i hd,
        .eqRefl a,.eqRefl b,.eqRefl tpos,.eqRefl tneg,.eqRefl den]
  have left := (stride_at body d i X).eqTrans
    ((qadd_congr (.eqRefl _) turn).eqTrans (qzero_add out (GaussianRationalHorner.qmul_canonical _ _)))
  have right := (multiply_body_at body u i X).eqTrans
    (qmul_congr (.eqRefl _) (source_row q ordinal c K p a b tpos tneg den i hq))
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ (unit_positive p) hraw)

theorem removed_prefix_factor (L q ordinal c K p d a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hu : Γ ⊢[PRAAx] gcd d q ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] clocks L d K p a b tpos tneg den) :
    Γ ⊢[PRAAx] distanceBounded (removedPrefix L q d ordinal c K p a b tpos tneg den)
      (qmul (primeSample q ordinal c K p d a b tpos tneg den)
        (shortPrefix L q ordinal c K p a b tpos tneg den)) (L*sampleCost) (unit p) := by
  let X := prefixData q ordinal c K p a b tpos tneg den
  let u := primeSample q ordinal c K p d a b tpos tneg den
  have rows : Γ ⊢[PRAAx] termsDistance (strideBody body) (multiplyBody body) L (pairT d X) (pairT u X)
      sampleCost (unit p) := by
    refine .allI (.impI ?_)
    let sh (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh L) :: Γ.map Fm.shift
    have hqs : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift.wk
    have hds : Δ ⊢[PRAAx] sh d ≐ succ (pred (sh d)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hd.shift.wk
    have hUs : Δ ⊢[PRAAx] gcd (sh d) (sh q) ≐ one := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_gcd',one,ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero] using hu.shift.wk
    have hs : Δ ⊢[PRAAx] clocks (sh L) (sh d) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_clocks] using hK.shift.wk
    have hcs : Δ ⊢[PRAAx] le (phasePrecisionFloor (sh p)) (sh c) := by simpa [Δ,sh,Fm.shift,Syn.shift] using hc.shift.wk
    have his : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by simpa [Δ,sh,Fm.shift,Syn.shift] using hi.shift.wk
    simpa only [Δ,sh,i,X,u,termsDistance,Syn.shift,subst_pairT,subst_prefixData,subst_primeSample,subst_unit,subst_sampleCost] using
      stride_product_row (sh q) (sh ordinal) (sh c) (sh K) (sh p) (sh d) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) i
        hqs his hds hUs ((Order.shift_one_le hb).wk) ((Order.shift_one_le hden).wk) hcs
        (clock_at (sh L) (sh d) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) i hs Prf.hyp0)
  exact distance_congr (.eqRefl _) (sum_multiply body u L X) (.eqRefl _) (.eqRefl _)
    (GaussianRationalRiemannRefinement.sum_distance _ _ L _ _ sampleCost (unit p) (unit_positive p) rows)

/-- Single-prime Euler comparison of the actual finite evaluations. Its
unequal divisor cutoffs are explicit so they can be paid by the raw tail
theorem when this comparison is lifted to names. -/
theorem aligned_euler_error (L q ordinal c K p d a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hd : Γ ⊢[PRAAx] prime d) (hu : Γ ⊢[PRAAx] gcd d q ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] clocks L d K p a b tpos tneg den) :
    Γ ⊢[PRAAx] distanceBounded
      (shortPrefix (d*L) q ordinal c K p a b tpos tneg den)
      (qadd (shortPrefix (d*L) (q*d) (changedIndex q (q*d) ordinal) c K p a b tpos tneg den)
        (qmul (primeSample q ordinal c K p d a b tpos tneg den)
          (shortPrefix L q ordinal c K p a b tpos tneg den))) (L*sampleCost) (unit p) := by
  let y := shortPrefix (d*L) (q*d) (changedIndex q (q*d) ordinal) c K p a b tpos tneg den
  have e := aligned_prefix_partition L q d ordinal c K p a b tpos tneg den hq hd hi
  have err := removed_prefix_factor L q ordinal c K p d a b tpos tneg den
    hq hi (prime_eq_succ_pred hd) hu hb hden hc hK
  have hSame := GaussianRationalPowerDifference.distance_refl_zero y (unit p) (unit_positive (Γ := Γ) p)
  exact distance_congr e.eqSymm (.eqRefl _) (zero_add _) (.eqRefl _)
    (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ (unit_positive p) hSame err)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeFactor
