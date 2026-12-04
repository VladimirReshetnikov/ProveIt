import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeFactor
import IPRADerivations.Analysis.Beta.Endpoints.Upper.GaussianBetaUpperPowerCancellation
import IPRADerivations.Analysis.Gamma.EulerProducts.CanonicalProducts.Tails.GaussianGammaCanonicalTailExponential

/-!
# The exact initial term of the original sampled character series

At index one the retained digit gives exponent zero, the dyadic
root weight equals its denominator, and the harmonic logarithm is
exactly zero. Every sampled factor is therefore the rational one.
-/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeIdentity

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ChangedLevelCharacterSamples (sample)
open ChangedLevelPrimeFactor (primeSample)
open ChangedLevelExponentPacketValidity (sourceDigit_read)
open GeneratedExponentTables (block block_entry count retained_validity)
open RawExponentTableProgram (totientT)
open CharacterRootObservation (rootSample phaseInput subst_rootSample)
open ComplexLogarithmRemainder (code scale oneCode zeroCode subst_code subst_scale)
open StandardGaussianFiniteFolds (naturalPoint)
open GaussianRationalHorner (qmul qzero ofGaussian ofGaussian_congr ofGaussian_canonical ofGaussian_represents
  zero_represents canonical_unique)
open GaussianRationalSyntheticDivision (qzero_canonical qone_canonical qmul_congr qmul_zero_left)
open GaussianRationalReciprocal (qone qone_represents_scaled)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaCanonicalTailExponential (scalar_zero_point)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalFiniteSum (sum_index_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem root_at_zero (p h : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] rootSample p h zero ≐ qone := by
  have numerator : Γ ⊢[PRAAx] code (ZT.ofNat zero) (ZT.ofNat (two*zero)) ≐ (zeroCode : PTm n) := by
    change Γ ⊢[PRAAx] code (ZT.ofNat zero) (ZT.ofNat (two*zero)) ≐ code (ZT.ofNat zero) (ZT.ofNat zero)
    ipra_congr (code (ZT.ofNat zero) (ZT.ofNat (var 0)) : PTm 1) with [mul_zero two] using [ZT.subst,ZT.ofNat]
  have zeroFraction : Γ ⊢[PRAAx] ofGaussian (code (ZT.ofNat zero) (ZT.ofNat (two*zero))) h ≐ qzero :=
    (ofGaussian_congr numerator (.eqRefl h)).eqTrans
      (canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hh) qzero_canonical hh
        (ofGaussian_represents _ _ hh) (zero_represents h))
  have zeroPhase : Γ ⊢[PRAAx] phaseInput p h zero ≐ qzero :=
    (qmul_congr zeroFraction (.eqRefl _)).eqTrans (qmul_zero_left _)
  exact (sum_index_congr scalarBody (.eqRefl _) zeroPhase).eqTrans (scalar_zero_point _)

/-- The original generated character sample at the identity is exactly one. -/
theorem character_sample_one (q ordinal c : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q)) :
    Γ ⊢[PRAAx] sample q ordinal c one ≐ qone := by
  let T := entry (block q) ordinal
  let h := fstT T
  let r := rem one q
  let a := entry (sndT T) r
  have hOrder : Γ ⊢[PRAAx] h ≐ totientT q :=
    (congrFst (block_entry q ordinal ho)).eqTrans (fst_pair _ _)
  have hPositive : Γ ⊢[PRAAx] le one h :=
    le_congr (.eqRefl _) hOrder.eqSymm (Common.one_le_of_pos (AnalyticNumberTheory.Order.phi_pos hq))
  have digit : Γ ⊢[PRAAx] a ≐ one :=
    (sourceDigit_read q ordinal r ho (rem_lt' hq one)).eqTrans (retained_validity q ordinal ho).andE₁
  have exponent : Γ ⊢[PRAAx] monus a one ≐ zero :=
    (congrMonus digit (.eqRefl one)).eqTrans (monus_self one)
  have root : Γ ⊢[PRAAx] rootSample c h (monus a one) ≐ rootSample c h zero := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl c,.eqRefl h,exponent]
  have ne : Γ ⊢[PRAAx] neg ((one : PTm n) ≐ zero) := .impI (succ_ne_zero Prf.hyp0)
  have bit : Γ ⊢[PRAAx] monus one (eqb a zero) ≐ one :=
    (congrMonus (.eqRefl _) ((Common.congrEqb digit (.eqRefl _)).eqTrans (eqb_of_ne ne))).eqTrans (monus_zero _)
  have mask : Γ ⊢[PRAAx] naturalPoint (monus one (eqb a zero)) ≐ qone := by
    change Γ ⊢[PRAAx] naturalPoint (monus one (eqb a zero)) ≐ naturalPoint one
    ipra_congr (naturalPoint (var 0) : PTm 1) with [bit] using [NonprincipalExponentCoefficient.subst_naturalPoint]
  exact (qmul_congr mask (root.eqTrans (root_at_zero c h hPositive))).eqTrans (qmul_one_right _ qone_canonical)

/-- The literal dyadic weight at index one is exactly the rational one. -/
theorem real_weight_one (K a b : PTm n) :
    Γ ⊢[PRAAx] ComplexQuarticVariation.weight K a b one ≐ qone := by
  let D := unit K
  have exactWeight : Γ ⊢[PRAAx] rootWeight K a b one ≐ D := rw_one K a b
  have numerator : Γ ⊢[PRAAx] scale (rootWeight K a b one) oneCode ≐ scale D oneCode := by
    ipra_congr (scale (var 0) oneCode : PTm 1) with [exactWeight]
      using [subst_scale,ComplexLogarithmRemainder.subst_oneCode]
  have hD := unit_positive (Γ := Γ) K
  exact (ofGaussian_congr numerator (.eqRefl D)).eqTrans
    (canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hD) qone_canonical hD
      (ofGaussian_represents _ _ hD) (qone_represents_scaled D))

/-- Every precision of the literal harmonic phase at index one is exactly one. -/
theorem phase_one (p tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] ComplexPhase.sample p one tpos tneg den ≐ qone := by
  let R := ComplexPhase.radius one tpos tneg den
  let j := GaussianRadiusExponentialName.index R p
  let u := ComplexPhase.logClock (GaussianRadiusExponentialName.inputPrecision R p) one tpos tneg den
  let z := ComplexPhase.coefficient tpos tneg den
  have logZero : Γ ⊢[PRAAx] ComplexPhase.logSample u one ≐ qzero :=
    (GaussianGammaFiniteApproximantName.log_sample_at u one).eqSymm.eqTrans
      (GaussianBetaUpperPowerCancellation.integer_log_at_one u)
  have zeroPhase : Γ ⊢[PRAAx] GaussianFastValueCut.recode (qmul (ComplexPhase.logSample u one) z) ≐ qzero :=
    (GaussianNameArithmetic.recode_congr ((qmul_congr logZero (.eqRefl z)).eqTrans (qmul_zero_left z))).eqTrans
      (GaussianExponentialReference.recode_fixed _ qzero_canonical)
  have finite := ComplexPhase.sample_finite (Γ := Γ) p one tpos tneg den
  exact finite.eqTrans ((sum_index_congr scalarBody (.eqRefl (succ j)) zeroPhase).eqTrans (scalar_zero_point j))

theorem weighted_phase_one (K p a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] ComplexQuarticVariation.weightedPhase K p a b tpos tneg den one ≐ qone :=
  (qmul_congr (real_weight_one K a b) (phase_one p tpos tneg den)).eqTrans (qmul_one_right _ qone_canonical)

/-- The original sampled summand starts with the exact rational one,
for all of its sampling clocks. -/
theorem prime_sample_one (q ordinal c K p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q)) :
    Γ ⊢[PRAAx] primeSample q ordinal c K p one a b tpos tneg den ≐ qone :=
  (qmul_congr (character_sample_one q ordinal c hq ho) (weighted_phase_one K p a b tpos tneg den)).eqTrans
    (qmul_one_right _ qone_canonical)

theorem actual_prime_sample_one_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 10
    (((var 0 ≐ succ (pred (var 0))) ⋏ lt (var 1) (count (var 0))) ⟶
      primeSample (var 0) (var 1) (var 2) (var 3) (var 4) one
        (var 5) (var 6) (var 7) (var 8) (var 9) ≐ qone) :=
  closeUniv 10 (.impI (prime_sample_one _ _ _ _ _ _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeIdentity
