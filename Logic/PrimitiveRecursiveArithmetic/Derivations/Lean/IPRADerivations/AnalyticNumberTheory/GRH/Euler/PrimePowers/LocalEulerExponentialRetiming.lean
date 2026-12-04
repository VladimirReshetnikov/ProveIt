import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.LocalEulerObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterNamedBaseProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticOrdinate

/-!
# Retiming the original finite exponential at a report vertex

The table's finite sum can query exactly the harmonic observation
used by the named exponential. A computed table clock achieves this
without changing the finite sum or its original geometric radius.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LocalEulerExponentialRetiming

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code normSq normSq_code normSq_neg eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_add im_add re_neg im_neg)
open GaussianRationalHorner (canonical_pair canonical_unique ofGaussian ofGaussian_canonical ofGaussian_represents
  represents represents_congr scalar_congr qadd_represents qadd_canonical)
open GaussianRationalMetric (bounded distanceBounded qnegative qnegative_represents qnegative_canonical)
open GaussianRationalReciprocal (bound_congr bounded_product)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open GaussianRadiusExponentialName (input inputPrecision index boundedSamples data sample_at)
open GaussianGammaFiniteApproximantName (logF log_sample_at log_regular logExponentF logExponentData log_exponent_regular
  exponential_input exponentialInputData)
open GaussianNameArithmetic (multiplyModulus multiply_at recode_congr)
open GaussianGammaCanonicalExponent (constantF constant_at)
open LocalEulerObservation (negativeVertex vertexRadius logPrecision exponential)
open GaussianRationalExponentialTail (lastIndex)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianCoefficientNameBounds (unit unit_positive)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)
open GaussianNameEquivalence (cross_diagonal_at cross_symm cross_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

/-- The exact numerator of the uncentered report vertex. -/
def vertexCode (S H i j : PTm n) : PTm n := code (ZT.ofNat i) ⟨j,S*H⟩

ipra_subst vertexCode [ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat]

theorem raw_coordinate_eq (S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] coordinate i S j (S*H) S ≐ ofGaussian (vertexCode S H i j) S := by
  let A := GaussianDominantPairAlgebra.radiusNumerator i
  let B := ComplexPhase.numerator j (S*H)
  have hReal := GaussianDominantPairAlgebra.radius_represents i S hS
  have hImag : Γ ⊢[PRAAx] represents (ordinate j (S*H) S) B S := ofGaussian_represents _ _ hS
  have hCode : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.add A B)
      (vertexCode S H i j) := by
    apply equal_of_values
    · rw [re_add]
      dsimp only [A,B,vertexCode,GaussianDominantPairAlgebra.radiusNumerator,ComplexPhase.numerator]
      simp only [eval_re_code,ZT.toZ_ofNat]
      ipra_simps
      ring
    · rw [im_add]
      dsimp only [A,B,vertexCode,GaussianDominantPairAlgebra.radiusNumerator,ComplexPhase.numerator]
      simp only [eval_im_code]
      simp only [ZT.ofNat,ZT.toZ]
      ipra_simps
      ring
  exact canonical_unique _ _ _ _ (qadd_canonical _ _) (ofGaussian_canonical _ _ hS) hS
    (represents_congr (.eqRefl _) hCode (.eqRefl _) (qadd_represents _ _ _ _ _ hS hReal hImag))
    (ofGaussian_represents _ _ hS)

/-- The table's negative coordinate and the signed raw coordinate
are exactly equal Gaussian-rational codes. -/
theorem negative_vertex_eq (S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] negativeVertex S H i j ≐ qnegative (ofGaussian (vertexCode S H i j) S) := by
  let C := ComplexLogarithmRemainder.neg (vertexCode S H i j)
  have hRep : Γ ⊢[PRAAx] represents (negativeVertex S H i j) C S := by
    refine .andI
      (scalar_congr (fst_pair _ _).eqSymm ?_ (.eqRefl _) (normalize_preserves_value _ _ hS))
      (scalar_congr (snd_pair _ _).eqSymm ?_ (.eqRefl _) (normalize_preserves_value _ _ hS))
    · apply ZT.derive
      dsimp only [C]
      rw [re_neg,vertexCode,eval_re_code,ZT.toZ_ofNat]
      simp only [ZT.toZ]
      ipra_simps
      ring
    · apply ZT.derive
      dsimp only [C]
      rw [im_neg,vertexCode,eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  exact canonical_unique _ _ _ _ (canonical_pair _ _ (normalize_well_formed _ _ hS)
    (normalize_well_formed _ _ hS)) (qnegative_canonical _) hS hRep
    (qnegative_represents _ _ _ (ofGaussian_represents _ _ hS))

private theorem vertex_bound (S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*H*S)) :
    Γ ⊢[PRAAx] bounded (negativeVertex S H i j) (vertexRadius H) one := by
  refine bound_congr (negative_vertex_eq S H i j hS).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRationalReciprocal.bounded_negative _ _ _ (le_refl one) ?_)
  apply GaussianRationalMetric.bounded_of_cleared _ _ S _ one hS (le_refl one)
    (ofGaussian_represents _ _ hS)
  have hi' := Common.mul_le_mul hi hi
  have hj' := mul_le_mul_right j hj
  ipra_le sl hi' + sl hj' + 8*𝔞 H*𝔞 S^2 using
    simp only [vertexCode,normSq_code,vertexRadius,ZT.ofNat,ZT.toZ]
    ipra_simps
    ring

/-- The original product name's harmonic query at the supplied input precision. -/
def query (t z B N : PTm n) : PTm n := GaussianFastValueCut.exponent
  (multiplyModulus logF constantF N (qnegative (ofGaussian z B))) t

private theorem query_later (t z B N : PTm n) : Γ ⊢[PRAAx] le t (query t z B N) :=
  le_add_right _ _

private theorem exponent_at (t z B N : PTm n) : Γ ⊢[PRAAx]
    ap2 logExponentF t (logExponentData z B N) ≐
      GaussianRationalHorner.qmul (ap2 logF (query t z B N) N) (qnegative (ofGaussian z B)) :=
  (multiply_at logF constantF N (qnegative (ofGaussian z B)) t).eqTrans
    ((recode_congr (qmul_congr (.eqRefl _) (constant_at _ _))).eqTrans
      (GaussianExponentialReference.recode_fixed _ (GaussianRationalHorner.qmul_canonical _ _)))

private theorem log_bound (p N : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (ap2 logF p N) N one := by
  have gap := le_congr (Γ := Γ) (one_mul (monus N one)).eqSymm (Common.mul_one_right N).eqSymm
    (Common.monus_le_self N one)
  have raw := GaussianGaussMultiplicationLogarithm.integer_log_distance_at one N p N one
    (le_refl one) hn (le_refl one) gap
  exact (GaussianReconstructionRoots.distance_zero_iff _ _ _ (le_refl one)).iffMp
    (GaussianRationalDistanceOrder.distance_congr (.eqRefl _)
      (GaussianBetaUpperPowerCancellation.integer_log_at_one p) (.eqRefl _) (.eqRefl _) raw)

private theorem exponent_bound (t N S H i j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hS : Γ ⊢[PRAAx] le one S) (hi : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*H*S)) :
    Γ ⊢[PRAAx] bounded (ap2 logExponentF t (logExponentData (vertexCode S H i j) S N))
      (N*vertexRadius H) one := by
  let C := vertexCode S H i j
  have eq := (exponent_at (Γ := Γ) t C S N).eqTrans
    (qmul_congr (.eqRefl _) (negative_vertex_eq S H i j hS).eqSymm)
  exact bound_congr eq.eqSymm (.eqRefl _) (one_mul one)
    (bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one)
      (log_bound (query t C S N) N hN) (vertex_bound S H i j hS hi hj))

theorem report_exponent_input (N S H i j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hS : Γ ⊢[PRAAx] le one S) (hi : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*H*S)) :
    Γ ⊢[PRAAx] input logExponentF (N*vertexRadius H) (logExponentData (vertexCode S H i j) S N) := by
  refine .andI (log_exponent_regular _ _ _ hN) (.allI ?_)
  let sh (x : PTm n) := Syn.shift x
  have hsN : Γ.map Fm.shift ⊢[PRAAx] le one (sh N) := by simpa only [sh,Syn.shift,one,ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ] using Order.shift_le hN
  have hsS : Γ.map Fm.shift ⊢[PRAAx] le one (sh S) := by simpa only [sh,Syn.shift,one,ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ] using Order.shift_le hS
  have hsi : Γ.map Fm.shift ⊢[PRAAx] le (sh i) (num 4*sh S) := by
    simpa only [sh, Syn.shift, PTm.subst_mul, PTm.subst_num] using Order.shift_le hi
  have hsj : Γ.map Fm.shift ⊢[PRAAx] le (sh j) (two*sh H*sh S) := by
    simpa only [sh,Syn.shift,PTm.subst_mul,two,ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ] using Order.shift_le hj
  simpa only [boundedSamples,sh,Syn.shift,PTm.subst_mul,vertexRadius,PTm.subst_add,PTm.subst_num,subst_vertexCode,
    GaussianGammaFiniteApproximantName.logExponentData,GaussianNameArithmetic.subst_multiplyData,
    GaussianRationalMetric.subst_qnegative,GaussianRationalHorner.subst_ofGaussian] using
    exponent_bound (var 0) (sh N) (sh S) (sh H) (sh i) (sh j) hsN hsS hsi hsj

/-- A sufficient table precision for comparing one observation with the
named sample. A common table clock can dominate this bound at every slot. -/
def observationClock (p N S H i j : PTm n) : PTm n :=
  query (inputPrecision (N*vertexRadius H) p) (vertexCode S H i j) S N

/-- At any sufficiently large table clock, the original table exponential
has a one-unit dyadic approximation to the named harmonic exponential. -/
theorem exponential_against_named (p s N S H i j : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*H*S))
    (hClock : Γ ⊢[PRAAx] le (observationClock p N S H i j) s) :
    Γ ⊢[PRAAx] distanceBounded (exponential N s S H i j)
      (ap2 ComplexPhase.nameF p (data (N*vertexRadius H) (logExponentData (vertexCode S H i j) S N)))
      one (unit p) := by
  let R := N*vertexRadius H
  let z := vertexCode S H i j
  let x := logExponentData z S N
  let q := inputPrecision R p
  let ℓ := logPrecision s H
  let d := monus ℓ (query q z S N)
  let t := q+d
  let cut := lastIndex R s
  have ht : Γ ⊢[PRAAx] le q t := le_add_right q d
  have hLog : Γ ⊢[PRAAx] le (query q z S N) ℓ :=
    le_trans hClock (le_trans (le_add_right s (vertexRadius H)) (le_add_right _ two))
  have hMatch : Γ ⊢[PRAAx] query t z S N ≐ ℓ := by
    refine (show Γ ⊢[PRAAx] query t z S N ≐ query q z S N + d by
      dsimp only [t,query,GaussianFastValueCut.exponent]
      ipra_ring).eqTrans (eq_add_of_le hLog).eqSymm
  have hs : Γ ⊢[PRAAx] le (p+num 4) s :=
    le_trans (le_add_right _ _) (le_trans (query_later q z S N) hClock)
  have hCut : Γ ⊢[PRAAx] le (index R p) cut := by
    let r := monus s (p+num 4)
    have e := natEq (eq_add_of_le hs)
    have h : Γ ⊢[PRAAx] succ cut ≐ succ (index R p+r) := by
      refine (GaussianRationalExponentialTail.last_successor R s).eqTrans ?_
      refine (show Γ ⊢[PRAAx] GaussianRationalExponentialTail.cutoff R s ≐
        GaussianRationalExponentialTail.cutoff R (p+num 4)+r by
          unfold GaussianRationalExponentialTail.cutoff ExponentialTail.Nt
          apply deriveNat
          ipra_simps
          rw [e]
          ring).eqTrans ?_
      exact (congrAdd (GaussianRationalExponentialTail.last_successor R (p+num 4)).eqSymm
        (.eqRefl _)).eqTrans (succ_add _ _)
    exact le_congr (.eqRefl _) (succ_inj h).eqSymm (le_add_right _ _)
  have logAt : Γ ⊢[PRAAx] ap2 logF (query t z S N) N ≐
      ComplexPhase.logSample (query t z S N) N := log_sample_at _ _
  have logEq := logAt.eqTrans
    (by
      ipra_congr (ComplexPhase.logSample (var 0) (var 1) : PTm 2)
        with [hMatch,.eqRefl _])
  have ex := (exponent_at t z S N).eqTrans ((qmul_congr logEq (negative_vertex_eq S H i j hS).eqSymm).eqTrans
    (GaussianRationalPowerAlgebra.qmul_commutative _ _))
  have eq : Γ ⊢[PRAAx] GaussianRationalPolynomialExponential.scalarSum (ap2 logExponentF t x) cut ≐
      exponential N s S H i j := by
    change Γ ⊢[PRAAx] GaussianRationalPolynomialExponential.scalarSum (ap2 logExponentF t x) cut ≐
      GaussianRationalPolynomialExponential.scalarSum
        (GaussianRationalHorner.qmul (negativeVertex S H i j) (ComplexPhase.logSample ℓ N)) cut
    ipra_congr (GaussianRationalPolynomialExponential.scalarSum (var 0) (var 1) : PTm 2)
      with [ex,.eqRefl _]
  exact GaussianRationalDistanceOrder.distance_congr eq (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (GaussianExponentialReference.finite_reference logExponentF R x p t cut
      (report_exponent_input N S H i j hN hS hi hj) ht hCut)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LocalEulerExponentialRetiming
