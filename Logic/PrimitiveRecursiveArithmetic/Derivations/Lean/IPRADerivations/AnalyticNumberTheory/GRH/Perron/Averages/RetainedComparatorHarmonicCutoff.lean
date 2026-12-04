import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedComparatorHarmonicRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedPerronPrimeCutoff

/-! Retiming the literal prime-power cutoff to shared comparator harmonic weights. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedComparatorHarmonicCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelCharacterSamples (sample subst_sample)
open GammaEulerConstantName (mesh mesh_positive subst_mesh)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalHorner (qmul qzero positive_product)
open GaussianRationalMetric (distanceBounded)
open StandardGaussianFiniteFolds (naturalPoint)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count subst_count)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open RetainedComparatorHarmonicRetiming (sharedHarmonicPoint subst_sharedHarmonicPoint
  comparator_harmonic_geometry log_sample_against_comparator_weight)
open RetainedPrimeAverageUnsmoothing (cutoff)
open RetainedPrimePowerCoefficients (base subst_base base_divides indicator subst_indicator indicator_support
  coefficient coefficient_inactive coefficientBody coefficientData coefficient_body_at subst_coefficientData)
open RetainedPrimePowerEulerName (charClock clock subst_charClock subst_clock)
open RetainedRightPerronSmoothedAverage (sampledAverage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Replace only the logarithm sample, retaining the actual unit and
prime-power masks and the original character sample. -/
def harmonicCoefficient (q o c X D j : PTm n) : PTm n :=
  qmul (naturalPoint (indicator j)) (qmul (sample q o c j)
    (sharedHarmonicPoint (base j) (harmonicDyadicMesh X D) (harmonicDyadicHorizon X D)))

ipra_subst harmonicCoefficient [subst_naturalPoint,subst_indicator,subst_sample,subst_base,
  subst_sharedHarmonicPoint,pw,blog]

def harmonicData (q o c X D : PTm n) : PTm n := pairT (coefficientData q o c X) D

ipra_subst harmonicData [subst_coefficientData]

def harmonicBody : PTm 2 :=
  let a := fstT (var 1)
  let r := sndT a
  let b := sndT r
  harmonicCoefficient (fstT a) (fstT r) (fstT b) (sndT b) (sndT (var 1)) (var 0)

theorem harmonic_body_at (q o c X D j : PTm n) :
    Γ ⊢[PRAAx] inst2 harmonicBody j (harmonicData q o c X D) ≐
      harmonicCoefficient q o c X D j := by
  let a := fstT (harmonicData q o c X D)
  have aRead : Γ ⊢[PRAAx] a ≐ coefficientData q o c X := fst_pair _ _
  have r : Γ ⊢[PRAAx] sndT a ≐ pairT o (pairT c X) :=
    (congrSnd aRead).eqTrans (snd_pair _ _)
  have b : Γ ⊢[PRAAx] sndT (sndT a) ≐ pairT c X :=
    (congrSnd r).eqTrans (snd_pair _ _)
  simp only [inst2,harmonicBody,subst_harmonicCoefficient,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  change Γ ⊢[PRAAx] harmonicCoefficient (fstT a) (fstT (sndT a)) (fstT (sndT (sndT a)))
    (sndT (sndT (sndT a))) (sndT (pairT (coefficientData q o c X) D)) j ≐ harmonicCoefficient q o c X D j
  ipra_congr (harmonicCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [(congrFst aRead).eqTrans (fst_pair _ _),(congrFst r).eqTrans (fst_pair _ _),
      (congrFst b).eqTrans (fst_pair _ _),(congrSnd b).eqTrans (snd_pair _ _),snd_pair _ _,.eqRefl _]

def rowErrorNumerator (p X D : PTm n) : PTm n := num 65*(mesh p+harmonicDyadicMesh X D)
def rowErrorDenominator (p X D : PTm n) : PTm n := num 64*(mesh p*harmonicDyadicMesh X D)

ipra_subst rowErrorNumerator [subst_mesh,pw,blog]
ipra_subst rowErrorDenominator [subst_mesh,pw,blog]

private theorem mesh_denominator_positive (p X D : PTm n)
    (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (mesh p*harmonicDyadicMesh X D) :=
  positive_product _ _ (mesh_positive p)
    (comparator_harmonic_geometry one X D (le_refl one) hX hD).andE₁

theorem row_error_denominator_positive (p X D : PTm n)
    (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (rowErrorDenominator p X D) :=
  positive_product _ _ (Common.one_le_succ (num 63)) (mesh_denominator_positive p X D hX hD)

/-- Every active prime-power row uses its actual prime base on the
common factorial scale. The zero rows are unchanged. -/
theorem coefficient_against_harmonic (q o c p X D j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hX : Γ ⊢[PRAAx] le one X)
    (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] le j X) :
    Γ ⊢[PRAAx] distanceBounded (coefficient q o c p j) (harmonicCoefficient q o c X D j)
      (rowErrorNumerator p X D) (rowErrorDenominator p X D) := by
  let E := rowErrorDenominator p X D
  let A := rowErrorNumerator p X D
  have pos := row_error_denominator_positive p X D hX hD
  have cases : Γ ⊢[PRAAx] (indicator j ≐ zero) ⋎ (indicator j ≐ one) := by
    unfold indicator
    exact LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases _ _
  refine .orE cases ?_ ?_
  · let Δ := (indicator j ≐ zero) :: Γ
    have off : Δ ⊢[PRAAx] indicator j ≐ zero := Prf.hyp0
    have mask : Δ ⊢[PRAAx] naturalPoint (indicator j) ≐ qzero := by
      change Δ ⊢[PRAAx] naturalPoint (indicator j) ≐ naturalPoint zero
      ipra_congr (naturalPoint (var 0) : PTm 1) with [off] using [subst_naturalPoint]
    have harmonicZero : Δ ⊢[PRAAx] harmonicCoefficient q o c X D j ≐ qzero :=
      (qmul_congr mask (.eqRefl _)).eqTrans (qmul_zero_left _)
    exact distance_congr (coefficient_inactive q o c p j off).eqSymm harmonicZero.eqSymm
      (.eqRefl A) (.eqRefl E)
      (distance_radius_mono_same pos.wk (zero_le A)
        (GaussianRationalPowerDifference.distance_refl_zero qzero E pos.wk))
  · let Δ := (indicator j ≐ one) :: Γ
    have on : Δ ⊢[PRAAx] indicator j ≐ one := Prf.hyp0
    have active := indicator_support j on
    have hj₂ : Δ ⊢[PRAAx] le two j :=
      le_trans active.andE₁.andE₁ (le_congr (pw_one _) active.andE₂.andE₂
        (PowerCleared.pw_le_exp (Common.pos_of_one_le (le_trans Common.one_le_two active.andE₁.andE₁))
          active.andE₂.andE₁))
    have hb := le_trans Common.one_le_two active.andE₁.andE₁
    have hbx := le_trans (base_divides j hj₂).andE₂ hj.wk
    have log := log_sample_against_comparator_weight p (base j) X D hb hbx hD.wk
    have char := LocalEulerScheduledUnit.sample_unit_reserve (Γ := Δ) q o c j
      (Common.pos_of_one_le hq.wk) ho.wk hc.wk
    have hm : Δ ⊢[PRAAx] naturalPoint (indicator j) ≐ naturalPoint one := by
      ipra_congr (naturalPoint (var 0) : PTm 1) with [on] using [subst_naturalPoint]
    have mask : Δ ⊢[PRAAx] GaussianRationalMetric.bounded (naturalPoint (indicator j)) one one :=
      GaussianRationalReciprocal.bound_congr hm.eqSymm (.eqRefl one) (.eqRefl one)
        (CharacterPiRadius.natural_point_bounded one)
    let v := qmul (sample q o c j) (ComplexPhase.logSample p (base j))
    let w := qmul (sample q o c j)
      (sharedHarmonicPoint (base j) (harmonicDyadicMesh X D) (harmonicDyadicHorizon X D))
    have inner : Δ ⊢[PRAAx] distanceBounded v w A E :=
      GaussianRationalRoundedPower.distance_mul_left (Common.one_le_succ (num 63))
        (mesh_denominator_positive p X D hX.wk hD.wk) char log
    exact GaussianRationalRoundedPower.multiply_distance_bound (naturalPoint (indicator j)) v w A E
      pos.wk mask inner

def harmonicCutoff (s y q o X D : PTm n) : PTm n :=
  cutoff harmonicBody y (harmonicData q o (charClock s) X D)

/-- The common comparator factorial retimes the entire original cutoff
without changing the character clock or dropping the proper powers. -/
theorem cutoff_against_harmonic (s y q o X D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D)
    (hy : Γ ⊢[PRAAx] le y X) :
    Γ ⊢[PRAAx] distanceBounded (cutoff coefficientBody y (coefficientData q o (charClock s) (clock s)))
      (harmonicCutoff s y q o X D) (succ y*rowErrorNumerator (clock s) X D)
      (rowErrorDenominator (clock s) X D) := by
  let A := rowErrorNumerator (clock s) X D
  let E := rowErrorDenominator (clock s) X D
  let x := coefficientData q o (charClock s) (clock s)
  let z := harmonicData q o (charClock s) X D
  refine sum_distance coefficientBody harmonicBody (succ y) x z A E
    (row_error_denominator_positive (clock s) X D hX hD) (.allI (.impI ?_))
  let sh := fun t : PTm n => Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (succ (sh y)) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] le i (sh X) :=
    le_trans (Order.le_of_lt_succ Prf.hyp0) (Order.shift_le hy).wk
  have hqs : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
  have shiftedOrdinal : Γ.map Fm.shift ⊢[PRAAx] lt (sh o) (count (sh q)) := by
    simpa only [Syn.shift,sh,subst_count] using Order.shift_lt ho
  have hos : Δ ⊢[PRAAx] lt (sh o) (count (sh q)) := shiftedOrdinal.wk
  have hXs : Δ ⊢[PRAAx] le one (sh X) := (Order.shift_one_le hX).wk
  have hDs : Δ ⊢[PRAAx] le one (sh D) := (Order.shift_one_le hD).wk
  have hc : Δ ⊢[PRAAx] le (num 552) (charClock (sh s)) := le_add_left _ _
  have e := distance_congr (coefficient_body_at (sh q) (sh o) (charClock (sh s)) (clock (sh s)) i).eqSymm
    (harmonic_body_at (sh q) (sh o) (charClock (sh s)) (sh X) (sh D) i).eqSymm (.eqRefl _) (.eqRefl _)
    (coefficient_against_harmonic (sh q) (sh o) (charClock (sh s)) (clock (sh s)) (sh X) (sh D) i hqs hos hc hXs hDs hi)
  simpa only [A,E,x,z,sh,Δ,i,Syn.shift,subst_coefficientData,subst_harmonicData,subst_charClock,subst_clock,
    subst_rowErrorNumerator,subst_rowErrorDenominator,ConciseIPRA.PTm.subst_succ] using e

/-- The original sampled Perron average reaches the all-prime-power
comparator weights with its original short-interval error and mesh error. -/
theorem sampled_average_against_harmonic (s y h q o X D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hh : Γ ⊢[PRAAx] le one h) (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D)
    (hy : Γ ⊢[PRAAx] le y X) :
    let E := rowErrorDenominator (clock s) X D
    Γ ⊢[PRAAx] distanceBounded (sampledAverage s y h q o) (harmonicCutoff s y q o X D)
      ((h*(num 65*binaryLength (y+h)))*E + (succ y*rowErrorNumerator (clock s) X D)*num 64)
      (num 64*E) :=
  distance_triangle _ _ _ _ _ _ _ (Common.one_le_succ (num 63))
    (row_error_denominator_positive (clock s) X D hX hD)
    (RetainedPerronPrimeCutoff.sampled_average_unsmoothing s y h q o hq ho hh)
    (cutoff_against_harmonic s y q o X D hq ho hX hD hy)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedComparatorHarmonicCutoff
