import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CharacterMeanZeroTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorWeightBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterDyadicCycle

/-!
# Stability of the literal Taylor fold under exact mean correction

Only the periodic numerator table changes. Each fold uses the same
harmonic-log observation, denominator and coefficient degree.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorMeanCorrection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open GeneratedExponentTables (block count)
open RetainedCharacterCycle (cycleSum)
open RetainedCharacterDyadicCycle (cyclePrecision scheduled_cycle_dyadic)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterMeanZeroTable (correctedTable rowBody row_body_at corrected_table_terms_distance)
open NonprincipalExponentCoefficient (valueTable scheduledExponentCoefficient)
open NonprincipalTaylorCoefficientProgram
  (body body_at coefficient data cutoff valuePrecision)
open NonprincipalTaylorWeightBounds (weight summand_factor weight_bounded_of_le)
open QuarticTaylorCoefficientProgram (anchor logStage)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalRiemannRefinement (termsDistance subst_termsDistance term_distance_at sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianCoefficientNameBounds (bounded_radius_mono_same unit_positive)

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem weighted_rows_distance (U V N p q a j A D : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hD : Γ ⊢[PRAAx] le one D)
    (hrows : Γ ⊢[PRAAx] termsDistance rowBody rowBody q U V A D) :
    Γ ⊢[PRAAx] termsDistance body body N (data U p q a j) (data V p q a j) (pw N j*A) D := by
  refine .allI (.impI ?_)
  let Δ := Γ.map Fm.shift
  let sh (t : PTm k) := Syn.shift t
  let i : PTm (k+1) := var 0
  let Δi := lt i (sh N) :: Δ
  have hi : Δi ⊢[PRAAx] lt i (sh N) := Prf.hyp0
  have hqu : Δi ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
    simpa only [sh,Δi,Δ,Fm.shift,Fm.subst_eq,ConciseIPRA.PTm.subst_succ,PTm.subst_pred,Syn.shift]
      using (hq.shift : Δ ⊢[PRAAx] Fm.shift (q ≐ succ (pred q))).wk
  have hDu : Δi ⊢[PRAAx] le one (sh D) := (Order.shift_one_le hD).wk
  have hu : Δ ⊢[PRAAx] termsDistance rowBody rowBody (sh q) (sh U) (sh V) (sh A) (sh D) := by
    simpa only [sh,Δ,Fm.shift,Syn.shift,subst_termsDistance] using hrows.shift
  let r := rem (succ i) (sh q)
  have hdist : Δi ⊢[PRAAx] distanceBounded (entry (sh U) r) (entry (sh V) r) (sh A) (sh D) := by
    simpa only [row_body_at] using
      term_distance_at rowBody rowBody (sh q) (sh U) (sh V) (sh A) (sh D) r hu.wk
        (rem_lt' hqu (succ i))
  have hw := weight_bounded_of_le (sh p) (sh a) (sh j) (succ i) (sh N)
    (Common.one_le_succ i : Δi ⊢[PRAAx] le one (succ i)) hi
  let w := weight (sh p) (sh a) (sh j) (succ i)
  have left (C : PTm k) : Δi ⊢[PRAAx]
      inst2 body i (data (sh C) (sh p) (sh q) (sh a) (sh j)) ≐ qmul w (entry (sh C) r) :=
    (body_at i (sh C) (sh p) (sh q) (sh a) (sh j)).eqTrans
      ((summand_factor (sh C) (sh p) (sh q) (sh a) (sh j) (succ i)).eqTrans
        (qmul_commutative (entry (sh C) r) w))
  simpa only [sh,Δi,Δ,Syn.shift,i,NonprincipalTaylorCoefficientProgram.subst_data,
    PTm.subst_mul,pw,subst_ap2] using
    distance_congr (left U).eqSymm (left V).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one hDu hw hdist)

/-- A single uniform table error is amplified by at most the fold length times
the maximum Taylor weight. This uses the original code at every residue. -/
theorem coefficient_distance (U V N p q a j A D : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hD : Γ ⊢[PRAAx] le one D)
    (hrows : Γ ⊢[PRAAx] termsDistance rowBody rowBody q U V A D) :
    Γ ⊢[PRAAx] distanceBounded (coefficient U N p q a j) (coefficient V N p q a j)
      (N*(pw N j*A)) D :=
  sum_distance body body N (data U p q a j) (data V p q a j) (pw N j*A) D hD
    (weighted_rows_distance U V N p q a j A D hq hD hrows)

/-- Effect of the exact mean correction at a fixed cutoff, root precision and
logarithm sampling stage. The modulus divides the period error before summing. -/
theorem corrected_coefficient_distance (C q h t N p a j A D : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hD : Γ ⊢[PRAAx] le one D)
    (hcycle : Γ ⊢[PRAAx] bounded (cycleSum C q h t) (q*A) D) :
    Γ ⊢[PRAAx] distanceBounded
      (coefficient (correctedTable C q h t) N p q a j)
      (coefficient (valueTable C q h t) N p q a j)
      (N*(pw N j*A)) D :=
  coefficient_distance _ _ N p q a j A D hq hD
    (corrected_table_terms_distance C q h t A D (Common.one_le_of_pos hq) hD hcycle)

/-- Effect of centering the actual retained Taylor coefficient at its original
sampling stage. The precision inequality specifies the available dyadic budget. -/
theorem scheduled_retained_coefficient_distance (q b J s j u : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hprec : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q u)) (valuePrecision q J s j)) :
    let T := entry (block q) b
    let t := valuePrecision q J s j
    let N := cutoff q J s
    Γ ⊢[PRAAx] distanceBounded
      (coefficient (correctedTable (sndT T) q (fstT T) t) N (logStage N j s) q (anchor J) j)
      (scheduledExponentCoefficient (sndT T) q (fstT T) J s j)
      (N*pw N j) (pw two u) := by
  let T := entry (block q) b
  let t := valuePrecision q J s j
  let N := cutoff q J s
  let D := pw two u
  have hD : Γ ⊢[PRAAx] le one D := unit_positive u
  have hcycle := scheduled_cycle_dyadic q b J s j u hq hb hprec
  have hwide : Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) t) (q*one) D :=
    bounded_radius_mono_same hD (le_congr (.eqRefl _) (Common.mul_one_right q).eqSymm (Common.one_le_of_pos hq)) hcycle
  exact distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [N]; ipra_ring) (.eqRefl _)
    (corrected_coefficient_distance (sndT T) q (fstT T) t N (logStage N j s) (anchor J) j one D hq hD hwide)

/-- An input precision floor independent of the coefficient degree pays the
entire correction error for the original cutoff and sampling program. -/
theorem scheduled_retained_coefficient_dyadic (q b J s j v : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q v)) s) :
    let T := entry (block q) b
    let t := valuePrecision q J s j
    let N := cutoff q J s
    Γ ⊢[PRAAx] distanceBounded
      (coefficient (correctedTable (sndT T) q (fstT T) t) N (logStage N j s) q (anchor J) j)
      (scheduledExponentCoefficient (sndT T) q (fstT T) J s j)
      one (pw two v) := by
  let N := cutoff q J s
  let W := N*pw N j
  let l := GaussianRootSchedule.binaryLength W
  let u := l+v
  have hfloor : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q u)) (valuePrecision q J s j) := by
    have hsl := add_le_add_right l hs
    have h₀ : Γ ⊢[PRAAx] le (s+l) (s+two+l) :=
      add_le_add_right l (le_add_right s two)
    have he : Γ ⊢[PRAAx] phasePrecisionFloor (cyclePrecision q v)+l ≐
        phasePrecisionFloor (cyclePrecision q u) := by
      dsimp only [phasePrecisionFloor, cyclePrecision, u]
      ipra_ring
    exact le_congr he (.eqRefl _) (le_trans hsl h₀)
  have hweight := (GaussianRootSchedule.binary_length_correct (Γ := Γ) W).andE₁
  have hbudget : Γ ⊢[PRAAx] le (W*pw two v) (one*pw two u) :=
    le_congr (.eqRefl _) ((pw_add two l v).eqSymm.eqTrans (one_mul _).eqSymm)
      (mul_le_mul_right (pw two v) hweight)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive u) (unit_positive v) hbudget
    (scheduled_retained_coefficient_distance q b J s j u hq hb hfloor)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorMeanCorrection
