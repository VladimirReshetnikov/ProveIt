import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterGainDrop
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterTaylorWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorMeanCorrection

/-! # Exact mean correction at the outer Taylor radius -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterMeanCorrection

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
open NonprincipalTaylorWeightBounds (weight summand_factor)
open QuarticTaylorCoefficientProgram (anchor logStage)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalRiemannRefinement (termsDistance subst_termsDistance term_distance_at sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianCoefficientNameBounds (bounded_radius_mono_same unit_positive)

open NonprincipalOuterExponentialStep (outerScale)
open NonprincipalOuterGainDrop (numerator denominator denominator_positive numerator_le_denominator)
open NonprincipalOuterTaylorWeight (report_scaled_weight_bound)
open GaussianRationalReciprocal (power)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GammaEulerConstantName (mesh mesh_positive)

variable {k : ℕ} {Γ : List (Fm PTm k)}


def scale (J j : PTm k) : PTm k := power (outerScale (pred (anchor J))) j

ipra_subst scale [outerScale,GaussianRationalReciprocal.subst_power,
  RationalGaussianEmbedding.subst_embed,RationalCubeMidpoint.subst_fraction,
  QuarticTaylorCoefficientProgram.subst_anchor,PTm.subst_pred]

def scaledData (C p q J j : PTm k) : PTm k :=
  pairT (scale J j) (data C p q (anchor J) j)

ipra_subst scaledData

theorem scaled_row_at (C p q J j i : PTm k) : Γ ⊢[PRAAx]
    inst2 (multiplyBody body) i (scaledData C p q J j) ≐
      qmul (qmul (scale J j) (weight p (anchor J) j (succ i))) (entry C (rem (succ i) q)) := by
  let P := scale J j
  let r := entry C (rem (succ i) q)
  let w := weight p (anchor J) j (succ i)
  have e := (body_at (Γ := Γ) i C p q (anchor J) j).eqTrans
    ((summand_factor C p q (anchor J) j (succ i)).eqTrans (qmul_commutative r w))
  exact (multiply_body_at body P i (data C p q (anchor J) j)).eqTrans
    ((qmul_congr (.eqRefl P) e).eqTrans (qmul_associative P w r).eqSymm)

/-- At the original outer radius each individual scaled weight has norm at most one. -/
theorem outer_weight_unit (p J j N : PTm k) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (qmul (scale J j) (weight p (anchor J) j N)) one one := by
  let Q := mesh p
  let b : Γ ⊢[PRAAx] bounded (qmul (scale J j) (weight p (anchor J) j N))
      (numerator Q N) (denominator Q N) := report_scaled_weight_bound p J j N hN
  have ord := numerator_le_denominator Q N (mesh_positive p) hN
  exact bounded_radius_mono _ _ _ _ _ (denominator_positive Q N) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm ord) b

private theorem weighted_rows_distance (U V N p q J j A D : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hD : Γ ⊢[PRAAx] le one D)
    (hrows : Γ ⊢[PRAAx] termsDistance rowBody rowBody q U V A D) :
    Γ ⊢[PRAAx] termsDistance (multiplyBody body) (multiplyBody body) N
      (scaledData U p q J j) (scaledData V p q J j) A D := by
  refine .allI (.impI ?_)
  let Δ := Γ.map Fm.shift
  let sh (t : PTm k) := Syn.shift t
  let i : PTm (k+1) := var 0
  let Δi := lt i (sh N) :: Δ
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
  have hw := outer_weight_unit (sh p) (sh J) (sh j) (succ i)
    (Common.one_le_succ i : Δi ⊢[PRAAx] le one (succ i))
  simpa only [sh,Δi,Δ,Syn.shift,i,subst_scaledData] using
    distance_congr (scaled_row_at (sh U) (sh p) (sh q) (sh J) (sh j) i).eqSymm
      (scaled_row_at (sh V) (sh p) (sh q) (sh J) (sh j) i).eqSymm (one_mul (sh A)) (.eqRefl _)
      (distance_mul_left_one hDu hw hdist)

theorem scaled_coefficient_distance (U V N p q J j A D : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hD : Γ ⊢[PRAAx] le one D)
    (hrows : Γ ⊢[PRAAx] termsDistance rowBody rowBody q U V A D) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (scale J j) (coefficient U N p q (anchor J) j))
      (qmul (scale J j) (coefficient V N p q (anchor J) j)) (N*A) D := by
  have h := sum_distance (multiplyBody body) (multiplyBody body) N (scaledData U p q J j)
    (scaledData V p q J j) A D hD (weighted_rows_distance U V N p q J j A D hq hD hrows)
  exact distance_congr (sum_multiply body (scale J j) N (data U p q (anchor J) j))
    (sum_multiply body (scale J j) N (data V p q (anchor J) j)) (.eqRefl _) (.eqRefl _) h

/-- The exact scheduled mean correction costs at most one at the
outer radius. The original root clock already pays the cutoff length. -/
theorem scheduled_scaled_correction (q b J s j : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q zero)) s) :
    let T := entry (block q) b
    let t := valuePrecision q J s j
    let N := cutoff q J s
    Γ ⊢[PRAAx] distanceBounded
      (qmul (scale J j) (coefficient (correctedTable (sndT T) q (fstT T) t)
        N (logStage N j s) q (anchor J) j))
      (qmul (scale J j) (scheduledExponentCoefficient (sndT T) q (fstT T) J s j)) one one := by
  let T := entry (block q) b
  let t := valuePrecision q J s j
  let N := cutoff q J s
  let W := N*pw N j
  let u := GaussianRootSchedule.binaryLength W
  let D := pw two u
  have hD : Γ ⊢[PRAAx] le one D := unit_positive u
  have he : Γ ⊢[PRAAx] phasePrecisionFloor (cyclePrecision q u) ≐
      phasePrecisionFloor (cyclePrecision q zero)+u := by
    unfold phasePrecisionFloor cyclePrecision
    ipra_ring
  have hprec : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q u)) t :=
    le_congr he.eqSymm (.eqRefl _) (add_le_add_right u (le_trans hs (le_add_right s two)))
  have cycle := scheduled_cycle_dyadic q b J s j u hq hb hprec
  have wide : Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) t) (q*one) D :=
    bounded_radius_mono_same hD
      (le_congr (.eqRefl _) (Common.mul_one_right q).eqSymm (Common.one_le_of_pos hq)) cycle
  have dist := scaled_coefficient_distance (correctedTable (sndT T) q (fstT T) t)
    (valueTable (sndT T) q (fstT T) t) N (logStage N j s) q J j one D hq hD
    (corrected_table_terms_distance _ _ _ _ _ _ (Common.one_le_of_pos hq) hD wide)
  have npos : Γ ⊢[PRAAx] le one N :=
    Common.one_le_mul _ _ (Common.one_le_of_pos hq)
      (Common.one_le_mul _ _ (le_add_left one _) (unit_positive (succ s)))
  have pp : Γ ⊢[PRAAx] le one (pw N j) :=
    le_congr (pw_zero N) (.eqRefl _) (pw_le_pw_exp npos (zero_le j))
  have hN : Γ ⊢[PRAAx] le N D := le_trans
    (le_congr (Common.mul_one_right N) (.eqRefl _) (mul_le_mul_left N pp))
    (GaussianRootSchedule.binary_length_correct (Γ := Γ) W).andE₁
  exact distance_radius_mono _ _ _ _ _ _ hD (le_refl one)
    (le_congr (by ipra_ring) (one_mul D).eqSymm hN) dist

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterMeanCorrection
