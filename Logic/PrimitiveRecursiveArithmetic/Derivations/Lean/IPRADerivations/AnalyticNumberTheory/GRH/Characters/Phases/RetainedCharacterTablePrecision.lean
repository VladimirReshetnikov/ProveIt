import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorMeanCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorLogStage
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.CorrectedCharacterAbel

/-!
# Precision changes for the original retained character table

Keep every exponent and residue index fixed while refining the literal
Machin-root sampler. The original coefficient's binary value clock pays
the total error of this change through the finite Taylor fold.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterTablePrecision

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CharacterMeanZeroTable (rowBody row_body_at)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget rootSample_precision_distance)
open GeneratedExponentTables (block count subst_block subst_count)
open NonprincipalExponentCoefficient (valueTable valueTable_entry subst_valueTable)
open NonprincipalTaylorCoefficientProgram (coefficient valuePrecision cutoff)
open NonprincipalTaylorMeanCorrection (coefficient_distance)
open RetainedCharacterCycle (packet_exponent_lt)
open CharacterPiRadius (natural_point_bounded)
open StandardGaussianFiniteFolds (naturalPoint)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_radius_mono_den distance_triangle_same)
open GaussianRationalRoundedPower (multiply_distance_bound)
open QuarticTaylorCoefficientProgram (anchor logStage)

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem original_entry_distance (C q h p t i u : PTm k)
    (hi : Γ ⊢[PRAAx] lt i q) (hh : Γ ⊢[PRAAx] le one h)
    (hdigit : Γ ⊢[PRAAx] le (monus (entry C i) one) h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor u) p) (hpt : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded
      (entry (valueTable C q h t) i) (entry (valueTable C q h p) i) productBudget (unit u) := by
  let m := monus one (eqb (entry C i) zero)
  have hm : Γ ⊢[PRAAx] bounded (naturalPoint m) one one :=
    bounded_radius_mono_one (Common.monus_le_self _ _) (natural_point_bounded m)
  exact distance_congr (valueTable_entry C q h t i hi).eqSymm (valueTable_entry C q h p i hi).eqSymm
    (.eqRefl _) (.eqRefl _)
    (multiply_distance_bound _ _ _ _ _ (unit_positive u) hm
      (rootSample_precision_distance p t h (monus (entry C i) one) u hh hdigit hp hpt))

/-- All live rows of the same retained packet have a uniform object distance
between two original samplings. The coefficient and residue are still open. -/
theorem retained_table_distance (q b p t u : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor u) p) (hpt : Γ ⊢[PRAAx] le p t) :
    let T := entry (block q) b
    Γ ⊢[PRAAx] termsDistance rowBody rowBody q
      (valueTable (sndT T) q (fstT T) t) (valueTable (sndT T) q (fstT T) p)
      productBudget (unit u) := by
  dsimp only
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift q) :: Γ.map Fm.shift
  let s (x : PTm k) := Syn.shift x
  let T := entry (block (s q)) (s b)
  have hqs : Δ ⊢[PRAAx] le one (s q) := (Order.shift_one_le (Common.one_le_of_pos hq)).wk
  have hbs : Δ ⊢[PRAAx] lt (s b) (count (s q)) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_lt,subst_count] using hb.shift.wk
  have hps : Δ ⊢[PRAAx] le (phasePrecisionFloor (s u)) (s p) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]
      using hp.shift.wk
  have ht := AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hqs)
  have e := (congrFst (GeneratedExponentTables.block_entry (s q) (s b) hbs)).eqTrans (fst_pair _ _)
  have hh : Δ ⊢[PRAAx] le one (fstT T) := le_congr (.eqRefl _) e.eqSymm (Common.one_le_of_pos ht)
  have hd := le_of_lt (packet_exponent_lt (s q) (s b) (var 0)
    (Common.pos_of_one_le hqs) hbs Prf.hyp0)
  simpa only [Δ,s,T,Syn.shift,subst_valueTable,subst_entry,subst_fstT,subst_sndT,subst_block,
    row_body_at,GaussianCoefficientNameBounds.subst_unit,productBudget,pw,subst_ap2,PTm.subst_add,
    PTm.subst_mul,PTm.subst_num,one,two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
    original_entry_distance (sndT T) (s q) (fstT T) (s p) (s t) (var 0) (s u)
      Prf.hyp0 hh hd hps (Order.shift_le hpt).wk

/-- Replacing the scheduled character precision by any later precision
changes the original finite coefficient by at most a fixed multiple of
one dyadic unit. The harmonic logarithm stage is identical. -/
theorem scheduled_value_refinement (q b J s j t v : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : Γ ⊢[PRAAx] le (phasePrecisionFloor v) s)
    (ht : Γ ⊢[PRAAx] le (valuePrecision q J s j) t) :
    let T := entry (block q) b
    let p := valuePrecision q J s j
    let N := cutoff q J s
    Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded
      (coefficient (valueTable (sndT T) q (fstT T) t) N (logStage N j s) q (anchor J) j)
      (coefficient (valueTable (sndT T) q (fstT T) p) N (logStage N j s) q (anchor J) j)
      productBudget (unit v) := by
  let T := entry (block q) b
  let p := valuePrecision q J s j
  let N := cutoff q J s
  let W := N*pw N j
  let l := GaussianRootSchedule.binaryLength W
  let u := l+v
  let C : PTm k := productBudget
  have hclock : Γ ⊢[PRAAx] le (phasePrecisionFloor u) p := by
    have he : Γ ⊢[PRAAx] phasePrecisionFloor v+l ≐ phasePrecisionFloor u := by
      dsimp only [phasePrecisionFloor,u]
      ipra_ring
    exact le_congr he (.eqRefl _)
      (le_trans (add_le_add_right l hs) (add_le_add_right l (le_add_right s two)))
  have rows := retained_table_distance q b p t u hq hb hclock ht
  have hd := coefficient_distance _ _ N (logStage N j s) q (anchor J) j C (unit u) hq
    (unit_positive u) rows
  have weight := (GaussianRootSchedule.binary_length_correct (Γ := Γ) W).andE₁
  have hbudget : Γ ⊢[PRAAx] le (N*(pw N j*C)*unit v) (C*unit u) :=
    le_congr (by dsimp only [W]; ipra_ring)
      (congrMul (.eqRefl C) (pw_add two l v).eqSymm)
      (mul_le_mul_left C (mul_le_mul_right (unit v) weight))
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive u) (unit_positive v) hbudget hd

/-- Refine both original samplers while holding the Taylor cutoff fixed. At
any coefficient degree the two changes have one explicit dyadic bound. -/
theorem scheduled_coefficient_refinement (q b J s j t z v : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : Γ ⊢[PRAAx] le (phasePrecisionFloor v) s)
    (ht : Γ ⊢[PRAAx] le (valuePrecision q J s j) t)
    (hz : Γ ⊢[PRAAx] le (logStage (cutoff q J s) j s) z) :
    let T := entry (block q) b
    let N := cutoff q J s
    Γ ⊢[PRAAx] distanceBounded
      (coefficient (valueTable (sndT T) q (fstT T) t) N z q (anchor J) j)
      (NonprincipalExponentCoefficient.scheduledExponentCoefficient (sndT T) q (fstT T) J s j)
      (two*pw (num 3) (num 8)+productBudget) (unit v) := by
  let T := entry (block q) b
  let N := cutoff q J s
  let C := valueTable (sndT T) q (fstT T) t
  let R : PTm k := pw (num 3) (num 8)
  have rows := CorrectedCharacterAbel.retained_original_radius q b t (Common.one_le_of_pos hq) hb
  have logChange := NonprincipalTaylorLogStage.coefficient_log_stage_distance C q N
    (anchor J) j s z R hq hz rows
  have hvs : Γ ⊢[PRAAx] le v s := le_trans (le_add_right v (num 526)) hs
  have hden : Γ ⊢[PRAAx] le (unit v) (unit s) := pw_le_pw_exp (le_succ_self one) hvs
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive v)
    (distance_radius_mono_den (unit_positive v) hden logChange)
    (scheduled_value_refinement q b J s j t v hq hb hs ht)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterTablePrecision
