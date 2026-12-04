import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorEvaluationName
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterLFunctionReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticRightBoxGrid

/-! # The standard value of the literal retained Taylor point name -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorEvaluationReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardArithmetic (eval_add eval_mul)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (eval_numeral)
open GeneratedExponentTables (block count)
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentTaylorTable (computedApproximant computedApproximant_error read_scheduled)
open QuarticTaylorApproximation (anchor innerRadius mem_inner_disk_of_rectangle)
open RetainedTaylorEvaluationName (nameF data sample clock sample_at scheduled_at)
open RawCharacterLFunctionReading (live_packet_matches)
open QuadraticRightBoxGrid (centeredVertex read_centeredVertex)
open ComplexQuarticTableReading (argument imaginaryArgument realArgument)
open Filter

variable {n : ℕ}

/-- The query supplied to the standard analytic function includes the
anchor that the original Horner evaluation subtracts from the coordinates. -/
noncomputable def query (J z : PTm n) (e : Fin n → ℕ) : ℂ :=
  readGaussian z e+(anchor (termValue J e) : ℂ)

/-- The exact compiled program uses the already checked original
scheduled coefficient table at the name's shifted degree stage. -/
theorem read_name_sample (s q ordinal J z : PTm n) (e : Fin n → ℕ) :
    let T := entry (block q) ordinal
    readGaussian (ap2 nameF s (data q ordinal J z)) e =
      (computedApproximant (sndT T) q (fstT T) J (clock s) e).eval (query J z e) := by
  dsimp only
  rw [readGaussian_congr e (sample_at s q ordinal J z), sample,
    readGaussian_congr e (scheduled_at q ordinal J (clock s) z), read_scheduled, query]

/-- The actual scheduled Taylor observation has the original analytic
error at every standard query in the report's inner disk. -/
theorem name_LFunction_error (s q ordinal J z : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (horder : 0 < termValue (fstT (entry (block q) ordinal)) e)
    (hMatch : TableMatches (sndT (entry (block q) ordinal)) q (fstT (entry (block q) ordinal)) e χ)
    (hDisk : ‖readGaussian z e‖ ≤ innerRadius (termValue J e)) :
    ‖readGaussian (ap2 nameF s (data q ordinal J z)) e-χ.LFunction (query J z e)‖ ≤
      (1/2 : ℝ)^(termValue s e+543) := by
  let T := entry (block q) ordinal
  have disk : ‖query J z e-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e) := by
    simpa only [query,add_sub_cancel_right] using hDisk
  rw [read_name_sample]
  have err := computedApproximant_error (sndT T) q (fstT T) J (clock s) e χ hχ horder hMatch disk
  simpa only [clock,eval_add,eval_numeral] using err

/-- In the standard model the genuine Taylor name converges to the same
continued L-function represented by the retained exponent table. -/
theorem name_tendsto_LFunction (q ordinal J z : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (horder : 0 < termValue (fstT (entry (block q) ordinal)) e)
    (hMatch : TableMatches (sndT (entry (block q) ordinal)) q (fstT (entry (block q) ordinal)) e χ)
    (hDisk : ‖readGaussian z e‖ ≤ innerRadius (termValue J e)) :
    Tendsto (fun s : ℕ => readGaussian (ap2 nameF (num s) (data q ordinal J z)) e)
      atTop (nhds (χ.LFunction (query J z e))) := by
  let L := χ.LFunction (query J z e)
  let f (s : ℕ) := readGaussian (ap2 nameF (num s) (data q ordinal J z)) e
  have hclock : Tendsto (fun s : ℕ => s+543) atTop atTop :=
    tendsto_atTop_mono (fun s => Nat.le_add_right s _) tendsto_id
  have decay : Tendsto (fun k : ℕ => (1/2 : ℝ)^k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have err : Tendsto (fun s => f s-L) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun s => by
      have h := name_LFunction_error (num s) q ordinal J z e χ hχ horder hMatch hDisk
      simpa only [L,f,eval_numeral,Function.comp_apply] using h) (decay.comp hclock))
  have hconst : Tendsto (fun _ : ℕ => L) atTop (nhds L) := tendsto_const_nhds
  simpa only [sub_add_cancel,_root_.zero_add] using err.add hconst

/-- The standard joint limit uses one matching retained packet and one
rational complex point for both original primitive-recursive names. -/
theorem joint_name_limits (q ordinal J z a b tpos tneg den R : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (hi : termValue ordinal e < termValue (count q) e)
    (hDisk : ‖readGaussian z e‖ ≤ innerRadius (termValue J e))
    (hb : 0 < termValue b e) (hd : 0 < termValue den e)
    (hσ : 1/2 ≤ realArgument (termValue a e) (termValue b e))
    (hEq : query J z e = argument (termValue a e) (termValue b e)
      (termValue tpos e) (termValue tneg e) (termValue den e)) :
    let T := entry (block q) ordinal
    ∃ χ : DirichletCharacter ℂ (termValue q e), χ ≠ 1 ∧ TableMatches (sndT T) q (fstT T) e χ ∧
      Tendsto (fun s : ℕ => readGaussian (ap2 nameF (num s) (data q ordinal J z)) e)
        atTop (nhds (χ.LFunction (query J z e))) ∧
      Tendsto (fun s : ℕ => readGaussian (ap2 RawCharacterGrowingWeightName.nameF (num s)
        (RawCharacterGrowingWeightName.data q ordinal a b tpos tneg den R)) e)
        atTop (nhds (χ.LFunction (query J z e))) := by
  obtain ⟨horder,χ,hχ,hMatch⟩ := live_packet_matches q ordinal e hi
  refine ⟨χ,hχ,hMatch,name_tendsto_LFunction q ordinal J z e χ hχ horder hMatch hDisk,?_⟩
  rw [hEq]
  exact RawCharacterLFunctionReading.name_tendsto_LFunction q ordinal a b tpos tneg den R
    e χ hχ horder hMatch hb hd hσ

/-- The same mesh vertex has the exact rational real part and signed
imaginary numerator used by the raw evaluator. -/
theorem read_vertex_query (J S H i j : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    query J (centeredVertex J S H i j) e =
      argument (termValue i e) (termValue S e) (termValue j e) (termValue (S*H) e) (termValue S e) := by
  rw [query, read_centeredVertex J S H i j e hS, sub_add_cancel, eval_mul]
  have hSn : (termValue S e : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  apply Complex.ext
  · simp [PrincipalRightBoxGrid.vertex,argument,realArgument,Complex.mul_re]
  · simp [PrincipalRightBoxGrid.vertex,argument,imaginaryArgument,Complex.mul_im,Nat.cast_mul,
      sub_div,mul_div_cancel_left₀ _ hSn]

/-- At the report mesh vertices in the covered half-plane, both actual
names converge to the same standard L-value. -/
theorem vertex_joint_limits (q ordinal J S H i j R : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (hi : termValue ordinal e < termValue (count q) e)
    (hS : 0 < termValue S e) (hl : termValue S e ≤ 2*termValue i e)
    (hr : termValue i e ≤ 4*termValue S e) (hj : termValue j e ≤ 2*termValue H e*termValue S e)
    (hH : termValue H e ≤ termValue J e+8) :
    let T := entry (block q) ordinal
    let z := centeredVertex J S H i j
    ∃ χ : DirichletCharacter ℂ (termValue q e), χ ≠ 1 ∧ TableMatches (sndT T) q (fstT T) e χ ∧
      Tendsto (fun s : ℕ => readGaussian (ap2 nameF (num s) (data q ordinal J z)) e)
        atTop (nhds (χ.LFunction (query J z e))) ∧
      Tendsto (fun s : ℕ => readGaussian (ap2 RawCharacterGrowingWeightName.nameF (num s)
        (RawCharacterGrowingWeightName.data q ordinal i S j (S*H) S R)) e)
        atTop (nhds (χ.LFunction (query J z e))) := by
  let z := PrincipalRightBoxGrid.vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)
  have hSpos : 0 < (termValue S e : ℝ) := by exact_mod_cast hS
  have hLeft : (1/2 : ℝ) ≤ (termValue i e : ℝ)/termValue S e := by
    apply (le_div_iff₀ hSpos).2
    have hl' : (termValue S e : ℝ) ≤ 2*termValue i e := by exact_mod_cast hl
    linarith
  have hRight : z.re ≤ 4 :=
    (div_le_iff₀ hSpos).2 (by exact_mod_cast hr)
  have hHeight : |z.im| ≤ (termValue J e : ℝ)+8 := by
    have hj' : (termValue j e : ℝ)/termValue S e ≤ 2*(termValue H e : ℝ) :=
      (div_le_iff₀ hSpos).2 (by exact_mod_cast hj)
    have hn : 0 ≤ (termValue j e : ℝ)/termValue S e := by positivity
    have hH' : (termValue H e : ℝ) ≤ termValue J e+8 := by exact_mod_cast hH
    change |(termValue j e : ℝ)/termValue S e-termValue H e| ≤ _
    exact abs_le.2 ⟨by linarith [hn,hH'],by linarith [hj',hH']⟩
  have hDisk : ‖readGaussian (centeredVertex J S H i j) e‖ ≤ innerRadius (termValue J e) := by
    rw [read_centeredVertex J S H i j e hS]
    exact mem_inner_disk_of_rectangle (termValue J e) ((by norm_num : (1/32 : ℝ) ≤ 1/2).trans hLeft)
      hRight hHeight
  exact joint_name_limits q ordinal J (centeredVertex J S H i j) i S j (S*H) S R e hi hDisk hS hS
    hLeft (read_vertex_query J S H i j e hS)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorEvaluationReading
