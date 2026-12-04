import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentTaylorTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightGridFormula

/-!
# Exact right-box tests for arbitrary nonprincipal characters

The same bounded rational mesh tests the actual exponent-based table
for any positive modulus. The derivative and disk bounds transfer the
vertex margins to the actual analytic function.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentRightBox

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open DirichletCharacter Polynomial StandardArithmetic
open StandardGaussian (readInteger_nat)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardGaussianCoefficientError (read_rationalLE_iff)
open RationalIntegerNormalization (normalize)
open RationalArgmin (rationalLE)
open QuadraticRightBoxGrid (centeredVertex normSquare read_normalize read_normSquare read_centeredVertex
  re_box_lower norm_box_change mesh_payment)
open PrincipalRightBoxGrid (denominator meshBase first vertex exists_near_vertex)
open PrincipalRightRationalGrid (samplingPrecision sampling_payment)
open PrincipalRightGridFormula (denominatorT samplingPrecisionT read_denominatorT read_samplingPrecisionT)
open PrincipalApproximantBounds (derivativeCap)
open ComplexQuarticBoxCover (InBox left)
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentTaylorTable (scheduledTable computedApproximant read_scheduled computedApproximant_error)
open QuarticTaylorApproximation (anchor innerRadius mem_inner_disk_of_rectangle)
open scoped Fm

variable {n : ℕ}

/-- A rational squared-norm test on one actual scheduled Horner value. -/
def vertexGuard (C q h J k D S H i j : PTm n) : Fm PTm n :=
  rationalLE (normalize (ZT.ofNat one) (D*D))
    (normSquare (GaussianRationalHorner.evaluate (scheduledTable C q h J k) (centeredVertex J S H i j)))

/-- All active finite rational tests for the given exponent table. -/
def GridCertified (C q h J L H D : PTm n) (e : Fin n → ℕ) : Prop :=
  let S := denominator (termValue q e) (termValue L e) (termValue H e) (termValue D e)
  ∀ i : Fin (4*S+1), ∀ j : Fin (2*termValue H e*S+1),
    first (termValue q e) (termValue L e) (termValue H e) (termValue D e) ≤ i.val →
      naturalTerms.Holds (vertexGuard C q h J (samplingPrecisionT D) D
        (denominatorT q L H D) H (num i.val) (num j.val)) e

theorem vertexGuard_iff (C q h J k D S H i j : PTm n) (e : Fin n → ℕ)
    (hD : 0 < termValue D e) (hS : 0 < termValue S e) :
    naturalTerms.Holds (vertexGuard C q h J k D S H i j) e ↔
      1/(termValue D e : ℝ) ≤ ‖(computedApproximant C q h J k e).eval
        (vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e))‖ := by
  have hd : 0 < termValue (D*D) e := by rw [eval_mul]; exact Nat.mul_pos hD hD
  have hOne : termValue (one : PTm n) e = 1 := rfl
  rw [vertexGuard,read_rationalLE_iff,read_normalize _ _ _ hd,readInteger_nat,read_normSquare,
    read_scheduled,read_centeredVertex _ _ _ _ _ _ hS,sub_add_cancel,hOne,eval_mul,Nat.cast_one,Nat.cast_mul]
  have hsq : (1/(termValue D e : ℝ))^2 = 1/((termValue D e : ℝ)*termValue D e) := by
    rw [div_pow,one_pow,pow_two]
  rw [← hsq]
  exact ⟨fun h => le_of_sq_le_sq h (by positivity),fun h => pow_le_pow_left₀ (by positivity) h _⟩

/-- The actual rational mesh tests give the report margin on the whole box. -/
theorem LFunction_box_margin (C q h J L H D : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    (hc : GridCertified C q h J L H D e) {z : ℂ} (hz : InBox (termValue L e) (termValue H e) z) :
    1/(2*(termValue D e : ℝ)) ≤ ‖χ.LFunction z‖ := by
  let Q := termValue q e
  let L' := termValue L e
  let H' := termValue H e
  let D' := termValue D e
  let J' := termValue J e
  let S := denominator Q L' H' D'
  let k := samplingPrecisionT D
  let P := computedApproximant C q h J k e
  let F := χ.LFunction
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hS : 0 < S := by unfold S denominator meshBase derivativeCap; positivity
  obtain ⟨i,j,hi,hw,hdist⟩ := exists_near_vertex Q L' H' D' hL hD hz
  let w := vertex S H' i.val j.val
  have hS' : 0 < termValue (denominatorT q L H D) e := by rw [read_denominatorT]; exact hS
  have hcert : 1/(D' : ℝ) ≤ ‖P.eval w‖ := by
    have hv := (vertexGuard_iff C q h J k D (denominatorT q L H D) H (num i.val) (num j.val)
      e hD hS').1 (hc i j hi)
    simpa only [P,w,S,Q,L',H',D',eval_numeral,read_denominatorT] using hv
  have hheight : |w.im| ≤ (J' : ℝ)+8 := hw.2.2.trans (by exact_mod_cast hHJ)
  have he : ‖P.eval w-F w‖ ≤ 1/(4*(D' : ℝ)) := by
    refine (computedApproximant_error C q h J k e χ hχ hh hrows
      (mem_inner_disk_of_rectangle J' (re_box_lower hw) hw.2.1 hheight)).trans ?_
    rw [show termValue k e = samplingPrecision D' from read_samplingPrecisionT D e]
    exact sampling_payment D' hD
  have hd := norm_box_change χ hχ L' H' hz hw
  have ht := hd.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans (mesh_payment Q L' H' D' hQ hL hD))
  have hp := norm_sub_norm_le (P.eval w) (F w)
  have hf := norm_sub_norm_le (F w) (F z)
  rw [norm_sub_rev] at hf
  have hadd : (1 : ℝ)/D' = 1/(4*(D' : ℝ))+1/(4*(D' : ℝ))+1/(2*(D' : ℝ)) := by ring
  rw [hadd] at hcert
  change 1/(2*(D' : ℝ)) ≤ ‖F z‖
  linarith only [hcert,he,hp,hf,ht]

/-- Literal rational certification gives the comparison for any common
split approximation to the same analytic character. -/
theorem log_derivative_error_of_certified_box (C q h J L H D : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    (hc : GridCertified C q h J L H D e)
    (P : Polynomial ℂ) {ε : ℝ} (hε : ε ≤ 1/(4*(termValue D e : ℝ)))
    (happrox : ∀ z, ‖z-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e) →
      ‖P.eval z-χ.LFunction z‖ ≤ ε) {z : ℂ} (hz : InBox (termValue L e) (termValue H e) z) :
    1/(4*(termValue D e : ℝ)) ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv χ.LFunction z/χ.LFunction z‖ ≤
        (1024*(termValue D e : ℝ)+8*(termValue D e : ℝ)^2*
          (QuarticSplitLogDerivative.derivativeCap (termValue q e) (termValue J e) : ℝ))*ε := by
  let μ : ℝ := 1/(2*(termValue D e : ℝ))
  have hD' : (0 : ℝ) < termValue D e := Nat.cast_pos.2 hD
  have hμ : 0 < μ := by unfold μ; positivity
  have hhalf : μ/2 = 1/(4*(termValue D e : ℝ)) := by unfold μ; ring
  have hheight : |z.im| ≤ (termValue J e : ℝ)+8 := hz.2.2.trans (by exact_mod_cast hHJ)
  obtain ⟨hP,hcomp⟩ := QuarticSplitLogDerivative.log_derivative_error_of_nonprincipal_disk_approximation
    χ hχ (termValue J e) P hμ (by rwa [hhalf]) happrox (re_box_lower hz) hz.2.1 hheight
    (LFunction_box_margin C q h J L H D e χ hχ hh hrows hL hD hHJ hc hz)
  rw [hhalf] at hP
  refine ⟨hP,hcomp.trans_eq ?_⟩
  unfold μ
  field_simp [hD'.ne']
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentRightBox
