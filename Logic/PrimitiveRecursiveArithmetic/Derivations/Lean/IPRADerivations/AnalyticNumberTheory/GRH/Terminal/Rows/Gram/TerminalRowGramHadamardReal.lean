import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramHadamard
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowWeightedCauchyBinet
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSumAxis

/-!
# The real weighted determinant in the terminal volume bound

On a positive row grid the existing weighted Cauchy–Binet expansion
identifies the actual Gram determinant as a sum of nonnegative real terms.
The uniform Hadamard bound therefore bounds this real determinant.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramHadamardReal

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowWeightedGram (weightedGram)
open TerminalRowMultiplicity (digitRows)
open TerminalRowIncreasing (increasingWordBit increasing_rows_bit_cases)
open TerminalRowWeightedCauchyBinet (weightedBody weightedMinorSquareSum weighted_body_skipped
  weighted_body_represents weighted_gram_cauchy_binet)
open TerminalRowGramHadamardSchedule (columnCaps)
open TerminalRowGramHadamard (weighted_gram_hadamard)
open TerminalRowGramPivotOrder (determinantValue)
open GaussianScalarDeterminant (scalarDet scalar_det_canonical)
open GaussianRationalHorner (represents scalar_congr)
open GaussianRationalMatrixFiniteSums (scalarData subst_scalarData)
open GaussianRationalFiniteSumAxis (rowAxes sum_axis)
open GaussianRationalDeflationError (zeroBody zero_sum zero_term)
open GaussianScalarOrderCut (scalar_nonnegative)
open GaussianRationalSyntheticBounds (natCode)
open RationalGaussianEmbedding (axis axis_congr axis_zero axis_roundtrip native embed scalarZero scalar_zero_represents)
open RationalGaussianRealPart (realBody real_sum real_zero)
open RationalScalarPowerGaussianEmbedding (power)
open RationalArgmin (rationalLE rationalLE_congr antisymm reflexive)
open RationalArithmetic (order_of_representations)
open GaussianTranslatedNonconstant (recode_eq)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem native_real_nonnegative (q t D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] represents q (native (ZT.ofNat t)) D) :
    Γ ⊢[PRAAx] axis q ⋏ rationalLE (natCode zero) (fstT q) := by
  have im : Γ ⊢[PRAAx] RationalArithmetic.represents (sndT q) (ZT.ofNat zero) D := by
    apply scalar_congr (.eqRefl _) _ (.eqRefl _) h.andE₂
    apply ZT.derive
    simp only [native, ComplexLogarithmRemainder.eval_im_code]
  have re : Γ ⊢[PRAAx] RationalArithmetic.represents (fstT q) (ZT.ofNat t) D := by
    apply scalar_congr (.eqRefl _) _ (.eqRefl _) h.andE₁
    apply ZT.derive
    simp only [native, ComplexLogarithmRemainder.eval_re_code]
  have order : Γ ⊢[PRAAx] zle (ZT.ofNat zero * ZT.ofNat D) (ZT.ofNat zero * ZT.ofNat D) :=
    le_refl _
  refine .andI (antisymm ?_ ?_) (scalar_nonnegative _ t D hD re)
  · exact order_of_representations _ _ _ _ _ _ im (scalar_zero_represents D) hD hD order
  · exact order_of_representations _ _ _ _ _ _ (scalar_zero_represents D) im hD hD order

private theorem weighted_minor_real_nonnegative (w : PTm 2) (A b N x u : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) :
    let q := inst2 (weightedBody w) u (scalarData A x N b)
    Γ ⊢[PRAAx] axis q ⋏ rationalLE (natCode zero) (fstT q) := by
  intro q
  refine .orE (increasing_rows_bit_cases (digitRows b N u) N) ?_ ?_
  · let Δ := (increasingWordBit b N u ≐ zero) :: Γ
    have z := weighted_body_skipped (Γ := Δ) w A b N x u Prf.hyp0
    exact .andI (axis_congr z.eqSymm axis_zero)
      (rationalLE_congr (.eqRefl _) ((congrFst z).eqTrans real_zero).eqSymm (reflexive _))
  · let Δ := (increasingWordBit b N u ≐ one) :: Γ
    have h := weighted_body_represents (Γ := Δ) w A b N x u hb.wk Prf.hyp0
    exact native_real_nonnegative _ _ _ (GaussianRationalHorner.positive_product _ _
      (GaussianRationalL1.raw_den_positive _) (GaussianRationalL1.raw_den_positive _)) h

/-- The determinant is exactly its embedded nonnegative real component on the original row grid. -/
theorem weighted_gram_real_nonnegative (w : PTm 2) (A b N x : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] (scalarDet (weightedGram w A b N x) N ≐ embed (determinantValue w A b N x)) ⋏
      rationalLE (natCode zero) (determinantValue w A b N x) := by
  let t := weightedBody w
  let z := scalarData A x N b
  let M := pw b N
  let D := scalarDet (weightedGram w A b N x) N
  have read := weighted_gram_cauchy_binet w A b N x hb
  have hb' : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift b) := by
    simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_succ, PTm.subst_zero] using hb.shift
  have hAxis : Γ ⊢[PRAAx] rowAxes t z := by
    refine .allI ?_
    simpa only [t, z, Syn.shift, subst_scalarData] using
      (weighted_minor_real_nonnegative w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (var 0) hb').andE₁
  have actualAxis : Γ ⊢[PRAAx] axis D := axis_congr read.eqSymm (sum_axis t M z hAxis)
  refine .andI ((recode_eq D (scalar_det_canonical _ _)).eqSymm.eqTrans (axis_roundtrip D actualAxis)) ?_
  have terms : Γ ⊢[PRAAx] RationalFiniteSum.termwiseLE zeroBody (realBody t) M zero z := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    have hz : inst2 zeroBody (var 0 : PTm (n + 1)) zero = natCode zero := zero_term _ _
    have h := (weighted_minor_real_nonnegative (Γ := Δ) w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x)
      (var 0) hb'.wk).andE₂
    simp only [z, Syn.shift, subst_scalarData, PTm.subst_zero, RationalFiniteSum.term, hz]
    simpa only [t, Δ, Syn.shift, realBody, inst2, subst_fstT] using h
  exact rationalLE_congr (zero_sum M zero)
    ((congrFst read).eqTrans (real_sum t M z)).eqSymm
    (RationalFiniteSum.sum_monotone zeroBody (realBody t) M zero z terms)

/-- The original actual weighted Gram determinant is real, nonnegative and bounded by the
uniform squared column cap to the original number of columns. -/
theorem weighted_gram_hadamard_real (w : PTm 2) (A b N x L : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (initial : Γ ⊢[PRAAx] columnCaps w A b N x L) :
    Γ ⊢[PRAAx] (scalarDet (weightedGram w A b N x) N ≐ embed (determinantValue w A b N x)) ⋏
      (rationalLE (natCode zero) (determinantValue w A b N x) ⋏
        rationalLE (determinantValue w A b N x) (power L N)) := by
  have h := weighted_gram_real_nonnegative w A b N x hb
  exact .andI h.andE₁ (.andI h.andE₂ (weighted_gram_hadamard w A b N x L initial))

/-- The real determinant bound as a closed object sequent on the original row grid. -/
theorem actual_weighted_gram_hadamard_real_closed (w : PTm 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
      (le one (var 1) ⟶ columnCaps w (var 0) (var 1) (var 2) (var 3) (var 4) ⟶
        (scalarDet (weightedGram w (var 0) (var 1) (var 2) (var 3)) (var 2) ≐
          embed (determinantValue w (var 0) (var 1) (var 2) (var 3))) ⋏
        (rationalLE (natCode zero) (determinantValue w (var 0) (var 1) (var 2) (var 3)) ⋏
          rationalLE (determinantValue w (var 0) (var 1) (var 2) (var 3)) (power (var 4) (var 2)))) :=
  closeUniv 5 (.impI (.impI (weighted_gram_hadamard_real w _ _ _ _ _ Prf.hyp1 Prf.hyp0)))


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramHadamardReal
