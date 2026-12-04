import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicInterval
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.RationalArithmetic.Grids.RationalCubeMidpoint
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicChebyshev

/-! # Exact successor on a fixed-factorial harmonic interval -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianHarmonicIntervalStep

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSquareSum (S_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open GammaEulerMesh (factorial_positive factorial_quotient)
open Products (fact)
open RationalGaussianEmbedding (embed native embed_from_representation embed_canonical)
open RationalHarmonicInterval (common common_value)
open GaussianRationalHorner (qadd represents canonical_unique qadd_canonical qadd_represents represents_congr)
open GaussianPositiveRealArithmetic (positive positive_from_representation)
open RationalCubeMidpoint (fraction fraction_represents)
open ComplexLogarithmRemainder (add eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_add im_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact Gaussian embedding of the common numerator H_N-H_Q. -/
def intervalPoint (Q N L : PTm n) : PTm n := embed (common N Q one L)

ipra_subst intervalPoint [one]

theorem interval_representation (Q N L : PTm n) :
    Γ ⊢[PRAAx] represents (intervalPoint Q N L)
      (native (⟨S N (fact L), S Q (fact L)⟩ : ZT n)) (fact L) := by
  apply represents_congr (.eqRefl _) _ (.eqRefl _)
    (embed_from_representation _ _ _ (common_value N Q one L))
  have eN := natEq (congrAp2 (sumF hB) (one_mul N) (.eqRefl (fact L)) : Γ ⊢[PRAAx] S (one*N) (fact L) ≐ S N (fact L))
  have eQ := natEq (congrAp2 (sumF hB) (one_mul Q) (.eqRefl (fact L)) : Γ ⊢[PRAAx] S (one*Q) (fact L) ≐ S Q (fact L))
  apply equal_of_values
  · simp only [native, eval_re_code, RationalHarmonicInterval.numerator]
    simp only [ZT.toZ]
    rw [eN, eQ]
  · simp only [native, eval_im_code]

theorem interval_positive (Q N L : PTm n) (hQN : Γ ⊢[PRAAx] le Q N) :
    Γ ⊢[PRAAx] positive (intervalPoint Q N L) := by
  apply positive_from_representation _ (monus (S N (fact L)) (S Q (fact L))) (fact L)
    (embed_canonical _) (factorial_positive L)
  apply represents_congr (.eqRefl _) _ (.eqRefl _) (interval_representation Q N L)
  have e := natEq (eq_add_of_le (S_mono (fact L) hQN))
  apply equal_of_values
  · simp only [native, eval_re_code, ZT.toZ_ofNat]
    simp only [ZT.toZ]
    ipra_simps
    linear_combination e
  · simp only [native, eval_im_code]

/-- Advancing the right endpoint adds the boxed reciprocal while keeping
the exact denominator `fact L` on the harmonic interval. -/
theorem interval_point_succ (Q N L : PTm n) (hL : Γ ⊢[PRAAx] le (succ N) L) :
    Γ ⊢[PRAAx] intervalPoint Q (succ N) L ≐
      qadd (intervalPoint Q N L) (embed (fraction one (succ N))) := by
  let F := fact L
  let j := succ N
  let u := quo F j
  let f := fraction one j
  let v : ZT n := ⟨S N F, S Q F⟩
  have hF := factorial_positive (Γ := Γ) L
  have hj := Common.one_le_succ (Γ := Γ) N
  have d := natEq (factorial_quotient (Γ := Γ) j L hj hL)
  have hr : Γ ⊢[PRAAx] RationalArithmetic.represents f (ZT.ofNat u) F := by
    have source := ZT.toZ_eq (fraction_represents (Γ := Γ) one j hj)
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat] at source ⊢
    simp only [F, u] at source ⊢
    ipra_simps
    linear_combination Groth.ι (IPRA.Q.mk Γ u)*source
      + ZT.toZ Γ (RationalSupMetric.numeratorOf f)*d
  have rs := qadd_represents (intervalPoint Q N L) (embed f) (native v) (native (ZT.ofNat u)) F hF
    (interval_representation Q N L) (embed_from_representation f (ZT.ofNat u) F hr)
  refine canonical_unique _ _ _ F (embed_canonical _) (qadd_canonical _ _) hF
    (interval_representation Q (succ N) L) (represents_congr (.eqRefl _) ?_ (.eqRefl _) rs)
  have step := natEq (S_succ (Γ := Γ) N F)
  apply equal_of_values
  · simp only [re_add, native, eval_re_code, v, ZT.toZ_ofNat]
    simp only [ZT.toZ]
    dsimp only [F, u, j] at step ⊢
    ipra_simps
    linear_combination -step
  · simp only [im_add, native, eval_im_code, ZT.toZ_ofNat]
    ipra_simps
    ring

def harmonicPrefix (Q L k : PTm n) : PTm n := intervalPoint Q (Q+k) L

ipra_subst harmonicPrefix

theorem prefix_positive (Q L k : PTm n) : Γ ⊢[PRAAx] positive (harmonicPrefix Q L k) :=
  interval_positive Q (Q+k) L (le_add_right Q k)

theorem prefix_zero (Q L : PTm n) : Γ ⊢[PRAAx] harmonicPrefix Q L zero ≐ GaussianRationalHorner.qzero := by
  have hn : Γ ⊢[PRAAx] harmonicPrefix Q L zero ≐ intervalPoint Q Q L := by
    unfold harmonicPrefix
    ipra_congr (intervalPoint (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl Q, add_zero Q, .eqRefl L]
  refine hn.eqTrans (canonical_unique _ _ _ (fact L) (embed_canonical _)
    GaussianRationalSyntheticDivision.qzero_canonical (factorial_positive L) ?_
    (GaussianRationalHorner.zero_represents (fact L)))
  apply represents_congr (.eqRefl _) _ (.eqRefl _) (interval_representation Q Q L)
  apply equal_of_values
  · simp only [native, eval_re_code, GaussianRootAlgebra.re_zero]
    simp only [ZT.toZ]
    ring
  · simp [native, eval_im_code, GaussianRootAlgebra.im_zero, ZT.toZ_ofNat]

theorem prefix_succ (Q L k : PTm n) (hL : Γ ⊢[PRAAx] le (succ (Q+k)) L) :
    Γ ⊢[PRAAx] harmonicPrefix Q L (succ k) ≐
      qadd (harmonicPrefix Q L k) (embed (fraction one (succ (Q+k)))) := by
  have hn : Γ ⊢[PRAAx] harmonicPrefix Q L (succ k) ≐ intervalPoint Q (succ (Q+k)) L := by
    unfold harmonicPrefix
    ipra_congr (intervalPoint (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl Q, add_succ Q k, .eqRefl L]
  exact hn.eqTrans (interval_point_succ Q (Q+k) L hL)

end LeanProofs.IPRA.Analysis.GaussianHarmonicIntervalStep
