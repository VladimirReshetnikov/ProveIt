import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicIntervalVariation

/-!
# A dyadic upper bound for the finite harmonic numerator

Each doubling adds at most one denominator unit to the harmonic sum.
The estimate holds for the original quotient summands and for any
common numerator.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalHarmonicDyadicUpper

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB S_one pw2_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.Common (mul_cancel_le)
open RationalHarmonicIntervalVariation (harmonic_increment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem offset_next (Q j F : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (ih : Γ ⊢[PRAAx] le (S (Q*pw two j) F) (S Q F+j*F)) :
    Γ ⊢[PRAAx] le (S (Q*pw two (succ j)) F) (S Q F+succ j*F) := by
  let v := Q*pw two j
  have hv : Γ ⊢[PRAAx] le one v :=
    le_congr (Common.mul_one_right one) (.eqRefl _)
      (Common.mul_le_mul hQ (Order.zero_lt_of_eq_succ (pw2_pos j)))
  have same : Γ ⊢[PRAAx] Q*pw two (succ j) ≐ v+v :=
    (congrMul (.eqRefl _) (pw_succ two j)).eqTrans (by dsimp only [v]; ipra_ring)
  have delta : Γ ⊢[PRAAx] monus (v+v) v ≐ v := add_monus' v v
  have increment := harmonic_increment (Γ := Γ) (v+v) v F (le_add_right v v)
  have clear : Γ ⊢[PRAAx] le (v*S (Q*pw two (succ j)) F) (v*(S v F+F)) :=
    le_congr (congrMul (.eqRefl _) (congrAp2 (sumF hB) same.eqSymm (.eqRefl F)))
      ((congrAdd (.eqRefl _) (congrMul delta (.eqRefl F))).eqTrans (by ipra_ring)) increment
  exact le_trans (mul_cancel_le hv clear)
    (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right F ih))

private def offsetLaw (Q j F : PTm n) : Fm PTm n :=
  le (S (Q*pw two j) F) (S Q F+j*F)

ipra_subst offsetLaw [S]

/-- Each doubling of an arbitrary positive starting index costs at most F. -/
theorem offset_dyadic (Q j F : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (S (Q*pw two j) F) (S Q F+j*F) := by
  have hs : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift Q) := by simpa [Fm.shift,Syn.shift] using hQ.shift
  have all : Γ ⊢[PRAAx] .all (offsetLaw (Syn.shift Q) (var 0) (Syn.shift F)) := by
    ipra_qfind (le_QF _ _) [subst_offsetLaw]
    · unfold offsetLaw
      exact le_congr (congrAp2 (sumF hB) ((congrMul (.eqRefl _) (pw_zero two)).eqTrans
        (Common.mul_one_right Q)) (.eqRefl F)).eqSymm (by ipra_ring) (le_refl _)
    · exact offset_next _ _ _ hs.wk Prf.hyp0
  change Γ ⊢[PRAAx] offsetLaw Q j F
  ipra_simpa_inst [subst_offsetLaw] using all.allE j

/-- Bounds the exact numerator on the interval from Q to Q*N. -/
theorem offset_upper (Q N j F : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le N (pw two j)) : Γ ⊢[PRAAx]
    le (S (Q*N) F) (S Q F+j*F) :=
  le_trans (S_mono F (mul_le_mul_left Q hN)) (offset_dyadic Q j F hQ)

theorem dyadic (j F : PTm n) : Γ ⊢[PRAAx] le (S (pw two j) F) ((one+j)*F) := by
  have dist : Γ ⊢[PRAAx] F+j*F ≐ (one+j)*F := by ipra_ring
  have s1 : Γ ⊢[PRAAx] S one F ≐ F :=
    (congrAp2 (sumF hB) (pw_zero two).eqSymm (.eqRefl F)).eqTrans (S_one F)
  have sumRight := (congrAdd s1 (.eqRefl (j*F))).eqTrans dist
  exact le_congr (congrAp2 (sumF hB) (one_mul _) (.eqRefl _)) sumRight
    (offset_dyadic one j F (le_refl one))

theorem upper (N j F : PTm n) (hN : Γ ⊢[PRAAx] le N (pw two j)) :
    Γ ⊢[PRAAx] le (S N F) ((one+j)*F) :=
  le_trans (S_mono F hN) (dyadic j F)

theorem actual_harmonic_dyadic_upper_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (le (var 0) (pw two (var 1)) ⟶ le (S (var 0) (var 2)) ((one+var 1)*var 2)) :=
  closeUniv 3 (.impI (upper _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.RationalHarmonicDyadicUpper
