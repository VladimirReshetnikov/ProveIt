import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerDerivative
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.GaussianEuclideanResidualRadius
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds

/-! Fixed Horner value and derivative caps on a disk of radius at most
(p/(p+1)). The caps depend on the coefficient bound and the gap to
the unit circle. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.GaussianRationalContractiveHorner

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (horner horner_zero horner_succ qmul qadd)
open GaussianRationalHornerDerivative (derivativePrefix prefix_zero prefix_succ evaluate)
open GaussianRationalMetric (bounded shift_bounded)
open GaussianRationalReciprocal (bounded_product bounded_sum bound_congr)
open GaussianEuclideanResidualRadius (coefficientBounds coefficient_at subst_coefficientBounds)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianMonicResidualRadius (zero_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem advance (w y c p U : PTm n)
    (hw : Γ ⊢[PRAAx] bounded w p (succ p))
    (hy : Γ ⊢[PRAAx] bounded y (U*succ p) one)
    (hc : Γ ⊢[PRAAx] bounded c U one) :
    Γ ⊢[PRAAx] bounded (qadd (qmul y w) c) (U*succ p) one := by
  have hp := Common.one_le_succ (Γ := Γ) p
  have hmul := bound_congr (.eqRefl _) (.eqRefl _) (one_mul (succ p))
    (bounded_product y w (U*succ p) one p (succ p) (le_refl _) hp hy hw)
  have hsum := bound_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right _)
    (bounded_sum _ c (U*succ p*p) (succ p) U one hp (le_refl _) hmul hc)
  exact bounded_radius_mono _ _ _ _ _ hp (le_refl _)
    (le_congr (by ipra_ring) (.eqRefl _) (le_refl (U*succ p*succ p))) hsum

private def prefixBounds (C w p M i : PTm n) : Fm PTm n :=
  bounded (horner C w i) (M*succ p) one ⋏
    bounded (derivativePrefix C w i) (M*succ p*succ p) one

ipra_subst prefixBounds

/-- All prefixes have the same two Euclidean bounds, independently of buffer length. -/
private theorem prefix_bounded (C w p M i : PTm n)
    (hw : Γ ⊢[PRAAx] bounded w p (succ p))
    (hC : Γ ⊢[PRAAx] coefficientBounds C M)
    (hi : Γ ⊢[PRAAx] le i (length C)) :
    Γ ⊢[PRAAx] prefixBounds C w p M i := by
  let sh (t : PTm n) := Syn.shift t
  have hs : Γ.map Fm.shift ⊢[PRAAx] coefficientBounds (sh C) (sh M) := by
    simpa only [sh,Fm.shift,Syn.shift,subst_coefficientBounds] using hC.shift
  have ws : Γ.map Fm.shift ⊢[PRAAx] bounded (sh w) (sh p) (succ (sh p)) := by
    simpa only [sh,Syn.shift,ConciseIPRA.PTm.subst_succ] using shift_bounded hw
  have result : Γ ⊢[PRAAx] (prefixBounds (sh C) (sh w) (sh p) (sh M) (var 0)).subst (Syn.inst i) := by
    refine qfIndAtMost hi ⟨le_QF _ _,le_QF _ _⟩ ?_ ?_
    · ipra_ind_simp [subst_prefixBounds,sh,Syn.subst_inst_shift]
      exact .andI (bound_congr (horner_zero C w).eqSymm (.eqRefl _) (.eqRefl _) (zero_bounded _ one (le_refl _)))
        (bound_congr (prefix_zero C w).eqSymm (.eqRefl _) (.eqRefl _) (zero_bounded _ one (le_refl _)))
    · ipra_ind_simp [subst_prefixBounds,sh,subst_repl_shift,
        show Syn.shift (length C) = length (Syn.shift C) by simp [Syn.shift]]
      refine .impI ?_
      let j : PTm (n+1) := var 0
      let Δ := lt j (length (sh C)) :: prefixBounds (sh C) (sh w) (sh p) (sh M) j :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] prefixBounds (sh C) (sh w) (sh p) (sh M) j := Prf.hyp1
      have hc : Δ ⊢[PRAAx] bounded (entry (sh C) j) (sh M) one := coefficient_at (sh C) (sh M) j hs.wk.wk Prf.hyp0
      exact .andI (bound_congr (horner_succ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
        (advance (sh w) _ _ (sh p) (sh M) ws.wk.wk (Prf.andE₁ ih) hc))
        (bound_congr (prefix_succ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
          (advance (sh w) _ _ (sh p) (sh M*succ (sh p)) ws.wk.wk (Prf.andE₂ ih) (Prf.andE₁ ih)))
  ipra_simpa_inst [subst_prefixBounds,sh] using result

/-- The same derivative cap at any live Horner prefix. -/
theorem derivative_prefix_bounded (C w p M i : PTm n)
    (hw : Γ ⊢[PRAAx] bounded w p (succ p))
    (hC : Γ ⊢[PRAAx] coefficientBounds C M) (hi : Γ ⊢[PRAAx] le i (length C)) :
    Γ ⊢[PRAAx] bounded (derivativePrefix C w i) (M*succ p*succ p) one :=
  (prefix_bounded C w p M i hw hC hi).andE₂

theorem derivative_bounded (C w p M : PTm n) (hw : Γ ⊢[PRAAx] bounded w p (succ p))
    (hC : Γ ⊢[PRAAx] coefficientBounds C M) :
    Γ ⊢[PRAAx] bounded (evaluate C w) (M*succ p*succ p) one :=
  derivative_prefix_bounded C w p M (length C) hw hC (le_refl _)

end LeanProofs.IPRA.Analysis.GaussianRationalContractiveHorner
