import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProduct
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReduction
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalFiniteGeometric

/-! # A coefficient buffer for each finite affine geometric prefix -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelGeometricBuffer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qadd qmul qzero evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qzero_canonical qone_canonical)
open GaussianRationalReciprocal (qone power power_zero power_succ)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalMonicReduction (singleton singleton_length singleton_evaluation)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalPolynomialBuffers (added leftPad added_length pad_length pad_evaluation added_evaluation
  subst_added subst_leftPad)
open GaussianRationalPolynomialProduct (product product_length product_evaluation subst_product)
open GaussianRationalFiniteGeometric (body body_at geometricSum subst_geometricSum)
open GaussianRationalFiniteSum (sum sum_zero sum_shift_first sum_congr_bounded
  multiplyBody multiply_body_at sum_multiply)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem geometric_succ (z k : PTm n) :
    Γ ⊢[PRAAx] geometricSum z (succ k) ≐ qadd (qmul z (geometricSum z k)) qone := by
  have S : Γ ⊢[PRAAx] sum (shiftBody body) k z ≐ sum (multiplyBody body) k (pairT z z) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let w := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift k) :: Γ.map Fm.shift
    have e := multiply_body_at (Γ := Δ) body w i w
    simp only [body_at] at e
    have d := (power_succ (Γ := Δ) w i).eqTrans (qmul_commutative _ _)
    simpa only [w,i,Δ,Syn.shift,subst_pairT,inst2_shiftBody,body_at] using d.eqTrans e.eqSymm
  have a : Γ ⊢[PRAAx] inst2 body zero z ≐ qone := by simpa only [body_at] using power_zero (Γ := Γ) z
  exact (sum_shift_first body k z).eqTrans
    ((qadd_congr a (S.eqTrans (sum_multiply body z k z))).eqTrans (GaussianReciprocalHorner.qadd_commutative _ _))

def advance (A Q k : PTm n) : PTm n :=
  added (product A Q one k) (leftPad (singleton qone) (succ k)) (succ (succ k))

def step : PTm 3 := advance (var 2) (var 1) (var 0)
def program : PR 2 := rec2 (singleton qzero : PTm 1) step

/-- The extra leading coefficient is retained, so the buffer has the
same length at every input, including the zero prefix. -/
def buffer (A k : PTm n) : PTm n := ap2 program k A

ipra_subst advance [GaussianRationalMonicReduction.subst_singleton]
ipra_subst buffer

theorem buffer_zero (A : PTm n) :
    Γ ⊢[PRAAx] buffer A zero ≐ singleton qzero := by
  simpa only [buffer,program,GaussianRationalMonicReduction.subst_singleton,GaussianRationalHorner.subst_qzero]
    using rec2_zero (Γ := Γ) (singleton qzero : PTm 1) step A

theorem buffer_succ (A k : PTm n) :
    Γ ⊢[PRAAx] buffer A (succ k) ≐ advance A (buffer A k) k := by
  simpa only [buffer,program,step,subst_advance,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one]
    using rec2_succ (Γ := Γ) (singleton qzero : PTm 1) step k A

private def lengthLaw (A k : PTm n) : Fm PTm n := length (buffer A k) ≐ succ k

ipra_subst lengthLaw

theorem buffer_length (A k : PTm n) : Γ ⊢[PRAAx] length (buffer A k) ≐ succ k := by
  have all : Γ ⊢[PRAAx] .all (lengthLaw (Syn.shift A) (var 0)) := by
    ipra_qfind [subst_lengthLaw]
    · exact (buffer_zero A).fstE
    · exact (buffer_succ (Syn.shift A) (var 0)).fstE
  change Γ ⊢[PRAAx] lengthLaw A k
  ipra_simpa_inst [subst_lengthLaw] using all.allE k

private theorem advance_at (A Q k z : PTm n)
    (ha : Γ ⊢[PRAAx] length A ≐ two) (hq : Γ ⊢[PRAAx] length Q ≐ succ k) :
    Γ ⊢[PRAAx] evaluate (advance A Q k) z ≐ qadd (qmul (evaluate A z) (evaluate Q z)) qone := by
  let P := product A Q one k
  let C := leftPad (singleton qone) (succ k)
  have hp : Γ ⊢[PRAAx] length P ≐ succ (succ k) :=
    (product_length A Q one k).eqTrans (congrSucc (by ipra_ring))
  have hc : Γ ⊢[PRAAx] length C ≐ succ (succ k) :=
    (pad_length _ _).eqTrans ((congrAdd (.eqRefl _) (singleton_length qone)).eqTrans (succ_eq_add_one (succ k)).eqSymm)
  have e : Γ ⊢[PRAAx] evaluate C z ≐ qone :=
    (pad_evaluation _ _ _).eqTrans ((singleton_evaluation _ _).eqTrans (recode_eq _ qone_canonical))
  exact (added_evaluation P C (succ (succ k)) z hp hc).eqTrans
    (qadd_congr (product_evaluation A Q one k z ha hq) e)

def law (A z k : PTm n) : Fm PTm n :=
  evaluate (buffer A k) z ≐ geometricSum (evaluate A z) k

ipra_subst law

theorem buffer_at (A z k : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ two) :
    Γ ⊢[PRAAx] evaluate (buffer A k) z ≐ geometricSum (evaluate A z) k := by
  have all : Γ ⊢[PRAAx] .all (law (Syn.shift A) (Syn.shift z) (var 0)) := by
    ipra_qfind [subst_law]
    · exact ((GaussianRationalReconstruction.evaluate_congr (buffer_zero A) (.eqRefl z)).eqTrans
        ((singleton_evaluation _ _).eqTrans (recode_eq _ qzero_canonical))).eqTrans
          (GaussianRationalFiniteSum.sum_zero body (evaluate A z)).eqSymm
    · let a := Syn.shift A
      let q := Syn.shift z
      let i : PTm (n+1) := var 0
      let Δ := law a q i :: Γ.map Fm.shift
      have ha' : Δ ⊢[PRAAx] length a ≐ two := by simpa [a,Δ,Fm.shift,Syn.shift] using ha.shift.wk
      exact (GaussianRationalReconstruction.evaluate_congr (buffer_succ a i) (.eqRefl q)).eqTrans
        ((advance_at a (buffer a i) i q ha' (buffer_length a i)).eqTrans
          ((qadd_congr (qmul_congr (.eqRefl _) (Prf.hyp0 : Δ ⊢[PRAAx] law a q i)) (.eqRefl _)).eqTrans
            (geometric_succ (evaluate a q) i).eqSymm))
  change Γ ⊢[PRAAx] law A z k
  ipra_simpa_inst [subst_law] using all.allE k

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelGeometricBuffer
