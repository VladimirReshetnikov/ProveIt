import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Counting.CountedDiskBlaschkeCount
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalProductAlgebra

/-! # Exact factorization of the selected linear factors -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskBlaschkeFactorization

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CountedDiskRationalBlaschke (denominator subst_denominator)
open CountedDiskRationalBlaschkeProduct (factorBody rootProduct factor_at)
open CountedDiskBlaschkeCount (rootRadii)
open GaussianRationalHorner (canonical qmul)
open GaussianRationalMetric (qsub subst_qsub bounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalFiniteProduct (qprod product_congr_bounded)
open GaussianRationalProductAlgebra (multiplyBody multiply_body_at product_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominatorBody : PTm 2 :=
  denominator (entry (fstT (var 1)) (var 0)) (sndT (var 1))

def linearBody : PTm 2 :=
  qsub (sndT (var 1)) (entry (fstT (var 1)) (var 0))

def denominatorProduct (R N z : PTm n) : PTm n := qprod denominatorBody N (pairT R z)
def linearProduct (R N z : PTm n) : PTm n := qprod linearBody N (pairT R z)

ipra_subst denominatorProduct
ipra_subst linearProduct

private theorem entry_at_pair (R z i : PTm n) :
    Γ ⊢[PRAAx] entry (fstT (pairT R z)) i ≐ entry R i := by
  ipra_congr (entry (var 0) (var 1) : PTm 2) with [fst_pair R z, .eqRefl i] using [subst_entry]

theorem denominator_at (R z i : PTm n) :
    Γ ⊢[PRAAx] inst2 denominatorBody i (pairT R z) ≐ denominator (entry R i) z := by
  simp only [denominatorBody, inst2, subst_denominator, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (denominator (var 0) (var 1) : PTm 2)
    with [entry_at_pair R z i, snd_pair R z] using [subst_denominator]

theorem linear_at (R z i : PTm n) :
    Γ ⊢[PRAAx] inst2 linearBody i (pairT R z) ≐ qsub z (entry R i) := by
  simp only [linearBody, inst2, subst_qsub, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact GaussianRationalSyntheticDivision.qsub_congr (snd_pair R z) (entry_at_pair R z i)

/-- The literal rational factor fold and its polynomial denominator
fold multiply to the exact selected linear product at a disk query. -/
theorem linear_product_factorization (R N z : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z one one) (hr : Γ ⊢[PRAAx] rootRadii R N) :
    Γ ⊢[PRAAx] linearProduct R N z ≐ qmul (rootProduct R N z) (denominatorProduct R N z) := by
  let x := pairT R z
  have rows : Γ ⊢[PRAAx] termsEqual linearBody (multiplyBody factorBody denominatorBody) N x x := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let r := Syn.shift R
    let w := Syn.shift z
    let a := entry r (var 0)
    have hroot : Δ ⊢[PRAAx] canonical a ⋏ bounded a (num 14) (num 15) := hr.allOpen.wk.impE Prf.hyp0
    have hz' : Δ ⊢[PRAAx] bounded w one one := by
      simpa only [w, Syn.shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
        using (GaussianRationalMetric.shift_bounded_one hz).wk
    have hsplit := CountedDiskRationalBlaschkeBoundary.factor_mul_denominator a w hroot.andE₂ hz'
    have hpair : Syn.shift x = pairT r w := by simp only [x, r, w, Syn.shift, subst_pairT]
    change Δ ⊢[PRAAx] inst2 linearBody (var 0) (Syn.shift x) ≐
      inst2 (multiplyBody factorBody denominatorBody) (var 0) (Syn.shift x)
    rw [hpair, multiply_body_at]
    exact (linear_at r w (var 0)).eqTrans (hsplit.eqSymm.eqTrans
      (qmul_congr (factor_at r w (var 0)) (denominator_at r w (var 0))).eqSymm)
  exact (product_congr_bounded _ _ _ _ _ rows).eqTrans (product_multiply _ _ _ _)

/-- Replacing the selected linear factors by their rational Blaschke
factors multiplies the unselected part by the actual polynomial denominators. -/
theorem factorized_value (R N z f u : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z one one) (hr : Γ ⊢[PRAAx] rootRadii R N)
    (hf : Γ ⊢[PRAAx] f ≐ qmul u (linearProduct R N z)) :
    Γ ⊢[PRAAx] f ≐ qmul (qmul u (denominatorProduct R N z)) (rootProduct R N z) :=
  hf.eqTrans ((qmul_congr (.eqRefl _) (linear_product_factorization R N z hz hr)).eqTrans
    ((qmul_congr (.eqRefl _) (GaussianRationalPowerAlgebra.qmul_commutative _ _)).eqTrans
      (GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskBlaschkeFactorization
