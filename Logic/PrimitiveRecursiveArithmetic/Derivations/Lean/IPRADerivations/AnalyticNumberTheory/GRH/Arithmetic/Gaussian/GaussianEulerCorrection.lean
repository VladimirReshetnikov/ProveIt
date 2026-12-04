import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Radical
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Foundations.GuardedTotalization

/-!
# The finite Gaussian Euler correction

The radical's actual prime-divisor bit selects the correction terms
at the changed level. Integer norm caps on the selected local samples
multiply over this same finite fold.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianEulerCorrection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e inst2_F₁)
open LeanProofs.IPRA.AnalyticNumberTheory.Radical (rad rad_pos rad_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalFiniteProduct (qprod product_zero product_succ)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (qone qone_bounded bound_congr bounded_product_one bounded_difference_one)
open GaussianCoefficientNameBounds (bounded_radius_mono_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def productLaw (f b : PTm 2) (x y K : PTm n) : Fm PTm n :=
  bounded (qprod f K x) (ap2 (prodF b) K y) one

ipra_subst productLaw

/-- Multiply the exact integer radius bounds of the live factors
along the actual Gaussian fold. -/
theorem bounded_product_by_radii (f b : PTm 2) (x y N : PTm n)
    (pointwise : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      bounded (inst2 f (var 0) (Syn.shift x)) (inst2 b (var 0) (Syn.shift y)) one)) :
    Γ ⊢[PRAAx] bounded (qprod f N x) (ap2 (prodF b) N y) one := by
  let P := productLaw f b (Syn.shift x) (Syn.shift y) (var 0)
  suffices result : Γ ⊢[PRAAx] P.subst (Syn.inst N) by
    change Γ ⊢[PRAAx] productLaw f b x y N
    simpa only [P, subst_productLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using result
  refine qfIndUpTo (P := P) N (le_QF _ _) ?_ ?_
  · simpa only [P, subst_productLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      (show Γ ⊢[PRAAx] productLaw f b x y zero from
        bound_congr (product_zero _ _).eqSymm (prod_zero _ _).eqSymm (.eqRefl _) qone_bounded)
  · simp only [P, subst_productLaw, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
    have prev : Δ ⊢[PRAAx] productLaw f b (Syn.shift x) (Syn.shift y) (var 0) := Prf.hyp1
    have localBound : Δ ⊢[PRAAx] bounded (inst2 f (var 0) (Syn.shift x))
        (inst2 b (var 0) (Syn.shift y)) one :=
      .impE pointwise.allOpen.wk.wk Prf.hyp0
    exact bound_congr (product_succ f _ _).eqSymm (prod_succ b _ _).eqSymm (.eqRefl _)
      (bounded_product_one prev localBound)

/-- One minus the supplied approximation at a prime divisor, with the
multiplicative identity at every unselected slot. -/
def factor (Q p z : PTm n) : PTm n := sel (inst2 eB p Q) (qsub qone z) qone

private def factorBody : PTm 2 :=
  factor (fstT (var 1)) (var 0) (entry (sndT (var 1)) (var 0))

/-- The correction uses the sample at slot p for the local value
chi(p) times p raised to the negative query. -/
def correction (Q Z : PTm n) : PTm n := qprod factorBody (succ Q) (pairT Q Z)

ipra_subst factor [EulerProduct.inst2_e, GaussianRationalMetric.subst_qsub]
ipra_subst correction

theorem factor_at (Q Z p : PTm n) : Γ ⊢[PRAAx]
    inst2 factorBody p (pairT Q Z) ≐ factor Q p (entry Z p) := by
  ipra_congr (factor (var 0) (var 1) (entry (var 2) (var 1)) : PTm 3)
    with [fst_pair Q Z, .eqRefl p, snd_pair Q Z] using [factorBody, inst2, subst_factor, subst_entry]

theorem factor_inactive (Q p z : PTm n) (h : Γ ⊢[PRAAx] inst2 eB p Q ≐ zero) :
    Γ ⊢[PRAAx] factor Q p z ≐ qone :=
  sel_zero h

theorem factor_active (Q p z : PTm n) (h : Γ ⊢[PRAAx] inst2 eB p Q ≐ one) :
    Γ ⊢[PRAAx] factor Q p z ≐ qsub qone z :=
  sel_one h

theorem mask_cases (Q p : PTm n) :
    Γ ⊢[PRAAx] inst2 eB p Q ≐ zero ⋎ inst2 eB p Q ≐ one := by
  rw [inst2_e]
  refine .orE (isP_01 p) (.orI₁ (mul_eq_zero_of_left Prf.hyp0)) ?_
  refine .orE (eq_or_ne (rem Q p) zero) ?_ ?_
  · exact .orI₂ ((congrMul Prf.hyp1 (eqb_of_eq Prf.hyp0)).eqTrans (one_mul _))
  · exact .orI₁ (mul_eq_zero_of_right (eqb_of_ne Prf.hyp0))

private abbrev radiusBody : PTm 2 :=
  LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct.pB
    LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct.F₁

private theorem radius_at (Q p : PTm n) : inst2 radiusBody p Q = pw p (inst2 eB p Q) :=
  (LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct.inst2_pB _ p Q).trans (congrArg (fun b => pw b (inst2 eB p Q)) (inst2_F₁ p Q))

/-- An active correction slot has prime index at least two. -/
theorem active_prime (Q p : PTm n) (h : Γ ⊢[PRAAx] inst2 eB p Q ≐ one) :
    Γ ⊢[PRAAx] le two p := by
  refine .orE (isP_01 p) ?_ (prime_of_isP Prf.hyp0).andE₁
  have absent : ((isP p ≐ zero) :: Γ) ⊢[PRAAx] inst2 eB p Q ≐ zero := by
    rw [inst2_e]
    exact mul_eq_zero_of_left Prf.hyp0
  exact succ_ne_zero' _ (h.wk.eqSymm.eqTrans absent)

/-- The correction fold depends only on the supplied values at its
active slots. -/
theorem correction_congr_active (Q X Y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ Q)) ⟶
      inst2 eB (var 0) (Syn.shift Q) ≐ one ⟶
      entry (Syn.shift X) (var 0) ≐ entry (Syn.shift Y) (var 0))) :
    Γ ⊢[PRAAx] correction Q X ≐ correction Q Y := by
  unfold correction
  apply GaussianRationalFiniteProduct.product_congr_bounded
  refine .allI (.impI ?_)
  let q := Syn.shift Q
  let x := Syn.shift X
  let y := Syn.shift Y
  let p : PTm (n+1) := var 0
  rw [show Syn.shift (pairT Q X) = pairT q x by simp [q,x,Syn.shift,subst_pairT],
    show Syn.shift (pairT Q Y) = pairT q y by simp [q,y,Syn.shift,subst_pairT]]
  refine ((factor_at q x p).eqTrans (?_ : _ ⊢[PRAAx] factor q p (entry x p) ≐
    factor q p (entry y p))).eqTrans (factor_at q y p).eqSymm
  refine .orE (mask_cases q p) ?_ ?_
  · exact (factor_inactive _ _ _ Prf.hyp0).eqTrans (factor_inactive _ _ _ Prf.hyp0).eqSymm
  · have entries := Prf.impE (Prf.impE h.allOpen.wk.wk Prf.hyp1) Prf.hyp0
    exact (factor_active _ _ _ Prf.hyp0).eqTrans
      ((GaussianRationalSyntheticDivision.qsub_congr (.eqRefl _) entries).eqTrans
        (factor_active _ _ _ Prf.hyp0).eqSymm)

private theorem factor_radius (Q p z : PTm n)
    (on : Γ ⊢[PRAAx] inst2 eB p Q ≐ one ⟶ bounded z one one) :
    Γ ⊢[PRAAx] bounded (factor Q p z) (inst2 radiusBody p Q) one := by
  refine .orE (mask_cases Q p) ?_ ?_
  · have radius : ((inst2 eB p Q ≐ zero) :: Γ) ⊢[PRAAx] inst2 radiusBody p Q ≐ one := by
      rw [radius_at]
      exact (congrAp2 powF Prf.hyp0 (.eqRefl _)).eqTrans (pw_zero _)
    exact bound_congr (factor_inactive Q p z Prf.hyp0).eqSymm radius.eqSymm (.eqRefl _) qone_bounded
  · have radius : ((inst2 eB p Q ≐ one) :: Γ) ⊢[PRAAx] inst2 radiusBody p Q ≐ p := by
      rw [radius_at]
      exact (congrAp2 powF Prf.hyp0 (.eqRefl _)).eqTrans (Common.pw_one _)
    have cap := bounded_difference_one qone_bounded (.impE on.wk Prf.hyp0)
    exact bound_congr (factor_active Q p z Prf.hyp0).eqSymm radius.eqSymm (.eqRefl _)
      (bounded_radius_mono_same (le_refl one)
        (le_congr (show _ ⊢[PRAAx] two ≐ one + one by ipra_ring) (.eqRefl _) (active_prime Q p Prf.hyp0)) cap)

/-- The correction has norm at most the actual modulus once the live
local inputs have norm at most one. The proof first bounds it by the
actual radical and then uses the object divisibility of that radical. -/
theorem correction_bounded (Q Z : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (localBounds : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ Q)) ⟶
      inst2 eB (var 0) (Syn.shift Q) ≐ one ⟶
        bounded (entry (Syn.shift Z) (var 0)) one one)) :
    Γ ⊢[PRAAx] bounded (correction Q Z) Q one := by
  have pointwise : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ Q)) ⟶
      bounded (inst2 factorBody (var 0) (Syn.shift (pairT Q Z)))
        (inst2 radiusBody (var 0) (Syn.shift Q)) one) := by
    refine .allI (.impI ?_)
    rw [show Syn.shift (pairT Q Z) = pairT (Syn.shift Q) (Syn.shift Z) by simp [Syn.shift, subst_pairT]]
    exact bound_congr (factor_at _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
      (factor_radius _ _ _ (.impE localBounds.allOpen.wk Prf.hyp0))
  have bound : Γ ⊢[PRAAx] bounded (correction Q Z) (rad Q) one :=
    bounded_product_by_radii factorBody radiusBody (pairT Q Z) Q (succ Q) pointwise
  exact bounded_radius_mono_same (le_refl one)
    (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_le' (rad_pos Q) (rad_dvd Q) hQ) bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianEulerCorrection
