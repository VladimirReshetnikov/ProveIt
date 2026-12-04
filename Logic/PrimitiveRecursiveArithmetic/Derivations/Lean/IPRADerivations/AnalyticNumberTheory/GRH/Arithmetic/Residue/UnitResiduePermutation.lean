import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPermutationSum

/-!
# Gaussian rational sums reindexed by multiplication by a unit

The multiplier and modulus are arbitrary projections from the common sum
data. The inverse is the explicit Bézout representative from `PowerResidue`.
Both compositions are the identity on indices strictly below the modulus.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.UnitResiduePermutation

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (boundedRange inverseLaw mappedBody permutation_sum)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mulBody (d q : PTm 1) : PTm 2 :=
  rem (inst1 d (var 1) * var 0) (inst1 q (var 1))

def inverseBody (d q : PTm 1) : PTm 2 :=
  PowerResidue.res (inst1 d (var 1)) (inst1 q (var 1)) (var 0)

@[simp] theorem mul_body_at (d q : PTm 1) (i x : PTm n) :
    inst2 (mulBody d q) i x = rem (inst1 d x * i) (inst1 q x) := by
  simp only [mulBody, inst2, rem, subst_ap2, PTm.subst_mul, subst_inst1, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

@[simp] theorem inverse_body_at (d q : PTm 1) (i x : PTm n) :
    inst2 (inverseBody d q) i x = PowerResidue.res (inst1 d x) (inst1 q x) i := by
  simp only [inverseBody, inst2, PowerResidue.res, PowerResidue.inv, PowerResidue.bC,
    PowerResidue.bS, PowerResidue.bT, rem, subst_ap2, PTm.subst_add, PTm.subst_mul,
    PTm.subst_monus, PTm.subst_pred, subst_eqb, gcd, subst_ex2, Bezout.subst_cur,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_inst1, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem modulus_shift {q : PTm 1} {x : PTm n}
    (hq : Γ ⊢[PRAAx] le two (inst1 q x)) :
    Γ.map Fm.shift ⊢[PRAAx] le two (inst1 q (Syn.shift x)) := by
  simpa only [Syn.shift, subst_inst1, two, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] using LeanProofs.IPRA.Order.shift_le hq

private theorem coprime_shift {d q : PTm 1} {x : PTm n}
    (hd : Γ ⊢[PRAAx] gcd (inst1 d x) (inst1 q x) ≐ one) :
    Γ.map Fm.shift ⊢[PRAAx] gcd (inst1 d (Syn.shift x)) (inst1 q (Syn.shift x)) ≐ one := by
  simpa only [Syn.shift, subst_inst1] using Gcd.shift_coprime hd

theorem mul_range (d q : PTm 1) (x : PTm n) (hq : Γ ⊢[PRAAx] le two (inst1 q x)) :
    Γ ⊢[PRAAx] boundedRange (mulBody d q) (inst1 q x) x := by
  refine .allI (.impI ?_)
  rw [mul_body_at]
  simpa only [Syn.shift, subst_inst1] using Euler.rem_lt (modulus_shift hq).wk
    (inst1 d (Syn.shift x) * var 0)

theorem inverse_range (d q : PTm 1) (x : PTm n) (hq : Γ ⊢[PRAAx] le two (inst1 q x)) :
    Γ ⊢[PRAAx] boundedRange (inverseBody d q) (inst1 q x) x := by
  refine .allI (.impI ?_)
  rw [inverse_body_at]
  simpa only [Syn.shift, subst_inst1] using
    (PowerResidue.res_lt (D := inst1 d (Syn.shift x)) (b := var 0) (modulus_shift hq).wk)

theorem inverse_after_mul (d q : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 q x))
    (hd : Γ ⊢[PRAAx] gcd (inst1 d x) (inst1 q x) ≐ one) :
    Γ ⊢[PRAAx] inverseLaw (mulBody d q) (inverseBody d q) (inst1 q x) x := by
  refine .allI (.impI ?_)
  rw [inverse_body_at, mul_body_at]
  have hi : lt (var 0) (Syn.shift (inst1 q x)) :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (inst1 q (Syn.shift x)) := by
    simpa only [Syn.shift, subst_inst1] using
      (Prf.hyp0 : lt (var 0) (Syn.shift (inst1 q x)) :: Γ.map Fm.shift ⊢[PRAAx]
        lt (var 0) (Syn.shift (inst1 q x)))
  have hq' := (modulus_shift hq).wk (ψ := lt (var 0) (Syn.shift (inst1 q x)))
  exact (PowerResidue.res_unique hq' (coprime_shift hd).wk hi
    (Division.rem_idempotent (Euler.N_pos hq')).eqSymm).eqSymm

theorem mul_after_inverse (d q : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 q x))
    (hd : Γ ⊢[PRAAx] gcd (inst1 d x) (inst1 q x) ≐ one) :
    Γ ⊢[PRAAx] inverseLaw (inverseBody d q) (mulBody d q) (inst1 q x) x := by
  refine .allI (.impI ?_)
  rw [mul_body_at, inverse_body_at]
  have hi : lt (var 0) (Syn.shift (inst1 q x)) :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (inst1 q (Syn.shift x)) := by
    simpa only [Syn.shift, subst_inst1] using
      (Prf.hyp0 : lt (var 0) (Syn.shift (inst1 q x)) :: Γ.map Fm.shift ⊢[PRAAx]
        lt (var 0) (Syn.shift (inst1 q x)))
  have hq' := (modulus_shift hq).wk (ψ := lt (var 0) (Syn.shift (inst1 q x)))
  exact (PowerResidue.res_spec hq' (coprime_shift hd).wk).eqTrans (Euler.rem_small hq' hi)

theorem sum_permutation (t : PTm 2) (d q : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 q x))
    (hd : Γ ⊢[PRAAx] gcd (inst1 d x) (inst1 q x) ≐ one) :
    Γ ⊢[PRAAx] sum (mappedBody t (mulBody d q)) (inst1 q x) x ≐ sum t (inst1 q x) x :=
  permutation_sum t (mulBody d q) (inverseBody d q) (inst1 q x) x
    (mul_range d q x hq) (inverse_range d q x hq)
    (inverse_after_mul d q x hq hd) (mul_after_inverse d q x hq hd)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.UnitResiduePermutation
