import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostQuadrature

/-! # Integer comparison for the unchanged paired horizontal cost budget -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostBudget

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open StandardArithmetic (holds_le eval_mul eval_add)
open StandardGaussianFiniteFolds (eval_numeral)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)

variable {n : ℕ}

/-- The exact integer score of the paired cost comparison. -/
def costScore (Q W G B dhi count total : PTm n) : PTm n :=
  num 28*((num 1700*dhi+num 4*B)*Q*W+B*total)+num 49*B*count*G*G*W

/-- The fixed integer threshold of the original paired cost budget. -/
def costLimit (Q W dlo : PTm n) : PTm n := num 115200*dlo*Q*W

ipra_subst costScore [PTm.subst_num]
ipra_subst costLimit [PTm.subst_num]

def costSyntax (Q W G B dlo dhi count total : PTm n) : BFm n :=
  BFm.le (costScore Q W G B dhi count total) (costLimit Q W dlo)

def costBudget (Q W G B dlo dhi count total : PTm n) : Fm PTm n :=
  formula (costSyntax Q W G B dlo dhi count total)

theorem subst_costSyntax {m : ℕ} (σ : Fin n → PTm m) (Q W G B dlo dhi count total : PTm n) :
    (costSyntax Q W G B dlo dhi count total).subst σ =
      costSyntax (Syn.subst σ Q) (Syn.subst σ W) (Syn.subst σ G) (Syn.subst σ B)
        (Syn.subst σ dlo) (Syn.subst σ dhi) (Syn.subst σ count) (Syn.subst σ total) := by
  simp only [costSyntax, BFm.le, BFm.subst, PTm.subst_monus, subst_costScore, subst_costLimit,
    ConciseIPRA.PTm.subst_zero]

/-- The paired cost comparison is exact at positive denominator values. -/
theorem cost_budget_iff (Q W G B dlo dhi count total : PTm n) (e : Fin n → ℕ)
    (hQ : 0 < termValue Q e) (hW : 0 < termValue W e) (hB : 0 < termValue B e) :
    let q : ℝ := termValue Q e
    let w : ℝ := termValue W e
    let g : ℝ := termValue G e
    let b : ℝ := termValue B e
    let l : ℝ := termValue dlo e
    let u : ℝ := termValue dhi e
    let m : ℝ := termValue count e
    let s : ℝ := termValue total e
    naturalTerms.Holds (costBudget Q W G B dlo dhi count total) e ↔
      7/4*(1700*(u/b)+4)+(7*s)/(4*q*w)+49*m*g^2/(16*q) ≤ 7200*(l/b) := by
  intro q w g b l u m s
  have pq : 0 < q := Nat.cast_pos.mpr hQ
  have pw : 0 < w := Nat.cast_pos.mpr hW
  have pb : 0 < b := Nat.cast_pos.mpr hB
  let p := num 28*((num 1700*dhi+num 4*B)*Q*W+B*total)+num 49*B*count*G*G*W
  let r := num 115200*dlo*Q*W
  have reads : naturalTerms.Holds (costBudget Q W G B dlo dhi count total) e ↔
      (termValue p e : ℝ) ≤ termValue r e :=
    (holds_le p r e).trans (Nat.cast_le (α := ℝ)).symm
  rw [reads]
  simp only [p,r,eval_mul,eval_add,eval_numeral,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  change 28*((1700*u+4*b)*q*w+b*s)+49*b*m*g*g*w ≤ 115200*l*q*w ↔ _
  have lhs : 16*b*q*w*(7/4*(1700*(u/b)+4)+(7*s)/(4*q*w)+49*m*g^2/(16*q)) =
      28*((1700*u+4*b)*q*w+b*s)+49*b*m*g*g*w := by
    field_simp [pq.ne',pw.ne',pb.ne']
    ring
  have rhs : 16*b*q*w*(7200*(l/b)) = 115200*l*q*w := by
    field_simp [pb.ne']
    ring
  rw [← lhs, ← rhs, mul_le_mul_iff_right₀ (by positivity : 0 < 16*b*q*w)]

/-- Soundness of the integer cost comparison. `total` is the sum of the
rounded numerators over both signed rows and `count` is the combined number
of picked occurrences. -/
theorem read_cost_budget (Q W G B dlo dhi count total : PTm n) (e : Fin n → ℕ)
    (hQ : 0 < termValue Q e) (hW : 0 < termValue W e) (hB : 0 < termValue B e)
    (budget : naturalTerms.Holds (costBudget Q W G B dlo dhi count total) e) :
    let q : ℝ := termValue Q e
    let w : ℝ := termValue W e
    let g : ℝ := termValue G e
    let b : ℝ := termValue B e
    let l : ℝ := termValue dlo e
    let u : ℝ := termValue dhi e
    let m : ℝ := termValue count e
    let s : ℝ := termValue total e
    7/4*(1700*(u/b)+4)+(7*s)/(4*q*w)+49*m*g^2/(16*q) ≤ 7200*(l/b) :=
  (cost_budget_iff Q W G B dlo dhi count total e hQ hW hB).mp budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostBudget
