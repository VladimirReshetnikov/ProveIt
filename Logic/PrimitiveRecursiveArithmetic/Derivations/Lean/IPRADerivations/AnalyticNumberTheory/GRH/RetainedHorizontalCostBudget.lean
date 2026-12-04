import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalCostQuadrature

/-! # Integer comparison for the unchanged paired horizontal cost budget -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostBudget

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open StandardArithmetic (holds_le eval_mul eval_add)
open StandardGaussianFiniteFolds (eval_numeral)

variable {n : ℕ}

/-- Compare the sum of the two rounded side costs plus their mesh errors to
the original `7200*d` budget. The same denominator `B` reads the bounds
`dlo/B ≤ d ≤ dhi/B` on the same original logarithmic report charge. -/
def costBudget (Q W G B dlo dhi count total : PTm n) : Fm PTm n :=
  le (num 28*((num 1700*dhi+num 4*B)*Q*W+B*total)+num 49*B*count*G*G*W)
    (num 115200*dlo*Q*W)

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
    7/4*(1700*(u/b)+4)+(7*s)/(4*q*w)+49*m*g^2/(16*q) ≤ 7200*(l/b) := by
  intro q w g b l u m s
  have pq : 0 < q := Nat.cast_pos.mpr hQ
  have pw : 0 < w := Nat.cast_pos.mpr hW
  have pb : 0 < b := Nat.cast_pos.mpr hB
  have h := (holds_le _ _ e).1 budget
  simp only [eval_mul,eval_add,eval_numeral] at h
  have hreal : 28*((1700*u+4*b)*q*w+b*s)+49*b*m*g*g*w ≤ 115200*l*q*w := by
    dsimp only [q,w,g,b,l,u,m,s]
    exact_mod_cast h
  have pos : 0 < 16*b*q*w := by positivity
  apply (mul_le_mul_iff_left₀ pos).1
  calc
    _ = 28*((1700*u+4*b)*q*w+b*s)+49*b*m*g*g*w := by
      field_simp [pq.ne',pw.ne',pb.ne']
      ring
    _ ≤ 115200*l*q*w := hreal
    _ = _ := by
      field_simp [pb.ne']
      ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostBudget
