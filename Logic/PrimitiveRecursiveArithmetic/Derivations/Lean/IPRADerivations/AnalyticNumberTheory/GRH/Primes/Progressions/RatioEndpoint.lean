import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.TrivialRange

/-!
# GRH in iPRA, step 7: the endpoint without binary floors

The signed bounds of `GRH/Certificates/Reports/SignedEndpoint` compare the floor binary logarithms `b(A_m(2n))` and
`2 b(A_m(n))`. An analytic estimate naturally bounds the ratio `A_m(2n) / A_m(n)²` itself. This
module carries the two floors through (obligation E1, "the floor errors through the bit-log"):
the integer inequalities

    ratioForward:   2·A_m(2n)   ≤ A_m(n)² · 2^{hA}
    ratioBackward:  A_m(n)²     ≤ A_m(2n) · 2^{hA}

between the compiled prime products give the two signed bounds (`bits_forward`,
`bits_backward`, `forward_of_ratio`, `backward_of_ratio`). With the trivial range this gives
`grh_of_ratio_bounds`: the closed judgment from the degree bound and the two ratio bounds for
`m ≤ n`. In `ratioForward` the factor `2` absorbs the upper floor `A < 2^{b(A)+1}` of the larger
product; `ratioBackward` needs no factor, as in the addendum's `RawEndpoint`. A zero product needs no
estimate: the case analysis handles it.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage RiemannIPRA
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## The binary logarithm at a positive or a zero argument -/

theorem blog_of_zero {x : PTm k} (h : Γ ⊢[PRAAx] x ≐ zero) : Γ ⊢[PRAAx] blog x ≐ zero :=
  (congrAp1 logCode h).eqTrans blog_zero

theorem blog_le_of_succ {x q : PTm k} (h : Γ ⊢[PRAAx] x ≐ succ q) :
    Γ ⊢[PRAAx] le (pw (num 2) (blog x)) x :=
  le_congr (congrAp2 powF (congrAp1 logCode h).eqSymm (.eqRefl _)) h.eqSymm (blog_le q)

theorem lt_blog_of_succ {x q : PTm k} (h : Γ ⊢[PRAAx] x ≐ succ q) :
    Γ ⊢[PRAAx] lt x (pw (num 2) (succ (blog x))) :=
  lt_congr h.eqSymm (congrAp2 powF (congrSucc (congrAp1 logCode h).eqSymm) (.eqRefl _)) (lt_blog q)

/-- The strict upper bound for the binary logarithm also holds at zero. -/
theorem lt_blog_all (x : PTm k) : Γ ⊢[PRAAx] lt x (pw (num 2) (succ (blog x))) :=
  .orE (zero_or_succ x) (lt_congr Prf.hyp0.eqSymm (.eqRefl _) (pw_one_le le_one_two _))
    (lt_blog_of_succ Prf.hyp0)

theorem exp_forward (b P : PTm k) :
    Γ ⊢[PRAAx] succ (succ ((b + b) + P)) ≐ (succ b + succ b) + P := by
  ipra_ring

/-! ## From ratio bounds to bit bounds -/

private theorem dyadic_product_le {L R a b P : PTm k}
    (hL : Γ ⊢[PRAAx] le (pw (num 2) a) L)
    (h : Γ ⊢[PRAAx] le L (R * pw (num 2) P))
    (hR : Γ ⊢[PRAAx] lt R (pw (num 2) (succ b))) :
    Γ ⊢[PRAAx] le a (b + P) := by
  have hlt := lt_of_le_of_lt (le_trans hL h)
    (Order.mul_lt_mul_right (pw_one_le le_one_two P) hR)
  have e := (congrAp2 powF (succ_add (Γ := Γ) b P).eqSymm (.eqRefl (num 2))).eqTrans (pw_add _ _ _)
  exact le_of_pw_two_lt_succ (lt_congr (.eqRefl _) e.eqSymm hlt)

/-- `2·A₂ ≤ A₁²·2^P` gives `b(A₂) ≤ 2 b(A₁) + P`. -/
theorem bits_forward {A₁ A₂ P : PTm k}
    (h : Γ ⊢[PRAAx] le (num 2 * A₂) ((A₁ * A₁) * pw (num 2) P)) :
    Γ ⊢[PRAAx] le (blog A₂) ((blog A₁ + blog A₁) + P) := by
  refine .orE (zero_or_succ A₂) (Common.le_of_eq_zero (blog_of_zero Prf.hyp0)) ?_
  let Δ : List (Fm PTm k) := (A₂ ≐ succ (pred A₂)) :: Γ
  have hA₂ : Δ ⊢[PRAAx] A₂ ≐ succ (pred A₂) := Prf.hyp0
  have eL := (pw_succ (Γ := Δ) (num 2) (blog A₂)).eqTrans (mul_comm _ _)
  have hL := le_congr eL.eqSymm (.eqRefl _) (mul_le_mul_left (num 2) (blog_le_of_succ hA₂))
  have eR : Δ ⊢[PRAAx] succ (succ (blog A₁ + blog A₁)) ≐ succ (blog A₁) + succ (blog A₁) := by
    ipra_ring
  have hR := lt_congr (.eqRefl _)
    ((congrAp2 powF eR (.eqRefl (num 2))).eqTrans (pw_add _ _ _)).eqSymm
    (Common.sq_lt_sq (lt_blog_all A₁))
  exact Order.le_of_lt_succ (le_congr (.eqRefl _) (succ_add _ _) (dyadic_product_le hL h.wk hR))

/-- `A₁² ≤ A₂·2^P` gives `2 b(A₁) ≤ b(A₂) + P`. -/
theorem bits_backward {A₁ A₂ P : PTm k}
    (h : Γ ⊢[PRAAx] le (A₁ * A₁) (A₂ * pw (num 2) P)) :
    Γ ⊢[PRAAx] le (blog A₁ + blog A₁) (blog A₂ + P) := by
  refine .orE (zero_or_succ A₁) ?_ ?_
  · have e := blog_of_zero (Γ := (A₁ ≐ zero) :: Γ) Prf.hyp0
    exact Common.le_of_eq_zero ((congrAdd e e).eqTrans (zero_add zero))
  let Δ : List (Fm PTm k) := (A₁ ≐ succ (pred A₁)) :: Γ
  have hA₁ : Δ ⊢[PRAAx] A₁ ≐ succ (pred A₁) := Prf.hyp0
  have hU := blog_le_of_succ hA₁
  have hL := le_congr (pw_add _ _ _).eqSymm (.eqRefl _) (Common.mul_le_mul hU hU)
  exact dyadic_product_le hL h.wk (lt_blog_all A₂)

/-! ## The literal products under the two binders -/

/-- `A_m(X)` with `m = d₀ + 1` and `(H, u, v) = (0, 0, 1)`. -/
abbrev prodAt (X : PTm 2) : PTm 2 :=
  app primeProduct (five (degreeTm (Syn.var 1)) zero zero (succ zero) X)
/-- `A_m(n)`. -/
abbrev prodLo : PTm 2 := prodAt (cutoffTm (Syn.var 0))
/-- `A_m(2n)`. -/
abbrev prodHi : PTm 2 := prodAt (num 2 * cutoffTm (Syn.var 0))

/-- `2·A_m(2n) ≤ A_m(n)²·2^{hA}`. -/
abbrev ratioForward : Fm PTm 2 := le (num 2 * prodHi) ((prodLo * prodLo) * pw (num 2) priceAt)
/-- `A_m(n)² ≤ A_m(2n)·2^{hA}`. -/
abbrev ratioBackward : Fm PTm 2 := le (prodLo * prodLo) (prodHi * pw (num 2) priceAt)

theorem forward_of_ratio {Δ : List (Fm PTm 2)} (h : Δ ⊢[PRAAx] ratioForward) :
    Δ ⊢[PRAAx] forwardBound :=
  le_congr (readLogProduct _ _).eqSymm
    (congrAdd (congrAdd (readLogProduct _ _) (readLogProduct _ _)) (.eqRefl _)).eqSymm
    (bits_forward h)

theorem backward_of_ratio {Δ : List (Fm PTm 2)} (h : Δ ⊢[PRAAx] ratioBackward) :
    Δ ⊢[PRAAx] backwardBound :=
  le_congr (congrAdd (readLogProduct _ _) (readLogProduct _ _)).eqSymm
    (congrAdd (readLogProduct _ _) (.eqRefl _)).eqSymm
    (bits_backward h)

/-- The closed judgment from the two ratio bounds at every `(d₀, t)`. -/
theorem grh_of_ratio_bounds (forward : ([] : List (Fm PTm 2)) ⊢[PRAAx] ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[PRAAx] ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_signed_bounds (forward_of_ratio forward) (backward_of_ratio backward)

/-- The closed judgment from the degree bound and the two ratio bounds for `m ≤ n` only. -/
theorem grh_of_degree_and_ratio_bounds (hdeg : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[PRAAx] smallRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[PRAAx] smallRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_degree_bound hdeg (.impI (forward_of_ratio (.impE forward.wk Prf.hyp0)))
    (.impI (backward_of_ratio (.impE backward.wk Prf.hyp0)))

/-- The same from classical-PRA derivations of the three quantifier-free premises. -/
theorem grh_of_classical_degree_and_ratio_bounds
    (hdeg : ([] : List (Fm PTm 3)) ⊢[CPRAAx] degreeBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] smallRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] smallRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_degree_and_ratio_bounds (qf_conservative ⟨le_QF _ _, le_QF _ _⟩ hdeg)
    (qf_conservative ⟨le_QF _ _, le_QF _ _⟩ forward) (qf_conservative ⟨le_QF _ _, le_QF _ _⟩ backward)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
