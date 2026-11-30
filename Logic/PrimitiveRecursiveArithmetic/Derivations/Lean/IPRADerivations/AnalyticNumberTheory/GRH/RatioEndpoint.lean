import IPRADerivations.AnalyticNumberTheory.GRH.TrivialRange

/-!
# GRH in iPRA, step 7: the endpoint without binary floors

The signed bounds of `GRH/SignedEndpoint` compare the floor binary logarithms `b(A_m(2n))` and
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

theorem exp_forward (b P : PTm k) :
    Γ ⊢[PRAAx] succ (succ ((b + b) + P)) ≐ (succ b + succ b) + P := by
  ipra_ring

/-! ## From ratio bounds to bit bounds -/

/-- `2·A₂ ≤ A₁²·2^P` gives `b(A₂) ≤ 2 b(A₁) + P`. -/
theorem bits_forward {A₁ A₂ P : PTm k}
    (h : Γ ⊢[PRAAx] le (num 2 * A₂) ((A₁ * A₁) * pw (num 2) P)) :
    Γ ⊢[PRAAx] le (blog A₂) ((blog A₁ + blog A₁) + P) := by
  refine .orE (zero_or_succ A₂) ?_ ?_
  · exact le_congr (blog_of_zero Prf.hyp0).eqSymm (.eqRefl _) (zero_le _)
  have hA₂ : ((A₂ ≐ succ (pred A₂)) :: Γ) ⊢[PRAAx] A₂ ≐ succ (pred A₂) := Prf.hyp0
  refine .orE (zero_or_succ A₁) ?_ ?_
  · -- `A₁ = 0` forces `2·A₂ ≤ 0`, against `A₂ ≥ 1`.
    have hA₁ : ((A₁ ≐ zero) :: (A₂ ≐ succ (pred A₂)) :: Γ) ⊢[PRAAx] A₁ ≐ zero := Prf.hyp0
    have e : ((A₁ ≐ zero) :: (A₂ ≐ succ (pred A₂)) :: Γ) ⊢[PRAAx]
        (A₁ * A₁) * pw (num 2) P ≐ zero :=
      (congrMul ((congrMul hA₁ hA₁).eqTrans (zero_mul _)) (.eqRefl _)).eqTrans (zero_mul _)
    have hpos : ((A₁ ≐ zero) :: (A₂ ≐ succ (pred A₂)) :: Γ) ⊢[PRAAx] le (succ zero) (num 2 * A₂) := by
      have h2 := hA₂.wk (ψ := A₁ ≐ zero)
      ipra_le 2 * 𝔞 (pred A₂) + 1 with 2 * natEq h2
    exact le_lt_absurd _ (le_congr (.eqRefl _) e h.wk.wk) hpos
  · have hA₁ : ((A₁ ≐ succ (pred A₁)) :: (A₂ ≐ succ (pred A₂)) :: Γ) ⊢[PRAAx] A₁ ≐ succ (pred A₁) :=
      Prf.hyp0
    have hU := blog_le_of_succ (hA₂.wk (ψ := A₁ ≐ succ (pred A₁)))
    have hB := lt_blog_of_succ hA₁
    have hV : ((A₁ ≐ succ (pred A₁)) :: (A₂ ≐ succ (pred A₂)) :: Γ) ⊢[PRAAx]
        le (succ zero) (pw (num 2) P) := pw_one_le le_one_two P
    have hprem := (h.wk (ψ := A₂ ≐ succ (pred A₂))).wk (ψ := A₁ ≐ succ (pred A₁))
    have hmain : ((A₁ ≐ succ (pred A₁)) :: (A₂ ≐ succ (pred A₂)) :: Γ) ⊢[PRAAx]
        le (succ (pw (num 2) (blog A₂) * num 2))
          (pw (num 2) (succ (blog A₁)) * pw (num 2) (succ (blog A₁)) * pw (num 2) P) := by
      ipra_le (2 * 𝔞 A₁ + 2 * sl hB * (𝔞 A₁ + 1) + sl hB ^ 2) * 𝔞 (pw (num 2) P) +
        sl hV + sl hprem + 2 * sl hU
    have eL := pw_succ (Γ := (A₁ ≐ succ (pred A₁)) :: (A₂ ≐ succ (pred A₂)) :: Γ) (num 2) (blog A₂)
    have eR : ((A₁ ≐ succ (pred A₁)) :: (A₂ ≐ succ (pred A₂)) :: Γ) ⊢[PRAAx]
        pw (num 2) (succ (succ ((blog A₁ + blog A₁) + P))) ≐
          pw (num 2) (succ (blog A₁)) * pw (num 2) (succ (blog A₁)) * pw (num 2) P :=
      (congrAp2 powF (exp_forward _ _) (.eqRefl _)).eqTrans
        ((pw_add _ _ _).eqTrans (congrMul (pw_add _ _ _) (.eqRefl _)))
    exact Order.le_of_lt_succ (le_of_pw_two_lt_succ (lt_congr eL.eqSymm eR.eqSymm hmain))

/-- `A₁² ≤ A₂·2^P` gives `2 b(A₁) ≤ b(A₂) + P`. -/
theorem bits_backward {A₁ A₂ P : PTm k}
    (h : Γ ⊢[PRAAx] le (A₁ * A₁) (A₂ * pw (num 2) P)) :
    Γ ⊢[PRAAx] le (blog A₁ + blog A₁) (blog A₂ + P) := by
  refine .orE (zero_or_succ A₁) ?_ ?_
  · have e := blog_of_zero (Γ := (A₁ ≐ zero) :: Γ) Prf.hyp0
    exact le_congr ((congrAdd e e).eqTrans (zero_add zero)).eqSymm (.eqRefl _) (zero_le _)
  have hA₁ : ((A₁ ≐ succ (pred A₁)) :: Γ) ⊢[PRAAx] A₁ ≐ succ (pred A₁) := Prf.hyp0
  refine .orE (zero_or_succ A₂) ?_ ?_
  · -- `A₂ = 0` forces `A₁² ≤ 0`, against `A₁ ≥ 1`.
    have hA₂ : ((A₂ ≐ zero) :: (A₁ ≐ succ (pred A₁)) :: Γ) ⊢[PRAAx] A₂ ≐ zero := Prf.hyp0
    have e : ((A₂ ≐ zero) :: (A₁ ≐ succ (pred A₁)) :: Γ) ⊢[PRAAx] A₂ * pw (num 2) P ≐ zero :=
      (congrMul hA₂ (.eqRefl _)).eqTrans (zero_mul _)
    have hpos : ((A₂ ≐ zero) :: (A₁ ≐ succ (pred A₁)) :: Γ) ⊢[PRAAx] le (succ zero) (A₁ * A₁) := by
      have h1 := hA₁.wk (ψ := A₂ ≐ zero)
      ipra_le 𝔞 (pred A₁) ^ 2 + 2 * 𝔞 (pred A₁) with
        (𝔞 A₁ + 𝔞 (pred A₁) + 1) * natEq h1
    exact le_lt_absurd _ (le_congr (.eqRefl _) e h.wk.wk) hpos
  · have hA₂ : ((A₂ ≐ succ (pred A₂)) :: (A₁ ≐ succ (pred A₁)) :: Γ) ⊢[PRAAx] A₂ ≐ succ (pred A₂) :=
      Prf.hyp0
    have hU := blog_le_of_succ (hA₁.wk (ψ := A₂ ≐ succ (pred A₂)))
    have hB := lt_blog_of_succ hA₂
    have hV : ((A₂ ≐ succ (pred A₂)) :: (A₁ ≐ succ (pred A₁)) :: Γ) ⊢[PRAAx]
        le (succ zero) (pw (num 2) P) := pw_one_le le_one_two P
    have hprem := (h.wk (ψ := A₁ ≐ succ (pred A₁))).wk (ψ := A₂ ≐ succ (pred A₂))
    have hmain : ((A₂ ≐ succ (pred A₂)) :: (A₁ ≐ succ (pred A₁)) :: Γ) ⊢[PRAAx]
        le (succ (pw (num 2) (blog A₁) * pw (num 2) (blog A₁)))
          (pw (num 2) (succ (blog A₂)) * pw (num 2) P) := by
      ipra_le sl hB * 𝔞 (pw (num 2) P) + sl hV + sl hprem +
        sl hU * (𝔞 A₁ + 𝔞 (pw (num 2) (blog A₁)))
    have eL : ((A₂ ≐ succ (pred A₂)) :: (A₁ ≐ succ (pred A₁)) :: Γ) ⊢[PRAAx]
        pw (num 2) (blog A₁ + blog A₁) ≐ pw (num 2) (blog A₁) * pw (num 2) (blog A₁) :=
      pw_add _ _ _
    have eR : ((A₂ ≐ succ (pred A₂)) :: (A₁ ≐ succ (pred A₁)) :: Γ) ⊢[PRAAx]
        pw (num 2) (succ (blog A₂ + P)) ≐ pw (num 2) (succ (blog A₂)) * pw (num 2) P :=
      (congrAp2 powF (succ_add _ _).eqSymm (.eqRefl _)).eqTrans (pw_add _ _ _)
    exact le_of_pw_two_lt_succ (lt_congr eL.eqSymm eR.eqSymm hmain)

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
