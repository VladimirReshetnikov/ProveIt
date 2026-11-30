import IPRADerivations.AnalyticNumberTheory.GRH.DegreeReduction

/-!
# GRH in iPRA, step 10: the trivial range up to `n ≤ 250000·(m+1)⁶`

`GRH/TrivialRange` settles the signed bounds when `m > n`. The same product bound covers much
more, as in the report's prefilter (`end:prefilters`): with `h = ⌊√n⌋`, the logarithm bound
`(b+1)·m·b·(2n+1)` stays below the price `h·4000(m+1)⁴(1+b)²` as long as `h ≤ 500(m+1)³`, that is
for `n ≤ K(m)²` with `K(m) = 500(m+1)³`. This range contains `m > n`.

* `fwd_poly_wide`, `bwd_poly_wide`: the two polynomial certificates, from `n < (h+1)²`,
  `h ≤ K` and `h ≥ 1` (both checked symbolically before use);
* `wide_forward`, `wide_backward`: the two signed bounds for `n ≤ K(m)²`, under `degreeBound`;
* `grh_of_factor_and_ratio_bounds_wide`: the closed judgment from `factorBound` and the two ratio
  bounds for `n > K(m)²` only, with its classical form.

So the analytic premises are needed only for cutoffs above `250000·(m+1)⁶`.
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

/-- `K(m) = 500(m+1)³`. -/
abbrev wideK (m : PTm k) : PTm k := num 500 * ((m + num 1) * (m + num 1) * (m + num 1))

/-! ## The two polynomial certificates -/

theorem fwd_poly_wide {m n b h : PTm k}
    (hn : Γ ⊢[PRAAx] lt n ((h + succ zero) * (h + succ zero)))
    (hK : Γ ⊢[PRAAx] le h (wideK m)) (hh : Γ ⊢[PRAAx] le (succ zero) h) :
    Γ ⊢[PRAAx] le (((succ b * m) * b) * (num 2 * n + num 1))
      (h * (num 4000 * ((m + num 1) * (m + num 1) * (m + num 1) * (m + num 1)) *
        ((num 1 + b) * (num 1 + b)))) := by
  ipra_le (𝔞 b + 1) ^ 2 *
      (sl hh * (3000 * 𝔞 m ^ 4 + 13000 * 𝔞 m ^ 3 + 21000 * 𝔞 m ^ 2 + 14996 * 𝔞 m + 4000) +
        (3000 * 𝔞 m ^ 4 + 13000 * 𝔞 m ^ 3 + 21000 * 𝔞 m ^ 2 + 14995 * 𝔞 m + 4000) +
        2 * 𝔞 m * 𝔞 h * sl hK + 2 * 𝔞 m * sl hn) +
    (𝔞 b + 1) * 𝔞 m * (2 * 𝔞 n + 1)

theorem bwd_poly_wide {m n b₁ b₂ h : PTm k}
    (hn : Γ ⊢[PRAAx] lt n ((h + succ zero) * (h + succ zero)))
    (hK : Γ ⊢[PRAAx] le h (wideK m)) (hh : Γ ⊢[PRAAx] le (succ zero) h)
    (hb : Γ ⊢[PRAAx] le b₁ b₂) :
    Γ ⊢[PRAAx] le (((succ b₁ * m) * b₁) * (n + num 1) + ((succ b₁ * m) * b₁) * (n + num 1))
      (h * (num 4000 * ((m + num 1) * (m + num 1) * (m + num 1) * (m + num 1)) *
        ((num 1 + b₂) * (num 1 + b₂)))) := by
  ipra_le (𝔞 b₂ + 1) ^ 2 *
      (sl hh * (3000 * 𝔞 m ^ 4 + 13000 * 𝔞 m ^ 3 + 21000 * 𝔞 m ^ 2 + 14996 * 𝔞 m + 4000) +
        (3000 * 𝔞 m ^ 4 + 13000 * 𝔞 m ^ 3 + 21000 * 𝔞 m ^ 2 + 14994 * 𝔞 m + 4000) +
        2 * 𝔞 m * 𝔞 h * sl hK + 2 * 𝔞 m * sl hn) +
    2 * 𝔞 m * (𝔞 n + 1) * ((𝔞 b₁ + 1) + 2 * (𝔞 b₁ + 1) * sl hb + sl hb ^ 2)

/-! ## The signed bounds for `n ≤ K(m)²` -/

theorem root_le_wide {m n : PTm k} (h : Γ ⊢[PRAAx] le n (wideK m * wideK m)) :
    Γ ⊢[PRAAx] le (isqrt n) (wideK m) :=
  Common.le_of_sq_le (le_trans (isqrt_le n) h)

theorem wide_forward (hdeg : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound) (d t : PTm k)
    (hw : Γ ⊢[PRAAx] le (cutoffTm t) (wideK (degreeTm d) * wideK (degreeTm d))) :
    Γ ⊢[PRAAx] le (hiTm d t) ((loTm d t + loTm d t) + isqrt (cutoffTm t) * budgetTm d t) := by
  have hx2 : Γ ⊢[PRAAx] le (succ zero) (num 2 * cutoffTm t) := by ipra_le 2 * 𝔞 t + 199
  have hhi := bits_le hdeg (degreeTm d) (num 2 * cutoffTm t) hx2
  have hpoly := fwd_poly_wide (b := blog (num 2 * cutoffTm t)) (lt_isqrt_succ_sq _)
    (root_le_wide hw) (root_pos t)
  exact le_trans (le_trans hhi (le_congr (.eqRefl _) (price_eq d t).eqSymm hpoly)) (le_add_left _ _)

theorem wide_backward (hdeg : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound) (d t : PTm k)
    (hw : Γ ⊢[PRAAx] le (cutoffTm t) (wideK (degreeTm d) * wideK (degreeTm d))) :
    Γ ⊢[PRAAx] le (loTm d t + loTm d t) (hiTm d t + isqrt (cutoffTm t) * budgetTm d t) := by
  have hlo := bits_le (Γ := Γ) hdeg (degreeTm d) (cutoffTm t) (cutoff_pos t)
  have hb : Γ ⊢[PRAAx] le (blog (cutoffTm t)) (blog (num 2 * cutoffTm t)) :=
    blog_mono (by ipra_le 𝔞 (cutoffTm t))
  have hpoly := bwd_poly_wide (lt_isqrt_succ_sq _) (root_le_wide hw) (root_pos t) hb
  exact le_trans (Common.add_le_add hlo hlo)
    (le_trans (le_congr (.eqRefl _) (price_eq d t).eqSymm hpoly) (le_add_left _ _))

/-! ## The closed judgment with the analytic premises above `250000·(m+1)⁶` -/

/-- `n > K(m)²`: the only range where the analytic estimate is needed. -/
abbrev largeRange : Fm PTm 2 :=
  lt (wideK (degreeTm (Syn.var 1)) * wideK (degreeTm (Syn.var 1))) (cutoffTm (Syn.var 0))

theorem grh_of_degree_bound_wide (hdeg : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⟶ forwardBound)
    (backward : ([] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⟶ backwardBound) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH := by
  apply grh_of_signed_bounds
  · refine .orE (lt_or_le (wideK (degreeTm (Syn.var 1)) * wideK (degreeTm (Syn.var 1)))
      (cutoffTm (Syn.var 0))) ?_ ?_
    · exact .impE forward.wk Prf.hyp0
    · exact wide_forward hdeg _ _ Prf.hyp0
  · refine .orE (lt_or_le (wideK (degreeTm (Syn.var 1)) * wideK (degreeTm (Syn.var 1)))
      (cutoffTm (Syn.var 0))) ?_ ?_
    · exact .impE backward.wk Prf.hyp0
    · exact wide_backward hdeg _ _ Prf.hyp0

/-- The closed judgment from the factor count and the two ratio bounds for `n > K(m)²`. -/
theorem grh_of_factor_and_ratio_bounds_wide (hf : ([] : List (Fm PTm 3)) ⊢[PRAAx] factorBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_degree_bound_wide (degree_of_factor hf)
    (.impI (forward_of_ratio (.impE forward.wk Prf.hyp0)))
    (.impI (backward_of_ratio (.impE backward.wk Prf.hyp0)))

/-- The same from classical-PRA derivations of the three quantifier-free premises. -/
theorem grh_of_classical_factor_and_ratio_bounds_wide
    (hf : ([] : List (Fm PTm 3)) ⊢[CPRAAx] factorBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] largeRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] largeRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_factor_and_ratio_bounds_wide
    (qf_conservative ⟨le_QF _ _, le_QF _ _, le_QF _ _, le_QF _ _⟩ hf)
    (qf_conservative ⟨lt_QF _ _, le_QF _ _⟩ forward) (qf_conservative ⟨lt_QF _ _, le_QF _ _⟩ backward)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
