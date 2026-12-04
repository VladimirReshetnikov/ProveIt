import IPRADerivations.AnalyticNumberTheory.Zeta.ZetaFiniteContract

/-!
# The error budget of the zeta finite contract (`zeta_functional_equation_ipra`)

Packet: `analytic-number-theory/zeta_functional_equation_ipra`, `finite_contract.md`, "Explicit finite
approximation to J": with

  `T = p + λ(B!) + 4`, `N = p + (B + 1) λ(T) + 4`, `D = 2(B + 2) T^B`, `q = p + λ(TD) + 4`,
  `r = p + λ(T) + 4`,

the four `norm1` errors `2 B! 2^{−2T}`, `4 T^{B+1} 2^{−3(N+1)²}`, `T D 2^{−q}`, `T 2^{−r}` — "Their sum is strictly
less than `2^{−p}`". Each is at most `2^{−p−3}` (cleared: `term · 2^{p+3} ≤ 2^{exponent}`), so the sum is at
most `2^{−p−1} < 2^{−p}`:

* `err_tail` (`t > T`), `err_series` (`n > N`), `err_mesh` (left rectangles), `err_point` (point evaluation);
* `pow_absorb`: `x ≤ 2^L` and `L + c ≤ E` give `x 2^c ≤ 2^E` — the only estimate used, with
  `x ≤ 2^{λ(x)}` (`ZetaFiniteContract.clog_spec`) and `T^{B+1} ≤ 2^{λ(T)(B+1)}`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.ZetaErrorBudget

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `a ≤ b` gives `2^a ≤ 2^b`. -/
theorem pw2_mono {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] le (pw two a) (pw two b) :=
  pw_le_pw_exp (le_succ_self one) h

/-- `x ≤ 2^L` and `L + c ≤ E` give `x 2^c ≤ 2^E`. -/
theorem pow_absorb {x L c E : PTm n} (hx : Γ ⊢[PRAAx] le x (pw two L)) (hE : Γ ⊢[PRAAx] le (L + c) E) :
    Γ ⊢[PRAAx] le (x * pw two c) (pw two E) :=
  le_trans (le_congr (.eqRefl _) (pw_add two L c).eqSymm (mul_le_mul_right (pw two c) hx)) (pw2_mono hE)

/-- Multiplying a power of two by four raises its exponent by two. -/
theorem four_mul_pow_two (a : PTm n) : Γ ⊢[PRAAx] num 4 * pw two a ≐ pw two (succ (succ a)) :=
  (by ipra_ring : Γ ⊢[PRAAx] num 4 * pw two a ≐ (pw two a * two) * two).eqTrans
    ((pw_succ two (succ a)).eqTrans (congrMul (pw_succ two a) (.eqRefl _))).eqSymm

/-- Use the least power of two covering the input for a bounded shift of its exponent. -/
theorem clog_absorb {x p c : PTm n} (h : Γ ⊢[PRAAx] le c (p + num 4)) :
    Γ ⊢[PRAAx] le (x * pw two c) (pw two (p + clog x + num 4)) :=
  pow_absorb (clog_spec x).andE₁ (by ipra_le sl h)


/-- The parameters of the contract. -/
abbrev Tp (p B : PTm n) : PTm n := p + clog (fact B) + num 4
abbrev Np (p B : PTm n) : PTm n := p + succ B * clog (Tp p B) + num 4
abbrev Dp (p B : PTm n) : PTm n := num 2 * (B + num 2) * pw (Tp p B) B
abbrev qp (p B : PTm n) : PTm n := p + clog (Tp p B * Dp p B) + num 4
abbrev rp (p B : PTm n) : PTm n := p + clog (Tp p B) + num 4

/-- The common tail budget for any exponent up to `p + 7`. -/
theorem tail_bound {p c : PTm n} (B : PTm n) (h : Γ ⊢[PRAAx] le c (p + num 7)) :
    Γ ⊢[PRAAx] le (two * fact B * pw two c) (pw two (num 2 * Tp p B)) := by
  have a := pow_absorb (clog_spec (fact B)).andE₁
    (show Γ ⊢[PRAAx] le (clog (fact B) + succ c) (num 2 * Tp p B) by ipra_le sl h + 𝔞 p + 𝔞 (clog (fact B)))
  exact le_congr ((congrMul (.eqRefl _) (pw_succ two c)).eqTrans (by ipra_ring)) (.eqRefl _) a

/-- `t > T`: `2 B! 2^{−2T} ≤ 2^{−p−3}`. -/
theorem err_tail (p B : PTm n) :
    Γ ⊢[PRAAx] le (num 2 * fact B * pw two (p + num 3)) (pw two (num 2 * Tp p B)) :=
  tail_bound B (by ipra_le 4)

/-- `n > N`: `4 T^{B+1} 2^{−3(N+1)²} ≤ 2^{−p−3}`. -/
theorem err_series (p B : PTm n) :
    Γ ⊢[PRAAx] le (num 4 * pw (Tp p B) (succ B) * pw two (p + num 3))
      (pw two (num 3 * (succ (Np p B) * succ (Np p B)))) := by
  have hT := Prf.andE₁ (clog_spec (Γ := Γ) (Tp p B))
  have hTB : Γ ⊢[PRAAx] le (pw (Tp p B) (succ B)) (pw two (clog (Tp p B) * succ B)) :=
    le_congr (.eqRefl _) (AnalyticNumberTheory.RSA.pw_mul two (clog (Tp p B)) (succ B)) (pw_le_pw (succ B) hT)
  let t := succ (Np p B)
  have hE : Γ ⊢[PRAAx] le t (num 3 * (t * t)) :=
    le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left t (Common.one_le_succ _)))
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (by ipra_le 2)))
  have he : Γ ⊢[PRAAx] clog (Tp p B) * succ B + succ (succ (p + num 3)) ≐ t := by
    dsimp only [t]
    ipra_ring
  have a := pow_absorb hTB (le_congr he.eqSymm (.eqRefl _) hE)
  exact le_congr ((congrMul (.eqRefl _) (four_mul_pow_two (p + num 3)).eqSymm).eqTrans (by ipra_ring))
    (.eqRefl _) a

/-- The left-rectangle mesh: `T D 2^{−q} ≤ 2^{−p−3}`. -/
theorem err_mesh (p B : PTm n) :
    Γ ⊢[PRAAx] le (Tp p B * Dp p B * pw two (p + num 3)) (pw two (qp p B)) :=
  clog_absorb (by ipra_le 1)

/-- Point evaluation: `T 2^{−r} ≤ 2^{−p−3}`. -/
theorem err_point (p B : PTm n) : Γ ⊢[PRAAx] le (Tp p B * pw two (p + num 3)) (pw two (rp p B)) :=
  clog_absorb (by ipra_le 1)

end LeanProofs.IPRA.AnalyticNumberTheory.ZetaErrorBudget
