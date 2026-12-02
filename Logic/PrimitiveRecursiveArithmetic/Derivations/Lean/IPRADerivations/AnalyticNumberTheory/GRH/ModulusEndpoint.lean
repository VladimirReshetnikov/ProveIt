import IPRADerivations.AnalyticNumberTheory.GRH.ProgressionEndpoint
import IPRADerivations.AnalyticNumberTheory.GcdPhiSum

/-!
# GRH in iPRA, step 52: GRH from one dyadic bound per modulus `r ∣ m`

`GRH/ProgressionEndpoint.grh_of_progression_bounds` derives the closed judgment from two bounds on
`F_m(y) = Π_{r ∣ m} P(y; r)^{φ(r)}` (`m = d₀ + 1`, `n = t + 100`, `n > K(m)²`), where `P(y; r)` is the
product of the primes `p ≤ y` with `p ≡ 1 (mod r)`. This module splits them into one premise per
modulus. With `h = ⌊√n⌋`, `b = b(2n)` and the per-modulus budget

    B = 1000 · h · (m+1)³ · (1 + b)²         (`modBudget`, so that `m·B ≤ hA/4`),

the premises are, for every `r ∣ m` (`r` is variable 0, `(d₀, t)` are variables 2, 1):

    modForward:    P(2n; r)     ≤ P(n; r)² · 2^B
    modBackward:   P(n; r)²     ≤ P(2n; r) · 2^B,

that is, `|log P(2n; r) − 2 log P(n; r)| ≤ B log 2`: the dyadic form of
`θ(2y; r, 1) − 2θ(y; r, 1) = O(√y log² y)`, which GRH for the characters modulo `r` gives.

1. `sum_phi_div`: `Σ_{r ≤ m} [r ∣ m] φ(r) = m` (`SumPhi.sum_phi_at`).
2. `prod_le_prod_pw`: if `f(r) ≤ g(r) · C^{e(r)}` below `N`, then `Π f ≤ (Π g) · C^{Σ e}`. With
   `pow_div_le` (raising `X ≤ Y·C` to the exponent `[r ∣ m] φ(r)`, trivially true when `r ∤ m`) and
   `ppB_pow` (the factor of `F_m` is `P(y; r)^{[r ∣ m] φ(r)}`) this gives
   `F_m(2n) ≤ F_m(n)² · 2^{B·m}` and `F_m(n)² ≤ F_m(2n) · 2^{B·m}`.
3. The higher-power error `E_m(y) = ((y^m)^{b(y)})^{⌊√y⌋+1}` is at most `2^{(b(y)+1)·m·b(y)·(⌊√y⌋+1)}`
   (`err_le_pw`), and `⌊√(2n)⌋ ≤ 2h + 1` (`root_double_le`). The exponents fit into the price
   `hA = h · 4000(m+1)⁴(1+b)²` by the polynomial certificates `fwd_mod_poly`, `bwd_mod_poly`, which use
   only `h ≥ 1`: `m·B` takes a quarter of it and the error terms are of lower order.
4. `prog_forward_of_mod`, `prog_backward_of_mod`, and the endpoint `grh_of_modulus_bounds` with its
   classical form `grh_of_classical_modulus_bounds`.

The two per-modulus premises `modForward` and `modBackward` remain open: they are the analytic content
(an explicit Chebyshev-type estimate for primes `≡ 1 (mod r)` with square-root error).
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open PacketLanguage RiemannIPRA
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.SumPhi (dpB inst2_dp sum_phi_at)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Target 1: the totient sum over the divisors -/

/-- `Σ_{r ≤ m} [r ∣ m] φ(r) = m` for `m ≥ 1`. -/
theorem sum_phi_div (m : PTm k) (hm : Γ ⊢[PRAAx] le (succ zero) m) :
    Γ ⊢[PRAAx] ap2 (sumF dpB) (succ m) m ≐ m :=
  sum_phi_at (Common.pos_of_one_le hm)

/-! ## Target 2: products of per-index bounds -/

/-- If `f(i, x) ≤ g(i, y) · C^{e(i, w)}` for `i < N`, then `Π_{i<N} f ≤ (Π_{i<N} g) · C^{Σ_{i<N} e}`. -/
theorem prod_le_prod_pw (f g e : PTm 2) (x y w C N : PTm k)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x))
        (inst2 g (var 0) (Syn.shift y) * pw (Syn.shift C) (inst2 e (var 0) (Syn.shift w))))) :
    Γ ⊢[PRAAx] le (ap2 (prodF f) N x) (ap2 (prodF g) N y * pw C (ap2 (sumF e) N w)) := by
  let P : Fm PTm (k + 1) :=
    le (ap2 (prodF f) (var 0) (Syn.shift x))
      (ap2 (prodF g) (var 0) (Syn.shift y) * pw (Syn.shift C) (ap2 (sumF e) (var 0) (Syn.shift w)))
  have hP : P.QF := le_QF _ _
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, pw, subst_le, PTm.subst_mul, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have e1 : Γ ⊢[PRAAx] ap2 (prodF g) zero y * pw C (ap2 (sumF e) zero w) ≐ succ zero :=
      (congrMul (prod_zero g y) ((congrAp2 powF (sum_zero e w) (.eqRefl C)).eqTrans (pw_zero C))).eqTrans
        (one_mul _)
    exact le_congr (prod_zero f x).eqSymm e1.eqSymm (le_refl _)
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift N) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, pw, subst_le, PTm.subst_mul, subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Θ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
    have ih : Θ ⊢[PRAAx] le (ap2 (prodF f) (var 0) (Syn.shift x))
        (ap2 (prodF g) (var 0) (Syn.shift y) * pw (Syn.shift C) (ap2 (sumF e) (var 0) (Syn.shift w))) :=
      Prf.hyp1
    have hb : Θ ⊢[PRAAx] le (inst2 f (var 0) (Syn.shift x))
        (inst2 g (var 0) (Syn.shift y) * pw (Syn.shift C) (inst2 e (var 0) (Syn.shift w))) :=
      .impE h.allOpen.wk.wk Prf.hyp0
    have eF : Θ ⊢[PRAAx] ap2 (prodF f) (succ (var 0)) (Syn.shift x) ≐
        ap2 (prodF f) (var 0) (Syn.shift x) * inst2 f (var 0) (Syn.shift x) :=
      prod_succ_inst f (var 0) (Syn.shift x)
    have eG : Θ ⊢[PRAAx] ap2 (prodF g) (succ (var 0)) (Syn.shift y) ≐
        ap2 (prodF g) (var 0) (Syn.shift y) * inst2 g (var 0) (Syn.shift y) :=
      prod_succ_inst g (var 0) (Syn.shift y)
    have eS : Θ ⊢[PRAAx] pw (Syn.shift C) (ap2 (sumF e) (succ (var 0)) (Syn.shift w)) ≐
        pw (Syn.shift C) (ap2 (sumF e) (var 0) (Syn.shift w)) * pw (Syn.shift C) (inst2 e (var 0) (Syn.shift w)) :=
      (congrAp2 powF (sum_succ' e (var 0) (Syn.shift w)) (.eqRefl (Syn.shift C))).eqTrans
        (pw_add (Syn.shift C) (ap2 (sumF e) (var 0) (Syn.shift w)) (inst2 e (var 0) (Syn.shift w)))
    have eM : Θ ⊢[PRAAx]
        (ap2 (prodF g) (var 0) (Syn.shift y) * pw (Syn.shift C) (ap2 (sumF e) (var 0) (Syn.shift w))) *
            (inst2 g (var 0) (Syn.shift y) * pw (Syn.shift C) (inst2 e (var 0) (Syn.shift w))) ≐
          ap2 (prodF g) (var 0) (Syn.shift y) * inst2 g (var 0) (Syn.shift y) *
            (pw (Syn.shift C) (ap2 (sumF e) (var 0) (Syn.shift w)) *
              pw (Syn.shift C) (inst2 e (var 0) (Syn.shift w))) :=
      mul_mul_swap_mid _ _ _ _
    have eR : Θ ⊢[PRAAx]
        (ap2 (prodF g) (var 0) (Syn.shift y) * pw (Syn.shift C) (ap2 (sumF e) (var 0) (Syn.shift w))) *
            (inst2 g (var 0) (Syn.shift y) * pw (Syn.shift C) (inst2 e (var 0) (Syn.shift w))) ≐
          ap2 (prodF g) (succ (var 0)) (Syn.shift y) *
            pw (Syn.shift C) (ap2 (sumF e) (succ (var 0)) (Syn.shift w)) :=
      eM.eqTrans (congrMul eG.eqSymm eS.eqSymm)
    exact le_congr eF.eqSymm eR (Common.mul_le_mul ih hb)
  have hres := qfIndUpTo (P := P) N hP base step
  simp only [P, pw, subst_le, PTm.subst_mul, subst_ap2, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at hres
  exact hres

/-- `r ∣ m → X ≤ Y·C` gives `X^e ≤ Y^e · C^e` for `e = [r ∣ m] φ(r)` (for `r ∤ m` both sides are `1`). -/
theorem pow_div_le {m r X Y C : PTm k} (h : Γ ⊢[PRAAx] dvd r m ⟶ le X (Y * C)) :
    Γ ⊢[PRAAx] le (pw X (eqb (rem m r) zero * phi r))
      (pw Y (eqb (rem m r) zero * phi r) * pw C (eqb (rem m r) zero * phi r)) := by
  refine .orE (eq_or_ne (rem m r) zero) ?_ ?_
  · have hd : ((rem m r ≐ zero) :: Γ) ⊢[PRAAx] rem m r ≐ zero := Prf.hyp0
    have hXY : ((rem m r ≐ zero) :: Γ) ⊢[PRAAx] le X (Y * C) := .impE h.wk hd
    exact le_congr (.eqRefl _) (pw_mul_bases Y C _) (pw_le_pw _ hXY)
  · have hne : (neg (rem m r ≐ zero) :: Γ) ⊢[PRAAx] neg (rem m r ≐ zero) := Prf.hyp0
    have he : (neg (rem m r ≐ zero) :: Γ) ⊢[PRAAx] eqb (rem m r) zero * phi r ≐ zero :=
      mul_eq_zero_of_left (eqb_of_ne hne)
    have e1 : (neg (rem m r ≐ zero) :: Γ) ⊢[PRAAx] pw X (eqb (rem m r) zero * phi r) ≐ succ zero :=
      (congrAp2 powF he (.eqRefl X)).eqTrans (pw_zero X)
    have e2 : (neg (rem m r ≐ zero) :: Γ) ⊢[PRAAx]
        pw Y (eqb (rem m r) zero * phi r) * pw C (eqb (rem m r) zero * phi r) ≐ succ zero :=
      (congrMul ((congrAp2 powF he (.eqRefl Y)).eqTrans (pw_zero Y))
        ((congrAp2 powF he (.eqRefl C)).eqTrans (pw_zero C))).eqTrans (one_mul _)
    exact le_congr e1.eqSymm e2.eqSymm (le_refl _)

/-- The factor of `F_m(x)` at `r` is `P(x; r)^{[r ∣ m] φ(r)}`. -/
theorem ppB_pow (r m x : PTm k) :
    Γ ⊢[PRAAx] inst2 ppB r (pairT m x) ≐ pw (apProd x r) (eqb (rem m r) zero * phi r) :=
  (layer_col r m x).eqSymm.eqTrans ((colProdB_at layerT r (succ x) m).eqTrans (col_pow (succ x) r m))

/-! ## Small facts -/

theorem pw_three_eq (a : PTm k) : Γ ⊢[PRAAx] pw a (num 3) ≐ a * a * a := by
  have e0 : Γ ⊢[PRAAx] pw a (num 0) ≐ succ zero := pw_zero a
  have e1 : Γ ⊢[PRAAx] pw a (num 1) ≐ pw a (num 0) * a := pw_succ a (num 0)
  have e2 : Γ ⊢[PRAAx] pw a (num 2) ≐ pw a (num 1) * a := pw_succ a (num 1)
  have e3 : Γ ⊢[PRAAx] pw a (num 3) ≐ pw a (num 2) * a := pw_succ a (num 2)
  ipra_lc natEq e3 + 𝔞 a * natEq e2 + 𝔞 a ^ 2 * natEq e1 + 𝔞 a ^ 3 * natEq e0

theorem shift_pw_num (a : ℕ) (B : PTm k) : Syn.shift (pw (num a) B) = pw (num a) (Syn.shift B) := by
  simp only [Syn.shift, pw, subst_ap2, PTm.subst_num]

theorem rearr_two (c L A B : PTm k) : Γ ⊢[PRAAx] c * (L * A) * B ≐ L * (A * B * c) := by
  ipra_ring

/-- For `x ≥ 1`: `((x^m)^{b(x)})^{⌊√x⌋+1} ≤ 2^{(b(x)+1)·m·b(x)·(⌊√x⌋+1)}`. -/
theorem err_le_pw (x m : PTm k) (hx : Γ ⊢[PRAAx] le (succ zero) x) :
    Γ ⊢[PRAAx] le (pw (pw (pw x m) (blog x)) (succ (isqrt x)))
      (pw (num 2) (succ (blog x) * m * blog x * succ (isqrt x))) := by
  have hXb := le_pw_blog hx
  have h1 : Γ ⊢[PRAAx] le (pw x m) (pw (num 2) (succ (blog x) * m)) :=
    le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw m hXb)
  have h2 : Γ ⊢[PRAAx] le (pw (pw x m) (blog x)) (pw (num 2) (succ (blog x) * m * blog x)) :=
    le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw _ h1)
  exact le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw _ h2)

/-- `⌊√(2x)⌋ ≤ 2⌊√x⌋ + 1`. -/
theorem root_double_le (x : PTm k) : Γ ⊢[PRAAx] le (isqrt (num 2 * x)) (num 2 * isqrt x + num 1) := by
  have h1 : Γ ⊢[PRAAx] le (isqrt (num 2 * x) * isqrt (num 2 * x)) (num 2 * x) := isqrt_le _
  have h2 : Γ ⊢[PRAAx] lt x ((isqrt x + succ zero) * (isqrt x + succ zero)) := lt_isqrt_succ_sq x
  have h3 : Γ ⊢[PRAAx] le (isqrt (num 2 * x) * isqrt (num 2 * x))
      ((num 2 * isqrt x + num 1) * (num 2 * isqrt x + num 1)) := by
    ipra_le sl h1 + 2 * sl h2 + 2 * 𝔞 (isqrt x) ^ 2 + 1
  exact Common.le_of_sq_le h3

/-! ## The two polynomial certificates -/

/-- `1 + B·m + (b+1)·m·b·(s+1) ≤ q·4000(m+1)⁴(1+b)²` for `B = 1000 q (m+1)³ (1+b)²`, `q ≥ 1`, `s ≤ 2q + 1`. -/
theorem fwd_mod_poly {m q b s : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hs : Γ ⊢[PRAAx] le s (num 2 * q + num 1)) :
    Γ ⊢[PRAAx] le
      (succ (num 1000 * q * ((m + num 1) * (m + num 1) * (m + num 1)) * ((num 1 + b) * (num 1 + b)) * m +
        succ b * m * b * succ s))
      (q * (num 4000 * ((m + num 1) * (m + num 1) * (m + num 1) * (m + num 1)) *
        ((num 1 + b) * (num 1 + b)))) := by
  ipra_le (3000 * 𝔞 m ^ 4 + 13000 * 𝔞 m ^ 3 + 21000 * 𝔞 m ^ 2 + 14996 * 𝔞 m + 4000) * 𝔞 b * (𝔞 b + 1) +
      (3000 * 𝔞 m ^ 4 + 13000 * 𝔞 m ^ 3 + 21000 * 𝔞 m ^ 2 + 15000 * 𝔞 m + 4000) * 𝔞 b +
      (3000 * 𝔞 m ^ 4 + 13000 * 𝔞 m ^ 3 + 21000 * 𝔞 m ^ 2 + 15000 * 𝔞 m + 3999) +
      sl hq * ((3000 * 𝔞 m ^ 4 + 13000 * 𝔞 m ^ 3 + 21000 * 𝔞 m ^ 2 + 14998 * 𝔞 m + 4000) * 𝔞 b * (𝔞 b + 1) +
        (3000 * 𝔞 m ^ 4 + 13000 * 𝔞 m ^ 3 + 21000 * 𝔞 m ^ 2 + 15000 * 𝔞 m + 4000) * (𝔞 b + 1)) +
      sl hs * (𝔞 b + 1) * 𝔞 m * 𝔞 b

/-- `B·m + 2·(b₁+1)·m·b₁·(q+1) ≤ q·4000(m+1)⁴(1+b)²` for `B = 1000 q (m+1)³ (1+b)²`, `q ≥ 1`, `b₁ ≤ b`. -/
theorem bwd_mod_poly {m q b₁ b : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) (hb : Γ ⊢[PRAAx] le b₁ b) :
    Γ ⊢[PRAAx] le
      (num 1000 * q * ((m + num 1) * (m + num 1) * (m + num 1)) * ((num 1 + b) * (num 1 + b)) * m +
        (succ b₁ * m * b₁ * succ q + succ b₁ * m * b₁ * succ q))
      (q * (num 4000 * ((m + num 1) * (m + num 1) * (m + num 1) * (m + num 1)) *
        ((num 1 + b) * (num 1 + b)))) := by
  ipra_le (3000 * 𝔞 m ^ 4 + 13000 * 𝔞 m ^ 3 + 21000 * 𝔞 m ^ 2 + 14996 * 𝔞 m + 4000) * 𝔞 b₁ * (𝔞 b₁ + 1) +
      (3000 * 𝔞 m ^ 4 + 13000 * 𝔞 m ^ 3 + 21000 * 𝔞 m ^ 2 + 15000 * 𝔞 m + 4000) * (𝔞 b₁ + 1) +
      sl hq * ((3000 * 𝔞 m ^ 4 + 13000 * 𝔞 m ^ 3 + 21000 * 𝔞 m ^ 2 + 14998 * 𝔞 m + 4000) * 𝔞 b₁ * (𝔞 b₁ + 1) +
        (3000 * 𝔞 m ^ 4 + 13000 * 𝔞 m ^ 3 + 21000 * 𝔞 m ^ 2 + 15000 * 𝔞 m + 4000) * (𝔞 b₁ + 1)) +
      (sl hq + 1) * (3000 * 𝔞 m ^ 4 + 13000 * 𝔞 m ^ 3 + 21000 * 𝔞 m ^ 2 + 15000 * 𝔞 m + 4000) *
        (2 * (𝔞 b₁ + 1) * sl hb + sl hb ^ 2)

/-! ## The per-modulus budget and premises -/

/-- `m = d₀ + 1`. -/
abbrev mAt : PTm 2 := degreeTm (Syn.var 1)
/-- `n = t + 100`. -/
abbrev nLo : PTm 2 := cutoffTm (Syn.var 0)
/-- `2n`. -/
abbrev nHi : PTm 2 := num 2 * cutoffTm (Syn.var 0)

/-- The per-modulus budget `B = 1000·⌊√n⌋·(m+1)³·(1 + b(2n))²`. -/
abbrev modBudget : PTm 2 :=
  num 1000 * rootAt * pw (degreeTm (Syn.var 1) + num 1) (num 3) *
    pw (num 1 + blog (num 2 * cutoffTm (Syn.var 0))) (num 2)

/-- `[r ∣ m] φ(r)` with `r = var 0` and `m` shifted. -/
abbrev expoAt : PTm 3 := eqb (rem (Syn.shift mAt) (var 0)) zero * phi (var 0)
/-- `P(n; r)` with `r = var 0`. -/
abbrev pLo3 : PTm 3 := apProd (Syn.shift nLo) (var 0)
/-- `P(2n; r)` with `r = var 0`. -/
abbrev pHi3 : PTm 3 := apProd (Syn.shift nHi) (var 0)
/-- `2^B`, shifted. -/
abbrev cst3 : PTm 3 := pw (num 2) (Syn.shift modBudget)

/-- Forward premise: for `n > K(m)²` and `r ∣ m`, `P(2n; r) ≤ P(n; r)² · 2^B`. Variables: `0 = r`, `1 = t`, `2 = d₀`. -/
abbrev modForward : Fm PTm 3 :=
  lt (Syn.shift (wideK mAt * wideK mAt)) (Syn.shift nLo) ⟶
    (dvd (var 0) (Syn.shift mAt) ⟶ le pHi3 ((pLo3 * pLo3) * cst3))

/-- Backward premise: for `n > K(m)²` and `r ∣ m`, `P(n; r)² ≤ P(2n; r) · 2^B`. -/
abbrev modBackward : Fm PTm 3 :=
  lt (Syn.shift (wideK mAt * wideK mAt)) (Syn.shift nLo) ⟶
    (dvd (var 0) (Syn.shift mAt) ⟶ le (pLo3 * pLo3) (pHi3 * cst3))

/-! ## The per-index bounds -/

theorem fwd_pointwise {Δ : List (Fm PTm 2)} (fwd : ([] : List (Fm PTm 3)) ⊢[PRAAx] modForward)
    (hL : Δ ⊢[PRAAx] largeRange) :
    Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ mAt)) ⟶
      le (inst2 ppB (var 0) (Syn.shift (pairT mAt nHi)))
        (inst2 (ppB * ppB) (var 0) (Syn.shift (pairT mAt nLo)) *
          pw (Syn.shift (pw (num 2) modBudget)) (inst2 dpB (var 0) (Syn.shift mAt)))) := by
  refine .allI (.impI ?_)
  rw [shift_pairT mAt nHi, shift_pairT mAt nLo, inst2_dp (var 0) (Syn.shift mAt),
    inst2_prodMul ppB ppB (var 0) (pairT (Syn.shift mAt) (Syn.shift nLo)), shift_pw_num 2 modBudget]
  have hR : (lt (var 0) (Syn.shift (succ mAt)) :: Δ.map Fm.shift) ⊢[PRAAx]
      lt (Syn.shift (wideK mAt * wideK mAt)) (Syn.shift nLo) := (Order.shift_lt hL).wk
  have hP : (lt (var 0) (Syn.shift (succ mAt)) :: Δ.map Fm.shift) ⊢[PRAAx]
      dvd (var 0) (Syn.shift mAt) ⟶ le pHi3 ((pLo3 * pLo3) * cst3) := .impE (Prf.ofNil fwd) hR
  have h1 : (lt (var 0) (Syn.shift (succ mAt)) :: Δ.map Fm.shift) ⊢[PRAAx]
      le (pw pHi3 expoAt) (pw (pLo3 * pLo3) expoAt * pw cst3 expoAt) := pow_div_le hP
  have eHi : (lt (var 0) (Syn.shift (succ mAt)) :: Δ.map Fm.shift) ⊢[PRAAx]
      inst2 ppB (var 0) (pairT (Syn.shift mAt) (Syn.shift nHi)) ≐ pw pHi3 expoAt :=
    ppB_pow (var 0) (Syn.shift mAt) (Syn.shift nHi)
  have eLo : (lt (var 0) (Syn.shift (succ mAt)) :: Δ.map Fm.shift) ⊢[PRAAx]
      inst2 ppB (var 0) (pairT (Syn.shift mAt) (Syn.shift nLo)) ≐ pw pLo3 expoAt :=
    ppB_pow (var 0) (Syn.shift mAt) (Syn.shift nLo)
  have eR : (lt (var 0) (Syn.shift (succ mAt)) :: Δ.map Fm.shift) ⊢[PRAAx]
      pw (pLo3 * pLo3) expoAt * pw cst3 expoAt ≐
        inst2 ppB (var 0) (pairT (Syn.shift mAt) (Syn.shift nLo)) *
          inst2 ppB (var 0) (pairT (Syn.shift mAt) (Syn.shift nLo)) * pw cst3 expoAt :=
    congrMul ((pw_mul_bases pLo3 pLo3 expoAt).eqTrans (congrMul eLo.eqSymm eLo.eqSymm)) (.eqRefl _)
  exact le_congr eHi.eqSymm eR h1

theorem bwd_pointwise {Δ : List (Fm PTm 2)} (bwd : ([] : List (Fm PTm 3)) ⊢[PRAAx] modBackward)
    (hL : Δ ⊢[PRAAx] largeRange) :
    Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ mAt)) ⟶
      le (inst2 (ppB * ppB) (var 0) (Syn.shift (pairT mAt nLo)))
        (inst2 ppB (var 0) (Syn.shift (pairT mAt nHi)) *
          pw (Syn.shift (pw (num 2) modBudget)) (inst2 dpB (var 0) (Syn.shift mAt)))) := by
  refine .allI (.impI ?_)
  rw [shift_pairT mAt nLo, shift_pairT mAt nHi, inst2_dp (var 0) (Syn.shift mAt),
    inst2_prodMul ppB ppB (var 0) (pairT (Syn.shift mAt) (Syn.shift nLo)), shift_pw_num 2 modBudget]
  have hR : (lt (var 0) (Syn.shift (succ mAt)) :: Δ.map Fm.shift) ⊢[PRAAx]
      lt (Syn.shift (wideK mAt * wideK mAt)) (Syn.shift nLo) := (Order.shift_lt hL).wk
  have hP : (lt (var 0) (Syn.shift (succ mAt)) :: Δ.map Fm.shift) ⊢[PRAAx]
      dvd (var 0) (Syn.shift mAt) ⟶ le (pLo3 * pLo3) (pHi3 * cst3) := .impE (Prf.ofNil bwd) hR
  have h1 : (lt (var 0) (Syn.shift (succ mAt)) :: Δ.map Fm.shift) ⊢[PRAAx]
      le (pw (pLo3 * pLo3) expoAt) (pw pHi3 expoAt * pw cst3 expoAt) := pow_div_le hP
  have eHi : (lt (var 0) (Syn.shift (succ mAt)) :: Δ.map Fm.shift) ⊢[PRAAx]
      inst2 ppB (var 0) (pairT (Syn.shift mAt) (Syn.shift nHi)) ≐ pw pHi3 expoAt :=
    ppB_pow (var 0) (Syn.shift mAt) (Syn.shift nHi)
  have eLo : (lt (var 0) (Syn.shift (succ mAt)) :: Δ.map Fm.shift) ⊢[PRAAx]
      inst2 ppB (var 0) (pairT (Syn.shift mAt) (Syn.shift nLo)) ≐ pw pLo3 expoAt :=
    ppB_pow (var 0) (Syn.shift mAt) (Syn.shift nLo)
  have eL : (lt (var 0) (Syn.shift (succ mAt)) :: Δ.map Fm.shift) ⊢[PRAAx]
      inst2 ppB (var 0) (pairT (Syn.shift mAt) (Syn.shift nLo)) *
          inst2 ppB (var 0) (pairT (Syn.shift mAt) (Syn.shift nLo)) ≐ pw (pLo3 * pLo3) expoAt :=
    (congrMul eLo eLo).eqTrans (pw_mul_bases pLo3 pLo3 expoAt).eqSymm
  have eR : (lt (var 0) (Syn.shift (succ mAt)) :: Δ.map Fm.shift) ⊢[PRAAx]
      pw pHi3 expoAt * pw cst3 expoAt ≐
        inst2 ppB (var 0) (pairT (Syn.shift mAt) (Syn.shift nHi)) * pw cst3 expoAt :=
    congrMul eHi.eqSymm (.eqRefl _)
  exact le_congr eL.eqSymm eR h1

/-! ## The products over the divisors -/

/-- `(2^B)^{Σ_{r ≤ m} [r ∣ m] φ(r)} = 2^{B·m}`. -/
theorem budget_sum {Δ : List (Fm PTm 2)} :
    Δ ⊢[PRAAx] pw (pw (num 2) modBudget) (ap2 (sumF dpB) (succ mAt) mAt) ≐ pw (num 2) (modBudget * mAt) :=
  (congrAp2 powF (sum_phi_div mAt (degree_one_le _)) (.eqRefl _)).eqTrans (pw_pow (num 2) modBudget mAt)

/-- `F_m(2n) ≤ F_m(n)² · 2^{B·m}`. -/
theorem phi_forward {Δ : List (Fm PTm 2)} (fwd : ([] : List (Fm PTm 3)) ⊢[PRAAx] modForward)
    (hL : Δ ⊢[PRAAx] largeRange) :
    Δ ⊢[PRAAx] le phiHi ((phiLo * phiLo) * pw (num 2) (modBudget * mAt)) := by
  have h2 : Δ ⊢[PRAAx] le (ap2 (prodF ppB) (succ mAt) (pairT mAt nHi))
      (ap2 (prodF (ppB * ppB)) (succ mAt) (pairT mAt nLo) *
        pw (pw (num 2) modBudget) (ap2 (sumF dpB) (succ mAt) mAt)) :=
    prod_le_prod_pw ppB (ppB * ppB) dpB (pairT mAt nHi) (pairT mAt nLo) mAt (pw (num 2) modBudget) (succ mAt)
      (fwd_pointwise fwd hL)
  have eL : Δ ⊢[PRAAx] ap2 (prodF (ppB * ppB)) (succ mAt) (pairT mAt nLo) ≐ phiLo * phiLo :=
    prod_mul_body ppB ppB (succ mAt) (pairT mAt nLo)
  exact le_congr (.eqRefl _) (congrMul eL budget_sum) h2

/-- `F_m(n)² ≤ F_m(2n) · 2^{B·m}`. -/
theorem phi_backward {Δ : List (Fm PTm 2)} (bwd : ([] : List (Fm PTm 3)) ⊢[PRAAx] modBackward)
    (hL : Δ ⊢[PRAAx] largeRange) :
    Δ ⊢[PRAAx] le (phiLo * phiLo) (phiHi * pw (num 2) (modBudget * mAt)) := by
  have h2 : Δ ⊢[PRAAx] le (ap2 (prodF (ppB * ppB)) (succ mAt) (pairT mAt nLo))
      (ap2 (prodF ppB) (succ mAt) (pairT mAt nHi) *
        pw (pw (num 2) modBudget) (ap2 (sumF dpB) (succ mAt) mAt)) :=
    prod_le_prod_pw (ppB * ppB) ppB dpB (pairT mAt nLo) (pairT mAt nHi) mAt (pw (num 2) modBudget) (succ mAt)
      (bwd_pointwise bwd hL)
  have eL : Δ ⊢[PRAAx] ap2 (prodF (ppB * ppB)) (succ mAt) (pairT mAt nLo) ≐ phiLo * phiLo :=
    prod_mul_body ppB ppB (succ mAt) (pairT mAt nLo)
  exact le_congr eL (congrMul (.eqRefl _) budget_sum) h2

/-! ## The arithmetic of the exponents -/

/-- `B = 1000·h·(m+1)³·(1 + b(2n))²` as a product. -/
theorem budget_poly {Δ : List (Fm PTm 2)} :
    Δ ⊢[PRAAx] modBudget ≐
      num 1000 * rootAt * ((mAt + num 1) * (mAt + num 1) * (mAt + num 1)) *
        ((num 1 + blog nHi) * (num 1 + blog nHi)) :=
  congrMul (congrMul (.eqRefl _) (pw_three_eq _)) (pw_two_eq _)

/-- `1 + B·m + (b(2n)+1)·m·b(2n)·(⌊√(2n)⌋+1) ≤ hA`. -/
theorem fwd_exponent {Δ : List (Fm PTm 2)} :
    Δ ⊢[PRAAx] le (succ (modBudget * mAt + succ (blog nHi) * mAt * blog nHi * succ (isqrt nHi))) priceAt := by
  have hpoly := fwd_mod_poly (Γ := Δ) (m := mAt) (b := blog nHi) (root_pos (Syn.var 0)) (root_double_le nLo)
  have e1 : Δ ⊢[PRAAx]
      succ (num 1000 * rootAt * ((mAt + num 1) * (mAt + num 1) * (mAt + num 1)) *
          ((num 1 + blog nHi) * (num 1 + blog nHi)) * mAt +
        succ (blog nHi) * mAt * blog nHi * succ (isqrt nHi)) ≐
      succ (modBudget * mAt + succ (blog nHi) * mAt * blog nHi * succ (isqrt nHi)) :=
    (congrSucc (congrAdd (congrMul budget_poly (.eqRefl mAt)) (.eqRefl _))).eqSymm
  exact le_congr e1 (price_eq (Syn.var 1) (Syn.var 0)).eqSymm hpoly

/-- `B·m + 2·(b(n)+1)·m·b(n)·(h+1) ≤ hA`. -/
theorem bwd_exponent {Δ : List (Fm PTm 2)} :
    Δ ⊢[PRAAx] le (modBudget * mAt +
      (succ (blog nLo) * mAt * blog nLo * succ rootAt + succ (blog nLo) * mAt * blog nLo * succ rootAt))
      priceAt := by
  have hn : Δ ⊢[PRAAx] le (cutoffTm (Syn.var 0)) (num 2 * cutoffTm (Syn.var 0)) := by
    ipra_le 𝔞 (cutoffTm (Syn.var 0))
  have hb : Δ ⊢[PRAAx] le (blog nLo) (blog nHi) := blog_mono hn
  have hpoly := bwd_mod_poly (Γ := Δ) (m := mAt) (root_pos (Syn.var 0)) hb
  have e1 : Δ ⊢[PRAAx]
      num 1000 * rootAt * ((mAt + num 1) * (mAt + num 1) * (mAt + num 1)) *
          ((num 1 + blog nHi) * (num 1 + blog nHi)) * mAt +
        (succ (blog nLo) * mAt * blog nLo * succ rootAt + succ (blog nLo) * mAt * blog nLo * succ rootAt) ≐
      modBudget * mAt +
        (succ (blog nLo) * mAt * blog nLo * succ rootAt + succ (blog nLo) * mAt * blog nLo * succ rootAt) :=
    (congrAdd (congrMul budget_poly (.eqRefl mAt)) (.eqRefl _)).eqSymm
  exact le_congr e1 (price_eq (Syn.var 1) (Syn.var 0)).eqSymm hpoly

/-! ## Targets 3 and 4: the progression bounds from the per-modulus bounds -/

/-- `2·F_m(2n)·E_m(2n) ≤ 2·F_m(n)²·2^{Bm}·2^{X} = F_m(n)²·2^{1+Bm+X} ≤ F_m(n)²·2^{hA}`. -/
theorem prog_forward_of_mod {Δ : List (Fm PTm 2)} (fwd : ([] : List (Fm PTm 3)) ⊢[PRAAx] modForward)
    (hL : Δ ⊢[PRAAx] largeRange) : Δ ⊢[PRAAx] progForward := by
  have hF := phi_forward fwd hL
  have hx : Δ ⊢[PRAAx] le (succ zero) nHi := le_trans le_one_two (double_cutoff_two_le _)
  have hE : Δ ⊢[PRAAx] le (errAt nHi)
      (pw (num 2) (succ (blog nHi) * mAt * blog nHi * succ (isqrt nHi))) :=
    err_le_pw nHi mAt hx
  have hLHS : Δ ⊢[PRAAx] le (num 2 * phiHi * errAt nHi)
      (num 2 * ((phiLo * phiLo) * pw (num 2) (modBudget * mAt)) *
        pw (num 2) (succ (blog nHi) * mAt * blog nHi * succ (isqrt nHi))) :=
    Common.mul_le_mul (Common.mul_le_mul (le_refl (num 2)) hF) hE
  have eP : Δ ⊢[PRAAx]
      pw (num 2) (modBudget * mAt) * pw (num 2) (succ (blog nHi) * mAt * blog nHi * succ (isqrt nHi)) * num 2 ≐
        pw (num 2) (succ (modBudget * mAt + succ (blog nHi) * mAt * blog nHi * succ (isqrt nHi))) :=
    (congrMul (pw_add (num 2) (modBudget * mAt) (succ (blog nHi) * mAt * blog nHi * succ (isqrt nHi)))
      (.eqRefl (num 2))).eqSymm.eqTrans
      (pw_succ (num 2) (modBudget * mAt + succ (blog nHi) * mAt * blog nHi * succ (isqrt nHi))).eqSymm
  have eR : Δ ⊢[PRAAx]
      num 2 * ((phiLo * phiLo) * pw (num 2) (modBudget * mAt)) *
          pw (num 2) (succ (blog nHi) * mAt * blog nHi * succ (isqrt nHi)) ≐
        (phiLo * phiLo) *
          pw (num 2) (succ (modBudget * mAt + succ (blog nHi) * mAt * blog nHi * succ (isqrt nHi))) :=
    (rearr_two (num 2) (phiLo * phiLo) (pw (num 2) (modBudget * mAt))
      (pw (num 2) (succ (blog nHi) * mAt * blog nHi * succ (isqrt nHi)))).eqTrans (congrMul (.eqRefl _) eP)
  have hfin : Δ ⊢[PRAAx]
      le ((phiLo * phiLo) *
          pw (num 2) (succ (modBudget * mAt + succ (blog nHi) * mAt * blog nHi * succ (isqrt nHi))))
        ((phiLo * phiLo) * pw (num 2) priceAt) :=
    Common.mul_le_mul (le_refl _) (pw_le_pw_exp le_one_two fwd_exponent)
  exact le_trans (le_congr (.eqRefl _) eR hLHS) hfin

/-- `F_m(n)²·E_m(n)² ≤ F_m(2n)·2^{Bm}·2^{X'}·2^{X'} = F_m(2n)·2^{Bm+2X'} ≤ F_m(2n)·2^{hA}`. -/
theorem prog_backward_of_mod {Δ : List (Fm PTm 2)} (bwd : ([] : List (Fm PTm 3)) ⊢[PRAAx] modBackward)
    (hL : Δ ⊢[PRAAx] largeRange) : Δ ⊢[PRAAx] progBackward := by
  have hF := phi_backward bwd hL
  have hE : Δ ⊢[PRAAx] le (errAt nLo) (pw (num 2) (succ (blog nLo) * mAt * blog nLo * succ rootAt)) :=
    err_le_pw nLo mAt (cutoff_pos _)
  have hLHS : Δ ⊢[PRAAx] le ((phiLo * phiLo) * (errAt nLo * errAt nLo))
      ((phiHi * pw (num 2) (modBudget * mAt)) *
        (pw (num 2) (succ (blog nLo) * mAt * blog nLo * succ rootAt) *
          pw (num 2) (succ (blog nLo) * mAt * blog nLo * succ rootAt))) :=
    Common.mul_le_mul hF (Common.mul_le_mul hE hE)
  have eX : Δ ⊢[PRAAx]
      pw (num 2) (modBudget * mAt) *
          (pw (num 2) (succ (blog nLo) * mAt * blog nLo * succ rootAt) *
            pw (num 2) (succ (blog nLo) * mAt * blog nLo * succ rootAt)) ≐
        pw (num 2) (modBudget * mAt +
          (succ (blog nLo) * mAt * blog nLo * succ rootAt + succ (blog nLo) * mAt * blog nLo * succ rootAt)) :=
    (congrMul (.eqRefl _) (pw_add (num 2) (succ (blog nLo) * mAt * blog nLo * succ rootAt)
      (succ (blog nLo) * mAt * blog nLo * succ rootAt)).eqSymm).eqTrans
      (pw_add (num 2) (modBudget * mAt)
        (succ (blog nLo) * mAt * blog nLo * succ rootAt + succ (blog nLo) * mAt * blog nLo * succ rootAt)).eqSymm
  have eR : Δ ⊢[PRAAx]
      (phiHi * pw (num 2) (modBudget * mAt)) *
          (pw (num 2) (succ (blog nLo) * mAt * blog nLo * succ rootAt) *
            pw (num 2) (succ (blog nLo) * mAt * blog nLo * succ rootAt)) ≐
        phiHi * pw (num 2) (modBudget * mAt +
          (succ (blog nLo) * mAt * blog nLo * succ rootAt + succ (blog nLo) * mAt * blog nLo * succ rootAt)) :=
    (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) eX)
  have hfin : Δ ⊢[PRAAx]
      le (phiHi * pw (num 2) (modBudget * mAt +
          (succ (blog nLo) * mAt * blog nLo * succ rootAt + succ (blog nLo) * mAt * blog nLo * succ rootAt)))
        (phiHi * pw (num 2) priceAt) :=
    Common.mul_le_mul (le_refl _) (pw_le_pw_exp le_one_two bwd_exponent)
  exact le_trans (le_congr (.eqRefl _) eR hLHS) hfin

/-! ## Target 5: the endpoint -/

/-- The closed judgment from the two per-modulus dyadic bounds for `n > K(m)²` and `r ∣ m`. -/
theorem grh_of_modulus_bounds
    (fwd : ([] : List (Fm PTm 3)) ⊢[PRAAx] modForward)
    (bwd : ([] : List (Fm PTm 3)) ⊢[PRAAx] modBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_progression_bounds (.impI (prog_forward_of_mod fwd Prf.hyp0))
    (.impI (prog_backward_of_mod bwd Prf.hyp0))

/-- The same from classical-PRA derivations of the two quantifier-free per-modulus bounds. -/
theorem grh_of_classical_modulus_bounds
    (fwd : ([] : List (Fm PTm 3)) ⊢[CPRAAx] modForward)
    (bwd : ([] : List (Fm PTm 3)) ⊢[CPRAAx] modBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_modulus_bounds (qf_conservative ⟨lt_QF _ _, trivial, le_QF _ _⟩ fwd)
    (qf_conservative ⟨lt_QF _ _, trivial, le_QF _ _⟩ bwd)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
