import IPRADerivations.DiophantineNumberTheory.ResidueCharacter
import IPRADerivations.AnalyticNumberTheory.Multiplicative
import IPRADerivations.AnalyticNumberTheory.CoprimeModulus
import IPRADerivations.AnalyticNumberTheory.PowerResidue
import IPRADerivations.AnalyticNumberTheory.Fermat

/-!
# GRH in iPRA, step 57: the principal and the quadratic character as real characters

Step 56 proves the group certificate inequality for every real character modulo `q` given by two
bodies `χp χm : PTm 2` (variable `0` = residue `c`, variable `1` = a parameter `t`), with value
`χ(c) = χp(c, t) − χm(c, t) ∈ {−1, 0, 1}`, that satisfies five hypotheses: multiplicativity of the
positive and of the negative part (`rem (x y) q`, `x` first), the bound `χp + χm ≤ 1` below `q`, and
`χp(1 mod q) = 1`, `χm(1 mod q) = 0`. This module proves them for two characters.

**The principal character modulo `q ≥ 1`** (parameter `t = q`): `prinP = [gcd(c, q) = 1]` (the
gcd order of `Totient.totBody`), `prinM = 0`.

* `qc_prin_bit`: `[gcd(x y mod q, q) = 1] = [gcd(x, q) = 1] · [gcd(y, q) = 1]`, from
  `Multiplicative.gcd_rem` (`gcd(k mod q, q) = gcd(k, q)`) and `CoprimeModulus.cop_mul`,
  `cop_of_mul` (which hold for every `q ≥ 1`, so `q = 1` needs no separate case);
* `prin_mulP`, `prin_mulM`, `prin_bound`, `prin_oneP`, `prin_oneM`: the five hypotheses.

**The quadratic character modulo an odd prime `p`** (parameter `t = p`): with `u(c) = [gcd(c, p) = 1]`
and the residue bit `rb p c` of `GaussLemma` ("some `x < p` has `x² ≡ c`"),
`quadP = u(c) · rb p c`, `quadM = u(c) · (1 ∸ rb p c)`.

* `qc_rb_rem`: `rb p (a mod p) = rb p a` (a witness for one is a witness for the other);
* `qc_eqb_bits`, `qc_neqb_bits`: for bits `a`, `b`, `[a = b] = a b + (1 ∸ a)(1 ∸ b)` and
  `1 ∸ [a = b] = a (1 ∸ b) + (1 ∸ a) b`;
* `qc_rb_mul_units`: for units `x`, `y`, `rb p (x y mod p) = [rb p x = rb p y]`
  (`ResidueCharacter.rb_mul`);
* multiplicativity: if `x` or `y` is not a unit, `x y mod p` is not one either and both sides vanish;
  otherwise the two bit identities give the positive and the negative part;
* `quad_bound`: `quadP + quadM = u(c) ≤ 1`; `quad_oneP`, `quad_oneM`: `1 mod p = 1` is a unit and
  `1² ≡ 1`.

The multiplicativity statements are the shared shapes of step 56: `∀ x ∀ y, x < q → y < q → …` with
`x = var 1`, `y = var 0` and the modulus shifted twice. The bounds below `q` in them are not used.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## The bodies -/

/-- The principal character, positive part: `[gcd(c, q) = 1]`; variable `0 = c`, `1 = q`. -/
def prinP : PTm 2 := eqb (gcd (var 0) (var 1)) (succ zero)

/-- The principal character, negative part: `0`. -/
def prinM : PTm 2 := zero

/-- The quadratic character, positive part: `[gcd(c, p) = 1] · rb p c`; variable `0 = c`, `1 = p`. -/
def quadP : PTm 2 := eqb (gcd (var 0) (var 1)) (succ zero) * rb (var 1) (var 0)

/-- The quadratic character, negative part: `[gcd(c, p) = 1] · (1 ∸ rb p c)`. -/
def quadM : PTm 2 := eqb (gcd (var 0) (var 1)) (succ zero) * monus (succ zero) (rb (var 1) (var 0))

theorem inst2_prinP (c t : PTm k) : inst2 prinP c t = eqb (gcd c t) (succ zero) := by
  first
  | exact AnalyticNumberTheory.Totient.inst2_tot c t
  | (simp only [inst2, prinP, subst_eqb, subst_ex2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; done)
  | (simp [inst2, prinP]; done)

theorem inst2_prinM (c t : PTm k) : inst2 prinM c t = zero := by
  first
  | (simp only [inst2, prinM, ConciseIPRA.PTm.subst_zero]; done)
  | (simp [inst2, prinM]; done)

theorem inst2_quadP (c t : PTm k) : inst2 quadP c t = eqb (gcd c t) (succ zero) * rb t c := by
  first
  | (simp [inst2, quadP]; done)
  | (simp only [inst2, quadP, rb, Foundations.BoundedReflection.exB, Foundations.BoundedReflection.allB,
      PTm.subst_mul, PTm.subst_monus, subst_eqb, subst_ex2, subst_ap2, subst_pairT,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]; done)
  | (simp [inst2, quadP, rb, Foundations.BoundedReflection.exB, Foundations.BoundedReflection.allB]; done)

theorem inst2_quadM (c t : PTm k) :
    inst2 quadM c t = eqb (gcd c t) (succ zero) * monus (succ zero) (rb t c) := by
  first
  | (simp [inst2, quadM]; done)
  | (simp only [inst2, quadM, rb, Foundations.BoundedReflection.exB, Foundations.BoundedReflection.allB,
      PTm.subst_mul, PTm.subst_monus, subst_eqb, subst_ex2, subst_ap2, subst_pairT,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]; done)
  | (simp [inst2, quadM, rb, Foundations.BoundedReflection.exB, Foundations.BoundedReflection.allB]; done)

/-! ## Units modulo `q ≥ 1` -/

/-- `gcd(x, q) = gcd(y, q) = 1` gives `gcd(x y mod q, q) = 1`. -/
theorem qc_unit_mul {x y q : PTm k} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hx : Γ ⊢[PRAAx] gcd x q ≐ succ zero) (hy : Γ ⊢[PRAAx] gcd y q ≐ succ zero) :
    Γ ⊢[PRAAx] gcd (rem (x * y) q) q ≐ succ zero :=
  (AnalyticNumberTheory.Multiplicative.gcd_rem hq (x * y)).eqTrans
    (AnalyticNumberTheory.CoprimeModulus.cop_mul hq hx hy)

/-- `gcd(x y mod q, q) = 1` gives `gcd(x, q) = 1`. -/
theorem qc_unit_left {x y q : PTm k} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (h : Γ ⊢[PRAAx] gcd (rem (x * y) q) q ≐ succ zero) : Γ ⊢[PRAAx] gcd x q ≐ succ zero := by
  have h1 : Γ ⊢[PRAAx] gcd (x * y) q ≐ succ zero :=
    (AnalyticNumberTheory.Multiplicative.gcd_rem hq (x * y)).eqSymm.eqTrans h
  have h2 : Γ ⊢[PRAAx] gcd (y * x) q ≐ succ zero :=
    (DiophantineNumberTheory.QuarticStep.congrGcd (mul_comm y x) (.eqRefl q)).eqTrans h1
  exact AnalyticNumberTheory.CoprimeModulus.cop_of_mul hq h2

/-- `gcd(x y mod q, q) = 1` gives `gcd(y, q) = 1`. -/
theorem qc_unit_right {x y q : PTm k} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (h : Γ ⊢[PRAAx] gcd (rem (x * y) q) q ≐ succ zero) : Γ ⊢[PRAAx] gcd y q ≐ succ zero := by
  have h1 : Γ ⊢[PRAAx] gcd (x * y) q ≐ succ zero :=
    (AnalyticNumberTheory.Multiplicative.gcd_rem hq (x * y)).eqSymm.eqTrans h
  exact AnalyticNumberTheory.CoprimeModulus.cop_of_mul hq h1

/-- The unit bit is multiplicative: `[gcd(x y mod q, q) = 1] = [gcd(x, q) = 1] · [gcd(y, q) = 1]`. -/
theorem qc_prin_bit {x y q : PTm k} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] eqb (gcd (rem (x * y) q) q) (succ zero) ≐
      eqb (gcd x q) (succ zero) * eqb (gcd y q) (succ zero) := by
  refine .orE (eq_or_ne (gcd x q) (succ zero)) ?_ ?_
  · refine .orE (eq_or_ne (gcd y q) (succ zero)).wk ?_ ?_
    · let Δ : List (Fm PTm k) := (gcd y q ≐ succ zero) :: (gcd x q ≐ succ zero) :: Γ
      have hx : Δ ⊢[PRAAx] gcd x q ≐ succ zero := Prf.hyp1
      have hy : Δ ⊢[PRAAx] gcd y q ≐ succ zero := Prf.hyp0
      have hz : Δ ⊢[PRAAx] gcd (rem (x * y) q) q ≐ succ zero := qc_unit_mul hq.wk.wk hx hy
      have e : Δ ⊢[PRAAx] eqb (gcd x q) (succ zero) * eqb (gcd y q) (succ zero) ≐ succ zero :=
        (congrMul (eqb_of_eq hx) (eqb_of_eq hy)).eqTrans (one_mul (succ zero))
      exact (eqb_of_eq hz).eqTrans e.eqSymm
    · let Δ : List (Fm PTm k) := neg (gcd y q ≐ succ zero) :: (gcd x q ≐ succ zero) :: Γ
      have hy : Δ ⊢[PRAAx] neg (gcd y q ≐ succ zero) := Prf.hyp0
      have hz : Δ ⊢[PRAAx] neg (gcd (rem (x * y) q) q ≐ succ zero) := by
        refine .impI ?_
        let Δ' : List (Fm PTm k) := (gcd (rem (x * y) q) q ≐ succ zero) :: Δ
        have h0 : Δ' ⊢[PRAAx] gcd (rem (x * y) q) q ≐ succ zero := Prf.hyp0
        have hy' : Δ' ⊢[PRAAx] gcd y q ≐ succ zero := qc_unit_right (x := x) hq.wk.wk.wk h0
        exact .impE hy.wk hy'
      have e : Δ ⊢[PRAAx] eqb (gcd x q) (succ zero) * eqb (gcd y q) (succ zero) ≐ zero :=
        mul_eq_zero_of_right (eqb_of_ne hy)
      exact (eqb_of_ne hz).eqTrans e.eqSymm
  · let Δ : List (Fm PTm k) := neg (gcd x q ≐ succ zero) :: Γ
    have hx : Δ ⊢[PRAAx] neg (gcd x q ≐ succ zero) := Prf.hyp0
    have hz : Δ ⊢[PRAAx] neg (gcd (rem (x * y) q) q ≐ succ zero) := by
      refine .impI ?_
      let Δ' : List (Fm PTm k) := (gcd (rem (x * y) q) q ≐ succ zero) :: Δ
      have h0 : Δ' ⊢[PRAAx] gcd (rem (x * y) q) q ≐ succ zero := Prf.hyp0
      have hx' : Δ' ⊢[PRAAx] gcd x q ≐ succ zero := qc_unit_left (y := y) hq.wk.wk h0
      exact .impE hx.wk hx'
    have e : Δ ⊢[PRAAx] eqb (gcd x q) (succ zero) * eqb (gcd y q) (succ zero) ≐ zero :=
      mul_eq_zero_of_left (eqb_of_ne hx)
    exact (eqb_of_ne hz).eqTrans e.eqSymm

/-- `1 mod q` is a unit, for `q ≥ 1`. -/
theorem qc_unit_one {q : PTm k} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] eqb (gcd (rem (succ zero) q) q) (succ zero) ≐ succ zero :=
  eqb_of_eq ((AnalyticNumberTheory.Multiplicative.gcd_rem hq (succ zero)).eqTrans
    (AnalyticNumberTheory.PowerResidue.gcd_one_left q))

/-! ## The principal character -/

theorem qc_prin_mul_atP {x y q : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 prinP (rem (x * y) q) q ≐
      inst2 prinP x q * inst2 prinP y q + inst2 prinM x q * inst2 prinM y q := by
  simp only [inst2_prinP, inst2_prinM]
  have e : Γ ⊢[PRAAx] eqb (gcd (rem (x * y) q) q) (succ zero) ≐
      eqb (gcd x q) (succ zero) * eqb (gcd y q) (succ zero) := qc_prin_bit (Common.pos_of_one_le hq)
  have z : Γ ⊢[PRAAx] eqb (gcd x q) (succ zero) * eqb (gcd y q) (succ zero) ≐
      eqb (gcd x q) (succ zero) * eqb (gcd y q) (succ zero) + zero * zero :=
    (add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) (mul_zero zero).eqSymm)
  exact e.eqTrans z

theorem qc_prin_mul_atM (x y q : PTm k) :
    Γ ⊢[PRAAx] inst2 prinM (rem (x * y) q) q ≐
      inst2 prinP x q * inst2 prinM y q + inst2 prinM x q * inst2 prinP y q := by
  simp only [inst2_prinP, inst2_prinM]
  have z : Γ ⊢[PRAAx] eqb (gcd x q) (succ zero) * zero + zero * eqb (gcd y q) (succ zero) ≐ zero :=
    (congrAdd (mul_zero _) (zero_mul _)).eqTrans (add_zero zero)
  exact z.eqSymm

theorem qc_prin_bound_at (c q : PTm k) :
    Γ ⊢[PRAAx] le (inst2 prinP c q + inst2 prinM c q) (succ zero) := by
  simp only [inst2_prinP, inst2_prinM]
  exact le_congr (add_zero _).eqSymm (.eqRefl _) (Common.eqb_le_one (gcd c q) (succ zero))

/-- Multiplicativity of the positive part of the principal character, for `q ≥ 1`. -/
theorem prin_mulP {q : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      (inst2 prinP (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift q)) ≐
        inst2 prinP (var 1) (Syn.shift (Syn.shift q)) * inst2 prinP (var 0) (Syn.shift (Syn.shift q)) +
        inst2 prinM (var 1) (Syn.shift (Syn.shift q)) * inst2 prinM (var 0) (Syn.shift (Syn.shift q)))))) := by
  have hq' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] le (succ zero) (Syn.shift (Syn.shift q)) :=
    Order.shift_one_le (Order.shift_one_le hq)
  exact .allI (.allI (.impI (.impI (qc_prin_mul_atP hq'.wk.wk))))

/-- Multiplicativity of the negative part of the principal character: `0 = χp(x)·0 + 0·χp(y)`. -/
theorem prin_mulM (q : PTm k) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      (inst2 prinM (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift q)) ≐
        inst2 prinP (var 1) (Syn.shift (Syn.shift q)) * inst2 prinM (var 0) (Syn.shift (Syn.shift q)) +
        inst2 prinM (var 1) (Syn.shift (Syn.shift q)) * inst2 prinP (var 0) (Syn.shift (Syn.shift q)))))) :=
  .allI (.allI (.impI (.impI (qc_prin_mul_atM _ _ _))))

/-- The principal character is bounded: `χp(c) + χm(c) ≤ 1`. -/
theorem prin_bound (q : PTm k) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 prinP (var 0) (Syn.shift q) + inst2 prinM (var 0) (Syn.shift q)) (succ zero)) :=
  .allI (.impI (qc_prin_bound_at _ _))

/-- `χp(1 mod q) = 1` for `q ≥ 1` (for `q = 1`: `gcd(0, 1) = 1`). -/
theorem prin_oneP {q : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q) :
    Γ ⊢[PRAAx] inst2 prinP (rem (succ zero) q) q ≐ succ zero := by
  rw [inst2_prinP]
  exact qc_unit_one (Common.pos_of_one_le hq)

/-- `χm(1 mod q) = 0`. -/
theorem prin_oneM (q : PTm k) : Γ ⊢[PRAAx] inst2 prinM (rem (succ zero) q) q ≐ zero := by
  rw [inst2_prinM]
  exact .eqRefl _

/-! ## The residue bit -/

/-- The residue bit is `0` or `1`. -/
theorem qc_rb_cases (p a : PTm k) : Γ ⊢[PRAAx] (rb p a ≐ zero) ⋎ (rb p a ≐ succ zero) :=
  Foundations.BoundedReflection.ex_cases DiophantineNumberTheory.PairProduct.sqB p (pairT p a)

/-- A root `x < p` of `x² ≡ a` sets the residue bit. -/
theorem qc_rb_of_sq {p a x : PTm k} (hx : Γ ⊢[PRAAx] lt x p)
    (h : Γ ⊢[PRAAx] rem (x * x) p ≐ rem a p) : Γ ⊢[PRAAx] rb p a ≐ succ zero := by
  have e : Γ ⊢[PRAAx] inst2 DiophantineNumberTheory.PairProduct.sqB x (pairT p a) ≐ succ zero :=
    (DiophantineNumberTheory.PairProduct.sq_at x p a).eqTrans (eqb_of_eq h)
  have hne : Γ ⊢[PRAAx] neg (inst2 DiophantineNumberTheory.PairProduct.sqB x (pairT p a) ≐ zero) :=
    .impI (Foundations.BoundedReflection.one_ne_zero _ (e.wk.eqSymm.eqTrans Prf.hyp0))
  exact Foundations.BoundedReflection.ex_intro DiophantineNumberTheory.PairProduct.sqB hne hx

/-- The residue bit depends only on the residue: `rb p (a mod p) = rb p a`. -/
theorem qc_rb_rem {p : PTm k} (a : PTm k) (hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] rb p (rem a p) ≐ rb p a := by
  have hr : Γ ⊢[PRAAx] rem (rem a p) p ≐ rem a p := Division.rem_idempotent hp1
  refine .orE (qc_rb_cases p a) ?_ ?_
  · refine .orE (qc_rb_cases p (rem a p)).wk ?_ ?_
    · let Δ : List (Fm PTm k) := (rb p (rem a p) ≐ zero) :: (rb p a ≐ zero) :: Γ
      have h0 : Δ ⊢[PRAAx] rb p (rem a p) ≐ zero := Prf.hyp0
      have h1 : Δ ⊢[PRAAx] rb p a ≐ zero := Prf.hyp1
      exact h0.eqTrans h1.eqSymm
    · let Δ : List (Fm PTm k) := (rb p (rem a p) ≐ succ zero) :: (rb p a ≐ zero) :: Γ
      have h0 : Δ ⊢[PRAAx] rb p (rem a p) ≐ succ zero := Prf.hyp0
      have h1 : Δ ⊢[PRAAx] rb p a ≐ zero := Prf.hyp1
      have hrΔ : Δ ⊢[PRAAx] rem (rem a p) p ≐ rem a p := hr.wk.wk
      have w := DiophantineNumberTheory.PairProduct.sq_search_witness h0
      have r1 : Δ ⊢[PRAAx] rb p a ≐ succ zero := qc_rb_of_sq w.andE₁ (w.andE₂.eqTrans hrΔ)
      exact Foundations.BoundedReflection.one_ne_zero _ (r1.eqSymm.eqTrans h1)
  · refine .orE (qc_rb_cases p (rem a p)).wk ?_ ?_
    · let Δ : List (Fm PTm k) := (rb p (rem a p) ≐ zero) :: (rb p a ≐ succ zero) :: Γ
      have h0 : Δ ⊢[PRAAx] rb p (rem a p) ≐ zero := Prf.hyp0
      have h1 : Δ ⊢[PRAAx] rb p a ≐ succ zero := Prf.hyp1
      have hrΔ : Δ ⊢[PRAAx] rem (rem a p) p ≐ rem a p := hr.wk.wk
      have w := DiophantineNumberTheory.PairProduct.sq_search_witness h1
      have r0 : Δ ⊢[PRAAx] rb p (rem a p) ≐ succ zero := qc_rb_of_sq w.andE₁ (w.andE₂.eqTrans hrΔ.eqSymm)
      exact Foundations.BoundedReflection.one_ne_zero _ (r0.eqSymm.eqTrans h0)
    · let Δ : List (Fm PTm k) := (rb p (rem a p) ≐ succ zero) :: (rb p a ≐ succ zero) :: Γ
      have h0 : Δ ⊢[PRAAx] rb p (rem a p) ≐ succ zero := Prf.hyp0
      have h1 : Δ ⊢[PRAAx] rb p a ≐ succ zero := Prf.hyp1
      exact h0.eqTrans h1.eqSymm

/-- `1` is a square: `rb p 1 = 1` for `p ≥ 2`. -/
theorem qc_rb_one {p : PTm k} (hp2 : Γ ⊢[PRAAx] le two p) : Γ ⊢[PRAAx] rb p (succ zero) ≐ succ zero :=
  qc_rb_of_sq (x := succ zero) hp2 (congrAp2 remF (one_mul (succ zero)) (.eqRefl p))

/-- `rb p (1 mod p) = 1` for `p ≥ 2`. -/
theorem qc_rb_rem_one {p : PTm k} (hp2 : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rb p (rem (succ zero) p) ≐ succ zero :=
  (qc_rb_rem (succ zero) (Common.pos_of_two_le hp2)).eqTrans (qc_rb_one hp2)

/-- For units `x`, `y` modulo an odd prime: `rb p (x y mod p) = [rb p x = rb p y]`. -/
theorem qc_rb_mul_units {p x y : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (hx : Γ ⊢[PRAAx] gcd x p ≐ succ zero) (hy : Γ ⊢[PRAAx] gcd y p ≐ succ zero) :
    Γ ⊢[PRAAx] rb p (rem (x * y) p) ≐ eqb (rb p x) (rb p y) := by
  have hp2 : Γ ⊢[PRAAx] le two p := AnalyticNumberTheory.Mobius.prime_two hp
  have hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_two_le hp2
  have m : Γ ⊢[PRAAx] rb p (x * y) ≐ eqb (rb p x) (rb p y) :=
    DiophantineNumberTheory.ResidueCharacter.rb_mul hp hodd
      (AnalyticNumberTheory.Euler.pos_of_cop hp2 hx) (AnalyticNumberTheory.Euler.pos_of_cop hp2 hy)
      (AnalyticNumberTheory.Euler.cop_comm hp2 hx) (AnalyticNumberTheory.Euler.cop_comm hp2 hy)
  exact (qc_rb_rem (x * y) hp1).eqTrans m

/-! ## Bit algebra -/

theorem qc_bits00 :
    Γ ⊢[PRAAx] eqb (zero : PTm k) zero ≐ zero * zero + monus (succ zero) zero * monus (succ zero) zero := by
  have l : Γ ⊢[PRAAx] eqb (zero : PTm k) zero ≐ succ zero := eqb_of_eq (.eqRefl zero)
  have r : Γ ⊢[PRAAx] (zero : PTm k) * zero + monus (succ zero) zero * monus (succ zero) zero ≐ succ zero :=
    (congrAdd (zero_mul zero) (congrMul (monus_zero (succ zero)) (monus_zero (succ zero)))).eqTrans
      ((zero_add _).eqTrans (one_mul (succ zero)))
  exact l.eqTrans r.eqSymm

theorem qc_bits01 :
    Γ ⊢[PRAAx] eqb (zero : PTm k) (succ zero) ≐
      zero * succ zero + monus (succ zero) zero * monus (succ zero) (succ zero) := by
  have l : Γ ⊢[PRAAx] eqb (zero : PTm k) (succ zero) ≐ zero :=
    DiophantineNumberTheory.ResidueCharacter.eqb_zero_one
  have r : Γ ⊢[PRAAx] (zero : PTm k) * succ zero + monus (succ zero) zero * monus (succ zero) (succ zero) ≐
      zero :=
    (congrAdd (zero_mul (succ zero)) (congrMul (monus_zero (succ zero)) (monus_self (succ zero)))).eqTrans
      ((zero_add _).eqTrans (mul_zero (succ zero)))
  exact l.eqTrans r.eqSymm

theorem qc_bits10 :
    Γ ⊢[PRAAx] eqb (succ zero : PTm k) zero ≐
      succ zero * zero + monus (succ zero) (succ zero) * monus (succ zero) zero := by
  have l : Γ ⊢[PRAAx] eqb (succ zero : PTm k) zero ≐ zero :=
    DiophantineNumberTheory.ResidueCharacter.eqb_one_zero
  have r : Γ ⊢[PRAAx] (succ zero : PTm k) * zero + monus (succ zero) (succ zero) * monus (succ zero) zero ≐
      zero :=
    (congrAdd (mul_zero (succ zero)) (congrMul (monus_self (succ zero)) (monus_zero (succ zero)))).eqTrans
      ((zero_add _).eqTrans (zero_mul (succ zero)))
  exact l.eqTrans r.eqSymm

theorem qc_bits11 :
    Γ ⊢[PRAAx] eqb (succ zero : PTm k) (succ zero) ≐
      succ zero * succ zero + monus (succ zero) (succ zero) * monus (succ zero) (succ zero) := by
  have l : Γ ⊢[PRAAx] eqb (succ zero : PTm k) (succ zero) ≐ succ zero := eqb_of_eq (.eqRefl (succ zero))
  have r : Γ ⊢[PRAAx] (succ zero : PTm k) * succ zero +
      monus (succ zero) (succ zero) * monus (succ zero) (succ zero) ≐ succ zero :=
    (congrAdd (one_mul (succ zero)) (congrMul (monus_self (succ zero)) (monus_self (succ zero)))).eqTrans
      ((congrAdd (.eqRefl (succ zero)) (zero_mul zero)).eqTrans (add_zero (succ zero)))
  exact l.eqTrans r.eqSymm

theorem qc_nbits00 :
    Γ ⊢[PRAAx] monus (succ zero) (eqb (zero : PTm k) zero) ≐
      zero * monus (succ zero) zero + monus (succ zero) zero * zero := by
  have l : Γ ⊢[PRAAx] monus (succ zero) (eqb (zero : PTm k) zero) ≐ zero :=
    (congrMonus (.eqRefl (succ zero)) (eqb_of_eq (.eqRefl zero))).eqTrans (monus_self (succ zero))
  have r : Γ ⊢[PRAAx] (zero : PTm k) * monus (succ zero) zero + monus (succ zero) zero * zero ≐ zero :=
    (congrAdd (zero_mul _) (mul_zero _)).eqTrans (add_zero zero)
  exact l.eqTrans r.eqSymm

theorem qc_nbits01 :
    Γ ⊢[PRAAx] monus (succ zero) (eqb (zero : PTm k) (succ zero)) ≐
      zero * monus (succ zero) (succ zero) + monus (succ zero) zero * succ zero := by
  have l : Γ ⊢[PRAAx] monus (succ zero) (eqb (zero : PTm k) (succ zero)) ≐ succ zero :=
    (congrMonus (.eqRefl (succ zero)) DiophantineNumberTheory.ResidueCharacter.eqb_zero_one).eqTrans
      (monus_zero (succ zero))
  have r : Γ ⊢[PRAAx] (zero : PTm k) * monus (succ zero) (succ zero) + monus (succ zero) zero * succ zero ≐
      succ zero :=
    (congrAdd (zero_mul _) (congrMul (monus_zero (succ zero)) (.eqRefl (succ zero)))).eqTrans
      ((zero_add _).eqTrans (one_mul (succ zero)))
  exact l.eqTrans r.eqSymm

theorem qc_nbits10 :
    Γ ⊢[PRAAx] monus (succ zero) (eqb (succ zero : PTm k) zero) ≐
      succ zero * monus (succ zero) zero + monus (succ zero) (succ zero) * zero := by
  have l : Γ ⊢[PRAAx] monus (succ zero) (eqb (succ zero : PTm k) zero) ≐ succ zero :=
    (congrMonus (.eqRefl (succ zero)) DiophantineNumberTheory.ResidueCharacter.eqb_one_zero).eqTrans
      (monus_zero (succ zero))
  have r : Γ ⊢[PRAAx] (succ zero : PTm k) * monus (succ zero) zero + monus (succ zero) (succ zero) * zero ≐
      succ zero :=
    (congrAdd (congrMul (.eqRefl (succ zero)) (monus_zero (succ zero))) (mul_zero _)).eqTrans
      ((add_zero _).eqTrans (one_mul (succ zero)))
  exact l.eqTrans r.eqSymm

theorem qc_nbits11 :
    Γ ⊢[PRAAx] monus (succ zero) (eqb (succ zero : PTm k) (succ zero)) ≐
      succ zero * monus (succ zero) (succ zero) + monus (succ zero) (succ zero) * succ zero := by
  have l : Γ ⊢[PRAAx] monus (succ zero) (eqb (succ zero : PTm k) (succ zero)) ≐ zero :=
    (congrMonus (.eqRefl (succ zero)) (eqb_of_eq (.eqRefl (succ zero)))).eqTrans (monus_self (succ zero))
  have r : Γ ⊢[PRAAx] (succ zero : PTm k) * monus (succ zero) (succ zero) +
      monus (succ zero) (succ zero) * succ zero ≐ zero :=
    (congrAdd (mul_eq_zero_of_right (monus_self (succ zero))) (mul_eq_zero_of_left (monus_self (succ zero)))).eqTrans
      (add_zero zero)
  exact l.eqTrans r.eqSymm

/-- Transport of the first bit identity along `a = A`, `b = B`. -/
theorem qc_bits_at {a b A B : PTm k} (ha : Γ ⊢[PRAAx] a ≐ A) (hb : Γ ⊢[PRAAx] b ≐ B)
    (h : Γ ⊢[PRAAx] eqb A B ≐ A * B + monus (succ zero) A * monus (succ zero) B) :
    Γ ⊢[PRAAx] eqb a b ≐ a * b + monus (succ zero) a * monus (succ zero) b := by
  have e1 : Γ ⊢[PRAAx] eqb a b ≐ eqb A B := Common.congrEqb ha hb
  have e2 : Γ ⊢[PRAAx] a * b + monus (succ zero) a * monus (succ zero) b ≐
      A * B + monus (succ zero) A * monus (succ zero) B :=
    congrAdd (congrMul ha hb) (congrMul (congrMonus (.eqRefl _) ha) (congrMonus (.eqRefl _) hb))
  exact e1.eqTrans (h.eqTrans e2.eqSymm)

/-- Transport of the second bit identity along `a = A`, `b = B`. -/
theorem qc_nbits_at {a b A B : PTm k} (ha : Γ ⊢[PRAAx] a ≐ A) (hb : Γ ⊢[PRAAx] b ≐ B)
    (h : Γ ⊢[PRAAx] monus (succ zero) (eqb A B) ≐ A * monus (succ zero) B + monus (succ zero) A * B) :
    Γ ⊢[PRAAx] monus (succ zero) (eqb a b) ≐ a * monus (succ zero) b + monus (succ zero) a * b := by
  have e1 : Γ ⊢[PRAAx] monus (succ zero) (eqb a b) ≐ monus (succ zero) (eqb A B) :=
    congrMonus (.eqRefl _) (Common.congrEqb ha hb)
  have e2 : Γ ⊢[PRAAx] a * monus (succ zero) b + monus (succ zero) a * b ≐
      A * monus (succ zero) B + monus (succ zero) A * B :=
    congrAdd (congrMul ha (congrMonus (.eqRefl _) hb)) (congrMul (congrMonus (.eqRefl _) ha) hb)
  exact e1.eqTrans (h.eqTrans e2.eqSymm)

/-- For bits: `[a = b] = a b + (1 ∸ a)(1 ∸ b)`. -/
theorem qc_eqb_bits {a b : PTm k} (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ succ zero))
    (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ succ zero)) :
    Γ ⊢[PRAAx] eqb a b ≐ a * b + monus (succ zero) a * monus (succ zero) b := by
  refine .orE ha ?_ ?_
  · refine .orE hb.wk ?_ ?_
    · have h1 : ((b ≐ zero) :: (a ≐ zero) :: Γ) ⊢[PRAAx] a ≐ zero := Prf.hyp1
      have h0 : ((b ≐ zero) :: (a ≐ zero) :: Γ) ⊢[PRAAx] b ≐ zero := Prf.hyp0
      exact qc_bits_at h1 h0 qc_bits00
    · have h1 : ((b ≐ succ zero) :: (a ≐ zero) :: Γ) ⊢[PRAAx] a ≐ zero := Prf.hyp1
      have h0 : ((b ≐ succ zero) :: (a ≐ zero) :: Γ) ⊢[PRAAx] b ≐ succ zero := Prf.hyp0
      exact qc_bits_at h1 h0 qc_bits01
  · refine .orE hb.wk ?_ ?_
    · have h1 : ((b ≐ zero) :: (a ≐ succ zero) :: Γ) ⊢[PRAAx] a ≐ succ zero := Prf.hyp1
      have h0 : ((b ≐ zero) :: (a ≐ succ zero) :: Γ) ⊢[PRAAx] b ≐ zero := Prf.hyp0
      exact qc_bits_at h1 h0 qc_bits10
    · have h1 : ((b ≐ succ zero) :: (a ≐ succ zero) :: Γ) ⊢[PRAAx] a ≐ succ zero := Prf.hyp1
      have h0 : ((b ≐ succ zero) :: (a ≐ succ zero) :: Γ) ⊢[PRAAx] b ≐ succ zero := Prf.hyp0
      exact qc_bits_at h1 h0 qc_bits11

/-- For bits: `1 ∸ [a = b] = a (1 ∸ b) + (1 ∸ a) b`. -/
theorem qc_neqb_bits {a b : PTm k} (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ succ zero))
    (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ succ zero)) :
    Γ ⊢[PRAAx] monus (succ zero) (eqb a b) ≐ a * monus (succ zero) b + monus (succ zero) a * b := by
  refine .orE ha ?_ ?_
  · refine .orE hb.wk ?_ ?_
    · have h1 : ((b ≐ zero) :: (a ≐ zero) :: Γ) ⊢[PRAAx] a ≐ zero := Prf.hyp1
      have h0 : ((b ≐ zero) :: (a ≐ zero) :: Γ) ⊢[PRAAx] b ≐ zero := Prf.hyp0
      exact qc_nbits_at h1 h0 qc_nbits00
    · have h1 : ((b ≐ succ zero) :: (a ≐ zero) :: Γ) ⊢[PRAAx] a ≐ zero := Prf.hyp1
      have h0 : ((b ≐ succ zero) :: (a ≐ zero) :: Γ) ⊢[PRAAx] b ≐ succ zero := Prf.hyp0
      exact qc_nbits_at h1 h0 qc_nbits01
  · refine .orE hb.wk ?_ ?_
    · have h1 : ((b ≐ zero) :: (a ≐ succ zero) :: Γ) ⊢[PRAAx] a ≐ succ zero := Prf.hyp1
      have h0 : ((b ≐ zero) :: (a ≐ succ zero) :: Γ) ⊢[PRAAx] b ≐ zero := Prf.hyp0
      exact qc_nbits_at h1 h0 qc_nbits10
    · have h1 : ((b ≐ succ zero) :: (a ≐ succ zero) :: Γ) ⊢[PRAAx] a ≐ succ zero := Prf.hyp1
      have h0 : ((b ≐ succ zero) :: (a ≐ succ zero) :: Γ) ⊢[PRAAx] b ≐ succ zero := Prf.hyp0
      exact qc_nbits_at h1 h0 qc_nbits11

/-- A vanishing unit bit of `x` makes both sides of a multiplicativity equation `0`. -/
theorem qc_zero_left {uz ux uy A B C D E : PTm k} (hz : Γ ⊢[PRAAx] uz ≐ ux * uy)
    (h0 : Γ ⊢[PRAAx] ux ≐ zero) : Γ ⊢[PRAAx] uz * A ≐ ux * B * C + ux * D * E := by
  have l : Γ ⊢[PRAAx] uz * A ≐ zero := mul_eq_zero_of_left (hz.eqTrans (mul_eq_zero_of_left h0))
  have b0 : Γ ⊢[PRAAx] ux * B * C ≐ zero := mul_eq_zero_of_left (mul_eq_zero_of_left h0)
  have d0 : Γ ⊢[PRAAx] ux * D * E ≐ zero := mul_eq_zero_of_left (mul_eq_zero_of_left h0)
  have r : Γ ⊢[PRAAx] ux * B * C + ux * D * E ≐ zero := (congrAdd b0 d0).eqTrans (add_zero zero)
  exact l.eqTrans r.eqSymm

/-- A vanishing unit bit of `y` makes both sides of a multiplicativity equation `0`. -/
theorem qc_zero_right {uz ux uy A B C D E : PTm k} (hz : Γ ⊢[PRAAx] uz ≐ ux * uy)
    (h0 : Γ ⊢[PRAAx] uy ≐ zero) : Γ ⊢[PRAAx] uz * A ≐ B * (uy * C) + D * (uy * E) := by
  have l : Γ ⊢[PRAAx] uz * A ≐ zero := mul_eq_zero_of_left (hz.eqTrans (mul_eq_zero_of_right h0))
  have b0 : Γ ⊢[PRAAx] B * (uy * C) ≐ zero := mul_eq_zero_of_right (mul_eq_zero_of_left h0)
  have d0 : Γ ⊢[PRAAx] D * (uy * E) ≐ zero := mul_eq_zero_of_right (mul_eq_zero_of_left h0)
  have r : Γ ⊢[PRAAx] B * (uy * C) + D * (uy * E) ≐ zero := (congrAdd b0 d0).eqTrans (add_zero zero)
  exact l.eqTrans r.eqSymm

/-- With all three unit bits `1`, a multiplicativity equation is its bit identity. -/
theorem qc_units {uz ux uy R a b c d : PTm k} (hz : Γ ⊢[PRAAx] uz ≐ succ zero)
    (hx : Γ ⊢[PRAAx] ux ≐ succ zero) (hy : Γ ⊢[PRAAx] uy ≐ succ zero) (h : Γ ⊢[PRAAx] R ≐ a * b + c * d) :
    Γ ⊢[PRAAx] uz * R ≐ ux * a * (uy * b) + ux * c * (uy * d) := by
  have l : Γ ⊢[PRAAx] uz * R ≐ a * b + c * d := (congrMul hz h).eqTrans (one_mul _)
  have ea : Γ ⊢[PRAAx] ux * a ≐ a := (congrMul hx (.eqRefl a)).eqTrans (one_mul a)
  have eb : Γ ⊢[PRAAx] uy * b ≐ b := (congrMul hy (.eqRefl b)).eqTrans (one_mul b)
  have ec : Γ ⊢[PRAAx] ux * c ≐ c := (congrMul hx (.eqRefl c)).eqTrans (one_mul c)
  have ed : Γ ⊢[PRAAx] uy * d ≐ d := (congrMul hy (.eqRefl d)).eqTrans (one_mul d)
  exact l.eqTrans (congrAdd (congrMul ea eb) (congrMul ec ed)).eqSymm

/-! ## The quadratic character -/

theorem qc_quad_mul_atP {p x y : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] inst2 quadP (rem (x * y) p) p ≐
      inst2 quadP x p * inst2 quadP y p + inst2 quadM x p * inst2 quadM y p := by
  simp only [inst2_quadP, inst2_quadM]
  have hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_two_le (AnalyticNumberTheory.Mobius.prime_two hp)
  have hz : Γ ⊢[PRAAx] eqb (gcd (rem (x * y) p) p) (succ zero) ≐
      eqb (gcd x p) (succ zero) * eqb (gcd y p) (succ zero) := qc_prin_bit hp1
  refine .orE (Common.eqb_zero_or_one (gcd x p) (succ zero)) ?_ ?_
  · exact qc_zero_left hz.wk Prf.hyp0
  · refine .orE (Common.eqb_zero_or_one (gcd y p) (succ zero)).wk ?_ ?_
    · exact qc_zero_right hz.wk.wk Prf.hyp0
    · let Δ : List (Fm PTm k) :=
        (eqb (gcd y p) (succ zero) ≐ one) :: (eqb (gcd x p) (succ zero) ≐ one) :: Γ
      have ux : Δ ⊢[PRAAx] eqb (gcd x p) (succ zero) ≐ succ zero := Prf.hyp1
      have uy : Δ ⊢[PRAAx] eqb (gcd y p) (succ zero) ≐ succ zero := Prf.hyp0
      have uz : Δ ⊢[PRAAx] eqb (gcd (rem (x * y) p) p) (succ zero) ≐ succ zero :=
        hz.wk.wk.eqTrans ((congrMul ux uy).eqTrans (one_mul (succ zero)))
      have m : Δ ⊢[PRAAx] rb p (rem (x * y) p) ≐ eqb (rb p x) (rb p y) :=
        qc_rb_mul_units hp.wk.wk hodd.wk.wk (Common.eq_of_eqb ux) (Common.eq_of_eqb uy)
      have r : Δ ⊢[PRAAx] rb p (rem (x * y) p) ≐
          rb p x * rb p y + monus (succ zero) (rb p x) * monus (succ zero) (rb p y) :=
        m.eqTrans (qc_eqb_bits (qc_rb_cases p x) (qc_rb_cases p y))
      exact qc_units uz ux uy r

theorem qc_quad_mul_atM {p x y : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] inst2 quadM (rem (x * y) p) p ≐
      inst2 quadP x p * inst2 quadM y p + inst2 quadM x p * inst2 quadP y p := by
  simp only [inst2_quadP, inst2_quadM]
  have hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_two_le (AnalyticNumberTheory.Mobius.prime_two hp)
  have hz : Γ ⊢[PRAAx] eqb (gcd (rem (x * y) p) p) (succ zero) ≐
      eqb (gcd x p) (succ zero) * eqb (gcd y p) (succ zero) := qc_prin_bit hp1
  refine .orE (Common.eqb_zero_or_one (gcd x p) (succ zero)) ?_ ?_
  · exact qc_zero_left hz.wk Prf.hyp0
  · refine .orE (Common.eqb_zero_or_one (gcd y p) (succ zero)).wk ?_ ?_
    · exact qc_zero_right hz.wk.wk Prf.hyp0
    · let Δ : List (Fm PTm k) :=
        (eqb (gcd y p) (succ zero) ≐ one) :: (eqb (gcd x p) (succ zero) ≐ one) :: Γ
      have ux : Δ ⊢[PRAAx] eqb (gcd x p) (succ zero) ≐ succ zero := Prf.hyp1
      have uy : Δ ⊢[PRAAx] eqb (gcd y p) (succ zero) ≐ succ zero := Prf.hyp0
      have uz : Δ ⊢[PRAAx] eqb (gcd (rem (x * y) p) p) (succ zero) ≐ succ zero :=
        hz.wk.wk.eqTrans ((congrMul ux uy).eqTrans (one_mul (succ zero)))
      have m : Δ ⊢[PRAAx] rb p (rem (x * y) p) ≐ eqb (rb p x) (rb p y) :=
        qc_rb_mul_units hp.wk.wk hodd.wk.wk (Common.eq_of_eqb ux) (Common.eq_of_eqb uy)
      have r : Δ ⊢[PRAAx] monus (succ zero) (rb p (rem (x * y) p)) ≐
          rb p x * monus (succ zero) (rb p y) + monus (succ zero) (rb p x) * rb p y :=
        (congrMonus (.eqRefl (succ zero)) m).eqTrans (qc_neqb_bits (qc_rb_cases p x) (qc_rb_cases p y))
      exact qc_units uz ux uy r

/-- `χp(c) + χm(c) = [gcd(c, p) = 1]`. -/
theorem qc_quad_split (c p : PTm k) :
    Γ ⊢[PRAAx] inst2 quadP c p + inst2 quadM c p ≐ eqb (gcd c p) (succ zero) := by
  simp only [inst2_quadP, inst2_quadM]
  refine .orE (qc_rb_cases p c) ?_ ?_
  · have h0 : ((rb p c ≐ zero) :: Γ) ⊢[PRAAx] rb p c ≐ zero := Prf.hyp0
    have e : ((rb p c ≐ zero) :: Γ) ⊢[PRAAx]
        eqb (gcd c p) (succ zero) * rb p c + eqb (gcd c p) (succ zero) * monus (succ zero) (rb p c) ≐
          zero + eqb (gcd c p) (succ zero) * succ zero :=
      congrAdd (mul_eq_zero_of_right h0)
        (congrMul (.eqRefl _) ((congrMonus (.eqRefl (succ zero)) h0).eqTrans (monus_zero (succ zero))))
    exact e.eqTrans ((zero_add _).eqTrans (Common.mul_one_right _))
  · have h1 : ((rb p c ≐ succ zero) :: Γ) ⊢[PRAAx] rb p c ≐ succ zero := Prf.hyp0
    have e : ((rb p c ≐ succ zero) :: Γ) ⊢[PRAAx]
        eqb (gcd c p) (succ zero) * rb p c + eqb (gcd c p) (succ zero) * monus (succ zero) (rb p c) ≐
          eqb (gcd c p) (succ zero) * succ zero + zero :=
      congrAdd (congrMul (.eqRefl _) h1)
        (mul_eq_zero_of_right ((congrMonus (.eqRefl (succ zero)) h1).eqTrans (monus_self (succ zero))))
    exact e.eqTrans ((add_zero _).eqTrans (Common.mul_one_right _))

theorem qc_shift_par (p : PTm k) : Syn.shift (par p) = par (Syn.shift p) := by
  first
  | (simp [Syn.shift]; done)
  | (simp only [Syn.shift, par, subst_ap1]; done)

theorem qc_shift_one : Syn.shift (one : PTm k) = one := by
  first
  | (simp only [Syn.shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]; done)
  | (simp [Syn.shift]; done)

/-- `p` odd stays odd under a shift. -/
theorem qc_shift_odd {p : PTm k} (h : Γ ⊢[PRAAx] par p ≐ one) :
    Γ.map Fm.shift ⊢[PRAAx] par (Syn.shift p) ≐ one := by
  have s : Γ.map Fm.shift ⊢[PRAAx] Syn.shift (par p) ≐ Syn.shift (one : PTm k) := Order.shift_eq h
  rw [qc_shift_par, qc_shift_one] at s
  exact s

/-- Multiplicativity of the positive part of the quadratic character modulo an odd prime `p`. -/
theorem quad_mulP {p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift p)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift p)) ⟶
      (inst2 quadP (rem (var 1 * var 0) (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift p)) ≐
        inst2 quadP (var 1) (Syn.shift (Syn.shift p)) * inst2 quadP (var 0) (Syn.shift (Syn.shift p)) +
        inst2 quadM (var 1) (Syn.shift (Syn.shift p)) * inst2 quadM (var 0) (Syn.shift (Syn.shift p)))))) := by
  have hp' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] Primes.prime (Syn.shift (Syn.shift p)) :=
    AnalyticNumberTheory.Fermat.prime_shift (AnalyticNumberTheory.Fermat.prime_shift hp)
  have hodd' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] par (Syn.shift (Syn.shift p)) ≐ one :=
    qc_shift_odd (qc_shift_odd hodd)
  exact .allI (.allI (.impI (.impI (qc_quad_mul_atP hp'.wk.wk hodd'.wk.wk))))

/-- Multiplicativity of the negative part of the quadratic character modulo an odd prime `p`. -/
theorem quad_mulM {p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift p)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift p)) ⟶
      (inst2 quadM (rem (var 1 * var 0) (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift p)) ≐
        inst2 quadP (var 1) (Syn.shift (Syn.shift p)) * inst2 quadM (var 0) (Syn.shift (Syn.shift p)) +
        inst2 quadM (var 1) (Syn.shift (Syn.shift p)) * inst2 quadP (var 0) (Syn.shift (Syn.shift p)))))) := by
  have hp' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] Primes.prime (Syn.shift (Syn.shift p)) :=
    AnalyticNumberTheory.Fermat.prime_shift (AnalyticNumberTheory.Fermat.prime_shift hp)
  have hodd' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] par (Syn.shift (Syn.shift p)) ≐ one :=
    qc_shift_odd (qc_shift_odd hodd)
  exact .allI (.allI (.impI (.impI (qc_quad_mul_atM hp'.wk.wk hodd'.wk.wk))))

/-- The quadratic character is bounded: `χp(c) + χm(c) ≤ 1`. -/
theorem quad_bound (p : PTm k) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift p) ⟶
      le (inst2 quadP (var 0) (Syn.shift p) + inst2 quadM (var 0) (Syn.shift p)) (succ zero)) := by
  refine .allI (.impI ?_)
  exact le_congr (qc_quad_split _ _).eqSymm (.eqRefl _) (Common.eqb_le_one _ _)

/-- `χp(1 mod p) = 1` for a prime `p`. -/
theorem quad_oneP {p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] inst2 quadP (rem (succ zero) p) p ≐ succ zero := by
  rw [inst2_quadP]
  have hp2 : Γ ⊢[PRAAx] le two p := AnalyticNumberTheory.Mobius.prime_two hp
  have u1 : Γ ⊢[PRAAx] eqb (gcd (rem (succ zero) p) p) (succ zero) ≐ succ zero :=
    qc_unit_one (Common.pos_of_two_le hp2)
  exact (congrMul u1 (qc_rb_rem_one hp2)).eqTrans (one_mul (succ zero))

/-- `χm(1 mod p) = 0` for a prime `p`. -/
theorem quad_oneM {p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] inst2 quadM (rem (succ zero) p) p ≐ zero := by
  rw [inst2_quadM]
  have hp2 : Γ ⊢[PRAAx] le two p := AnalyticNumberTheory.Mobius.prime_two hp
  exact mul_eq_zero_of_right ((congrMonus (.eqRefl (succ zero)) (qc_rb_rem_one hp2)).eqTrans
    (monus_self (succ zero)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
