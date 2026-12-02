import IPRADerivations.DiophantineNumberTheory.HalfFactorialRoot
import IPRADerivations.AnalyticNumberTheory.RSA
import IPRADerivations.AnalyticNumberTheory.Valuation
import IPRADerivations.AnalyticNumberTheory.GRH.ModArith
import IPRADerivations.AnalyticNumberTheory.GRH.QuadraticCharacter

/-!
# GRH in iPRA, step 74: the quartic character modulo a prime `p ≡ 1 (mod 4)`

Step 73 (`GRH/GaussianEval`) proves the Gaussian certificate inequality for every quartic character
modulo `q` given by four bodies `c₀ c₁ c₂ c₃ : PTm 2` (variable `0` = residue `c`, variable `1` = a
parameter `t`) satisfying nine hypotheses: multiplicativity `hm0 … hm3`
(`c_k(x y mod q) = Σ_{a+b≡k} c_a(x) c_b(y)`, pairs ordered by `a`), the bound `hb`
(`c₀ + c₁ + c₂ + c₃ ≤ 1` below `q`) and the values `h10 … h13` at `1 mod q`. This module proves them
for the quartic residue character modulo a prime `p = 4m + 1`, without a primitive root.

**Modulus and parameter.** The parameter is `t = m`; the bodies compute `p = qchP m = 4m + 1`
(`succ (two * (two * m))`). The statements take the modulus `q = p` with `Primes.prime p` and
`p ≐ qchP m`, so they apply to any term equal to `4m + 1`.

**Construction.**

* `j = qchJ m = h! mod p` with `h = 2m = (p − 1)/2`: by `HalfFactorialRoot.root_residue`, `0 < j < p`
  and `p ∣ j² + 1` (`qch_root`);
* `r(c) = qchR m c = c^m mod p`, so `r(c)⁴ ≡ c^{p−1} ≡ 1` for a unit (`RSA.fermat_unit_at`, `qch_fourth`);
* the four values `w₀ = 1`, `w₁ = j`, `w₂ = p ∸ 1`, `w₃ = p ∸ j` (`qchW2`, `qchW3`);
* `u(c) = [gcd(c, p) = 1]` (`qchU`, the gcd order of `inst2_prinP`), and
  `c_k(c) = u(c) · [r(c) = w_k]` (`quartC0 … quartC3`).

**Results**, in the order of the spec.

2. `quart_one0 … quart_one3` (`h10 … h13`): `1 mod p = 1` is a unit with `r = 1`.
1. The values are pairwise distinct (`qch_ne01 … qch_ne23`: `j ≠ 1` and `j ≠ p − 1` since
   `p ∤ 2`, `p − 1 ≠ 1` since `p ≥ 5`, `j ≠ p − j` since `p` is odd). `quart_four_cases`: for a unit,
   `r` is one of `w₀ … w₃`. With `F = (r + (p − 1))(r + (p − j))(r + 1)(r + j) ≡ (r⁴ − 1)` one
   polynomial certificate gives `p ∣ F`; Euclid's lemma three times and `qch_root_of_dvd`
   (`p ∣ r + c`, `p = c + d`, `r, d < p` give `r = d`) finish. `quart_bound` (`hb`) follows: at a
   unit exactly one bit is `1`, at a non-unit all vanish.
3. `quart_mul0 … quart_mul3` (`hm0 … hm3`). The multiplication table `w_a w_b ≡ w_{a+b}`
   (`qch_t11 … qch_t33`, nine certificates from `j² + 1 = p K`) makes multiplication by `w_a`
   injective on residues: `[w_a s mod p = w_k] = [s = w_{k−a}]` for every `s < p` (`qch_inj`). So at a
   unit `x` with `r(x) = w_a`, `c_k(x y mod p) = u(y) [r(y) = w_{k−a}] = c_{k−a}(y)`, and the bits of
   `x` collapse `Σ_k` to the same term (`qch_col0 … qch_col3`); no case split on `y` is needed. If `x`
   is not a unit, both sides vanish. The engine is `qch_mul_gen`, instantiated four times.
4. `quartic_char`: the nine hypotheses as one conjunction (`qchMulF`, `qchBoundF`).

The bounds `x, y < q` in `hm0 … hm3` and `c < q` in `hb` are not used.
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
open LeanProofs.IPRA.Analysis.Products (fact)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## The bodies -/

/-- The modulus `p = 4m + 1`. -/
abbrev qchP (m : PTm k) : PTm k := succ (two * (two * m))
/-- The root `j = ((p − 1)/2)! mod p` of `−1`. -/
abbrev qchJ (m : PTm k) : PTm k := rem (fact (two * m)) (qchP m)
/-- `w₂ = p − 1`. -/
abbrev qchW2 (m : PTm k) : PTm k := monus (qchP m) (succ zero)
/-- `w₃ = p − j`. -/
abbrev qchW3 (m : PTm k) : PTm k := monus (qchP m) (qchJ m)
/-- The unit bit `[gcd(c, p) = 1]`. -/
abbrev qchU (m c : PTm k) : PTm k := eqb (gcd c (qchP m)) (succ zero)
/-- `r(c) = c^m mod p`. -/
abbrev qchR (m c : PTm k) : PTm k := rem (pw c m) (qchP m)

/-- `χ(c) = 1`: `u(c) · [r(c) = 1]`; variable `0 = c`, `1 = m`. -/
def quartC0 : PTm 2 := qchU (var 1) (var 0) * eqb (qchR (var 1) (var 0)) (succ zero)
/-- `χ(c) = i`: `u(c) · [r(c) = j]`. -/
def quartC1 : PTm 2 := qchU (var 1) (var 0) * eqb (qchR (var 1) (var 0)) (qchJ (var 1))
/-- `χ(c) = −1`: `u(c) · [r(c) = p − 1]`. -/
def quartC2 : PTm 2 := qchU (var 1) (var 0) * eqb (qchR (var 1) (var 0)) (qchW2 (var 1))
/-- `χ(c) = −i`: `u(c) · [r(c) = p − j]`. -/
def quartC3 : PTm 2 := qchU (var 1) (var 0) * eqb (qchR (var 1) (var 0)) (qchW3 (var 1))

theorem inst2_quartC0 (c t : PTm k) : inst2 quartC0 c t = qchU t c * eqb (qchR t c) (succ zero) := by
  first
  | (simp [inst2, quartC0]; done)
  | (simp [inst2, quartC0, qchU, qchR, qchP]; done)
  | (simp only [inst2, quartC0, qchU, qchR, qchP, PTm.subst_mul, PTm.subst_monus, subst_eqb, subst_ex2,
      subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; done)

theorem inst2_quartC1 (c t : PTm k) : inst2 quartC1 c t = qchU t c * eqb (qchR t c) (qchJ t) := by
  first
  | (simp [inst2, quartC1]; done)
  | (simp [inst2, quartC1, qchU, qchR, qchP, qchJ]; done)
  | (simp only [inst2, quartC1, qchU, qchR, qchP, qchJ, PTm.subst_mul, PTm.subst_monus, subst_eqb,
      subst_ex2, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; done)

theorem inst2_quartC2 (c t : PTm k) : inst2 quartC2 c t = qchU t c * eqb (qchR t c) (qchW2 t) := by
  first
  | (simp [inst2, quartC2]; done)
  | (simp [inst2, quartC2, qchU, qchR, qchP, qchW2]; done)
  | (simp only [inst2, quartC2, qchU, qchR, qchP, qchW2, PTm.subst_mul, PTm.subst_monus, subst_eqb,
      subst_ex2, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; done)

theorem inst2_quartC3 (c t : PTm k) : inst2 quartC3 c t = qchU t c * eqb (qchR t c) (qchW3 t) := by
  first
  | (simp [inst2, quartC3]; done)
  | (simp [inst2, quartC3, qchU, qchR, qchP, qchJ, qchW3]; done)
  | (simp only [inst2, quartC3, qchU, qchR, qchP, qchJ, qchW3, PTm.subst_mul, PTm.subst_monus, subst_eqb,
      subst_ex2, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; done)

/-! ## Arithmetic modulo `P` -/

/-- `x < P` is its own remainder. -/
theorem qch_small {P x : PTm k} (hM : Γ ⊢[PRAAx] P ≐ succ (pred P)) (h : Γ ⊢[PRAAx] lt x P) :
    Γ ⊢[PRAAx] rem x P ≐ x :=
  Prf.andE₂ (Division.div_mod_of_lt hM h)

/-- `x + P A = w + P B` with `w < P` gives `x mod P = w`. -/
theorem qch_rem_val {P x w A B : PTm k} (hM : Γ ⊢[PRAAx] P ≐ succ (pred P)) (hw : Γ ⊢[PRAAx] lt w P)
    (h : Γ ⊢[PRAAx] x + P * A ≐ w + P * B) : Γ ⊢[PRAAx] rem x P ≐ w :=
  (Foundations.ChineseRemainder.rem_eq_of_eq hM h).eqTrans (qch_small hM hw)

theorem qch_succ_eq {P d : PTm k} (h : Γ ⊢[PRAAx] P ≐ succ zero + d) : Γ ⊢[PRAAx] P ≐ succ d := by
  ipra_lc natEq h

theorem qch_P_zero {m : PTm k} (h : Γ ⊢[PRAAx] m ≐ zero) :
    Γ ⊢[PRAAx] succ (two * (two * m)) ≐ succ zero := by
  ipra_lc 4 * natEq h

theorem qch_P_succ {m n : PTm k} (h : Γ ⊢[PRAAx] m ≐ succ n) :
    Γ ⊢[PRAAx] succ (two * (two * m)) ≐ succ two + succ (succ (two * (two * n))) := by
  ipra_lc 4 * natEq h

/-- `p = 2 (2m) + 1`, the shape of `HalfFactorialRoot.root_residue` with `h = 2m`. -/
theorem qch_hP (m : PTm k) : Γ ⊢[PRAAx] succ (two * (two * m)) ≐ two * (two * m) + one := by
  ipra_lc

theorem qch_shift_P (m : PTm k) : Syn.shift (qchP m) = qchP (Syn.shift m) := by
  first
  | (simp only [qchP, Syn.shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, PTm.subst_mul]; done)
  | (simp [qchP, Syn.shift]; done)
  | (simp [Syn.shift]; done)

theorem qch_shift_pm {p m : PTm k} (h : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ.map Fm.shift ⊢[PRAAx] Syn.shift p ≐ qchP (Syn.shift m) := by
  have s : Γ.map Fm.shift ⊢[PRAAx] Syn.shift p ≐ Syn.shift (qchP m) := Order.shift_eq h
  first
  | (rw [qch_shift_P] at s; exact s)
  | exact (qch_shift_P m) ▸ s
  | (simpa [Syn.shift] using s)

/-! ## The prime `p = 4m + 1` and the root `j` -/

theorem qch_hM {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] qchP m ≐ succ (pred (qchP m)) :=
  prime_eq_succ_pred hq

theorem qch_two {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) : Γ ⊢[PRAAx] le two (qchP m) :=
  AnalyticNumberTheory.Mobius.prime_two hq

theorem qch_lt_one {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] lt (succ zero) (qchP m) :=
  qch_two hq

/-- `p ≥ 3`: `m = 0` would give `p = 1`. -/
theorem qch_lt_two {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) : Γ ⊢[PRAAx] lt two (qchP m) := by
  have h2 : Γ ⊢[PRAAx] le two (qchP m) := qch_two hq
  refine .orE (zero_or_succ m) ?_ ?_
  · have h0 : ((m ≐ zero) :: Γ) ⊢[PRAAx] m ≐ zero := Prf.hyp0
    have e : ((m ≐ zero) :: Γ) ⊢[PRAAx] succ (two * (two * m)) ≐ succ zero := qch_P_zero h0
    exact not_succ_le_self (succ zero) _ (le_congr (.eqRefl _) e h2.wk)
  · have h0 : ((m ≐ succ (pred m)) :: Γ) ⊢[PRAAx] m ≐ succ (pred m) := Prf.hyp0
    exact le_of_eq_add (qch_P_succ h0)

/-- **`lem:root`** at `p = 4m + 1`: `0 < j < p` and `p ∣ j² + 1`. -/
theorem qch_root {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] lt zero (qchJ m) ⋏ (lt (qchJ m) (qchP m) ⋏ dvd (qchP m) (qchJ m * qchJ m + one)) :=
  DiophantineNumberTheory.HalfFactorialRoot.root_residue hq (qch_hP m) (par_double m)

theorem qch_J_pos {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) : Γ ⊢[PRAAx] lt zero (qchJ m) :=
  Prf.andE₁ (qch_root hq)

theorem qch_J_lt {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) : Γ ⊢[PRAAx] lt (qchJ m) (qchP m) :=
  Prf.andE₁ (Prf.andE₂ (qch_root hq))

theorem qch_hd {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] dvd (qchP m) (qchJ m * qchJ m + succ zero) :=
  Prf.andE₂ (Prf.andE₂ (qch_root hq))

/-- `j² + 1 = p K`. -/
theorem qch_eK {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] qchJ m * qchJ m + succ zero ≐
      qchP m * quo (qchJ m * qchJ m + succ zero) (qchP m) :=
  DiophantineNumberTheory.Coprime.eq_of_dvd' (qch_hM hq) (qch_hd hq)

/-- `p = (p − 1) + 1`. -/
theorem qch_e1 {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] qchP m ≐ succ (qchW2 m) :=
  qch_succ_eq (eq_add_of_le (le_of_lt (qch_lt_one hq)))

/-- `p = j + (p − j)`. -/
theorem qch_eJ {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] qchP m ≐ qchJ m + qchW3 m :=
  eq_add_of_le (le_of_lt (qch_J_lt hq))

theorem qch_W2_lt {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] lt (qchW2 m) (qchP m) :=
  le_congr (.eqRefl _) (qch_e1 hq).eqSymm (le_refl _)

theorem qch_w3_alg {P J J3 : PTm k} (eJ : Γ ⊢[PRAAx] P ≐ J + J3) (hJ : Γ ⊢[PRAAx] J ≐ succ (pred J)) :
    Γ ⊢[PRAAx] P ≐ succ J3 + pred J := by
  ipra_lc natEq eJ + natEq hJ

theorem qch_W3_lt {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] lt (qchW3 m) (qchP m) :=
  le_of_eq_add (qch_w3_alg (qch_eJ hq) (Common.pos_of_one_le (qch_J_pos hq)))

/-! ## The four values are distinct -/

theorem qch_two_absurd {P : PTm k} (φ : Fm PTm k) (hM : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (h3 : Γ ⊢[PRAAx] lt two P) (h : Γ ⊢[PRAAx] rem two P ≐ zero) : Γ ⊢[PRAAx] φ :=
  succ_ne_zero' φ ((qch_small hM h3).eqSymm.eqTrans h)

/-- `1 ≠ j`: otherwise `p ∣ 2`. -/
theorem qch_ne01g {P J : PTm k} (hM : Γ ⊢[PRAAx] P ≐ succ (pred P)) (h3 : Γ ⊢[PRAAx] lt two P)
    (hd : Γ ⊢[PRAAx] dvd P (J * J + succ zero)) : Γ ⊢[PRAAx] neg (succ zero ≐ J) := by
  refine .impI ?_
  let Δ : List (Fm PTm k) := (succ zero ≐ J) :: Γ
  have h : Δ ⊢[PRAAx] succ zero ≐ J := Prf.hyp0
  have e : Δ ⊢[PRAAx] J * J + succ zero ≐ two := by ipra_lc -(𝔞 J + 1) * natEq h
  have hdΔ : Δ ⊢[PRAAx] dvd P (J * J + succ zero) := hd.wk
  exact qch_two_absurd _ hM.wk h3.wk ((congrAp2 remF e.eqSymm (.eqRefl P)).eqTrans hdΔ)

/-- `j ≠ p − 1`: otherwise `j² + 1 ≡ 2`. -/
theorem qch_ne12g {P J P1 : PTm k} (hM : Γ ⊢[PRAAx] P ≐ succ (pred P)) (h3 : Γ ⊢[PRAAx] lt two P)
    (hd : Γ ⊢[PRAAx] dvd P (J * J + succ zero)) (e1 : Γ ⊢[PRAAx] P ≐ succ P1) :
    Γ ⊢[PRAAx] neg (J ≐ P1) := by
  refine .impI ?_
  let Δ : List (Fm PTm k) := (J ≐ P1) :: Γ
  have h : Δ ⊢[PRAAx] J ≐ P1 := Prf.hyp0
  have e1Δ : Δ ⊢[PRAAx] P ≐ succ P1 := e1.wk
  have c : Δ ⊢[PRAAx] J * J + succ zero + P * two ≐ two + P * P := by
    ipra_lc (𝔞 J + 𝔞 P1) * natEq h + (1 - 𝔞 P - 𝔞 P1) * natEq e1Δ
  have r : Δ ⊢[PRAAx] rem (J * J + succ zero) P ≐ rem two P :=
    Foundations.ChineseRemainder.rem_eq_of_eq hM.wk c
  have hdΔ : Δ ⊢[PRAAx] dvd P (J * J + succ zero) := hd.wk
  exact qch_two_absurd _ hM.wk h3.wk (r.eqSymm.eqTrans hdΔ)

/-- `1 ≠ p − 1`: otherwise `p = 2`. -/
theorem qch_ne02g {P P1 : PTm k} (h3 : Γ ⊢[PRAAx] lt two P) (e1 : Γ ⊢[PRAAx] P ≐ succ P1) :
    Γ ⊢[PRAAx] neg (succ zero ≐ P1) := by
  refine .impI ?_
  let Δ : List (Fm PTm k) := (succ zero ≐ P1) :: Γ
  have h : Δ ⊢[PRAAx] succ zero ≐ P1 := Prf.hyp0
  have e1Δ : Δ ⊢[PRAAx] P ≐ succ P1 := e1.wk
  have e : Δ ⊢[PRAAx] P ≐ two := by ipra_lc natEq e1Δ - natEq h
  exact lt_irrefl two _ (lt_congr (.eqRefl two) e h3.wk)

/-- `j ≠ p − j`: otherwise `p = 2j` is even. -/
theorem qch_ne13g {P J J3 m : PTm k} (hP : Γ ⊢[PRAAx] P ≐ two * (two * m) + one)
    (eJ : Γ ⊢[PRAAx] P ≐ J + J3) : Γ ⊢[PRAAx] neg (J ≐ J3) := by
  refine .impI ?_
  let Δ : List (Fm PTm k) := (J ≐ J3) :: Γ
  have h : Δ ⊢[PRAAx] J ≐ J3 := Prf.hyp0
  have hPΔ : Δ ⊢[PRAAx] P ≐ two * (two * m) + one := hP.wk
  have eJΔ : Δ ⊢[PRAAx] P ≐ J + J3 := eJ.wk
  have e : Δ ⊢[PRAAx] two * J ≐ two * (two * m) + one := by
    ipra_lc natEq hPΔ - natEq eJΔ + natEq h
  have z : Δ ⊢[PRAAx] zero ≐ one :=
    (par_double J).eqSymm.eqTrans ((congrAp1 parF e).eqTrans (par_double_succ (two * m)))
  exact succ_ne_zero' _ z.eqSymm

/-- `p − 1 ≠ p − j`: otherwise `j = 1`. -/
theorem qch_ne23g {P J P1 J3 : PTm k} (hM : Γ ⊢[PRAAx] P ≐ succ (pred P)) (h3 : Γ ⊢[PRAAx] lt two P)
    (hd : Γ ⊢[PRAAx] dvd P (J * J + succ zero)) (e1 : Γ ⊢[PRAAx] P ≐ succ P1)
    (eJ : Γ ⊢[PRAAx] P ≐ J + J3) : Γ ⊢[PRAAx] neg (P1 ≐ J3) := by
  refine .impI ?_
  let Δ : List (Fm PTm k) := (P1 ≐ J3) :: Γ
  have h : Δ ⊢[PRAAx] P1 ≐ J3 := Prf.hyp0
  have e1Δ : Δ ⊢[PRAAx] P ≐ succ P1 := e1.wk
  have eJΔ : Δ ⊢[PRAAx] P ≐ J + J3 := eJ.wk
  have e : Δ ⊢[PRAAx] J ≐ succ zero := by ipra_lc natEq e1Δ - natEq eJΔ + natEq h
  exact .impE (qch_ne01g hM h3 hd).wk e.eqSymm

/-- `1 ≠ p − j`: otherwise `j = p − 1`. -/
theorem qch_ne03g {P J P1 J3 : PTm k} (hM : Γ ⊢[PRAAx] P ≐ succ (pred P)) (h3 : Γ ⊢[PRAAx] lt two P)
    (hd : Γ ⊢[PRAAx] dvd P (J * J + succ zero)) (e1 : Γ ⊢[PRAAx] P ≐ succ P1)
    (eJ : Γ ⊢[PRAAx] P ≐ J + J3) : Γ ⊢[PRAAx] neg (succ zero ≐ J3) := by
  refine .impI ?_
  let Δ : List (Fm PTm k) := (succ zero ≐ J3) :: Γ
  have h : Δ ⊢[PRAAx] succ zero ≐ J3 := Prf.hyp0
  have e1Δ : Δ ⊢[PRAAx] P ≐ succ P1 := e1.wk
  have eJΔ : Δ ⊢[PRAAx] P ≐ J + J3 := eJ.wk
  have e : Δ ⊢[PRAAx] J ≐ P1 := by ipra_lc natEq e1Δ - natEq eJΔ + natEq h
  exact .impE (qch_ne12g hM h3 hd e1).wk e

theorem qch_ne01 {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] neg (succ zero ≐ qchJ m) :=
  qch_ne01g (qch_hM hq) (qch_lt_two hq) (qch_hd hq)

theorem qch_ne02 {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] neg (succ zero ≐ qchW2 m) :=
  qch_ne02g (qch_lt_two hq) (qch_e1 hq)

theorem qch_ne03 {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] neg (succ zero ≐ qchW3 m) :=
  qch_ne03g (qch_hM hq) (qch_lt_two hq) (qch_hd hq) (qch_e1 hq) (qch_eJ hq)

theorem qch_ne12 {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] neg (qchJ m ≐ qchW2 m) :=
  qch_ne12g (qch_hM hq) (qch_lt_two hq) (qch_hd hq) (qch_e1 hq)

theorem qch_ne13 {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] neg (qchJ m ≐ qchW3 m) :=
  qch_ne13g (qch_hP m) (qch_eJ hq)

theorem qch_ne23 {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] neg (qchW2 m ≐ qchW3 m) :=
  qch_ne23g (qch_hM hq) (qch_lt_two hq) (qch_hd hq) (qch_e1 hq) (qch_eJ hq)

/-! ## Bits -/

/-- `u = 1` and `r = w` give `u · [r = w] = 1`. -/
theorem qch_bit1 {u r w : PTm k} (hu : Γ ⊢[PRAAx] u ≐ succ zero) (h : Γ ⊢[PRAAx] r ≐ w) :
    Γ ⊢[PRAAx] u * eqb r w ≐ succ zero :=
  (congrMul hu (eqb_of_eq h)).eqTrans (one_mul _)

/-- `r = w` and `w ≠ w'` give `u · [r = w'] = 0`. -/
theorem qch_bit0 {u r w w' : PTm k} (h : Γ ⊢[PRAAx] r ≐ w) (hne : Γ ⊢[PRAAx] neg (w ≐ w')) :
    Γ ⊢[PRAAx] u * eqb r w' ≐ zero :=
  mul_eq_zero_of_right (eqb_of_ne (.impI (.impE hne.wk (h.wk.eqSymm.eqTrans Prf.hyp0))))

/-! ## Target 2: the values at `1 mod p` (`h10 … h13`) -/

theorem qch_one_c {p m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] rem (succ zero) p ≐ succ zero :=
  (congrAp2 remF (.eqRefl (succ zero)) hpm).eqTrans (qch_small (qch_hM hq) (qch_lt_one hq))

/-- `1 mod p` is a unit. -/
theorem qch_one_u {p m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] qchU m (rem (succ zero) p) ≐ succ zero :=
  eqb_of_eq ((DiophantineNumberTheory.QuarticStep.congrGcd (qch_one_c hq hpm) (.eqRefl (qchP m))).eqTrans
    (AnalyticNumberTheory.PowerResidue.gcd_one_left (qchP m)))

/-- `r(1 mod p) = 1^m mod p = 1`. -/
theorem qch_one_r {p m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] qchR m (rem (succ zero) p) ≐ succ zero :=
  (congrAp2 remF ((congrAp2 powF (.eqRefl m) (qch_one_c hq hpm)).eqTrans (pw_base_one m))
    (.eqRefl (qchP m))).eqTrans
    (qch_small (qch_hM hq) (qch_lt_one hq))

/-- `h10`: `c₀(1 mod p) = 1`. -/
theorem quart_one0 {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] inst2 quartC0 (rem (succ zero) p) m ≐ succ zero := by
  rw [inst2_quartC0]
  have hq : Γ ⊢[PRAAx] Primes.prime (qchP m) := AnalyticNumberTheory.Valuation.prime_congr hpm hp
  exact qch_bit1 (qch_one_u hq hpm) (qch_one_r hq hpm)

/-- `h11`: `c₁(1 mod p) = 0`. -/
theorem quart_one1 {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] inst2 quartC1 (rem (succ zero) p) m ≐ zero := by
  rw [inst2_quartC1]
  have hq : Γ ⊢[PRAAx] Primes.prime (qchP m) := AnalyticNumberTheory.Valuation.prime_congr hpm hp
  exact qch_bit0 (qch_one_r hq hpm) (qch_ne01 hq)

/-- `h12`: `c₂(1 mod p) = 0`. -/
theorem quart_one2 {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] inst2 quartC2 (rem (succ zero) p) m ≐ zero := by
  rw [inst2_quartC2]
  have hq : Γ ⊢[PRAAx] Primes.prime (qchP m) := AnalyticNumberTheory.Valuation.prime_congr hpm hp
  exact qch_bit0 (qch_one_r hq hpm) (qch_ne02 hq)

/-- `h13`: `c₃(1 mod p) = 0`. -/
theorem quart_one3 {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] inst2 quartC3 (rem (succ zero) p) m ≐ zero := by
  rw [inst2_quartC3]
  have hq : Γ ⊢[PRAAx] Primes.prime (qchP m) := AnalyticNumberTheory.Valuation.prime_congr hpm hp
  exact qch_bit0 (qch_one_r hq hpm) (qch_ne03 hq)

/-! ## Target 1: `r` takes one of the four values at a unit (`hb`) -/

/-- A unit modulo `P ≥ 2` is not a multiple of `P`. -/
theorem qch_ndvd {P x : PTm k} (hp2 : Γ ⊢[PRAAx] le two P) (hM : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (hx : Γ ⊢[PRAAx] gcd x P ≐ succ zero) : Γ ⊢[PRAAx] neg (dvd P x) := by
  refine .impI ?_
  have h0 : ((dvd P x) :: Γ) ⊢[PRAAx] rem x P ≐ zero := Prf.hyp0
  have g : ((dvd P x) :: Γ) ⊢[PRAAx] gcd zero P ≐ one :=
    (DiophantineNumberTheory.QuarticStep.congrGcd h0.eqSymm (.eqRefl P)).eqTrans
      ((AnalyticNumberTheory.Multiplicative.gcd_rem hM.wk x).eqTrans hx.wk)
  exact AnalyticNumberTheory.Euler.not_one_zero hp2.wk _ (.orI₁ g)

/-- Fermat: `r(x)⁴ ≡ x^{p−1} ≡ 1` for a unit `x`. -/
theorem qch_fourth {m x : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m))
    (hx : Γ ⊢[PRAAx] gcd x (qchP m) ≐ succ zero) :
    Γ ⊢[PRAAx] rem (qchR m x * qchR m x * (qchR m x * qchR m x)) (qchP m) ≐ succ zero := by
  have hM : Γ ⊢[PRAAx] qchP m ≐ succ (pred (qchP m)) := qch_hM hq
  have hna : Γ ⊢[PRAAx] neg (dvd (qchP m) x) := qch_ndvd (qch_two hq) hM hx
  have f : Γ ⊢[PRAAx] rem (pw x (pred (qchP m))) (qchP m) ≐ rem one (qchP m) :=
    AnalyticNumberTheory.RSA.fermat_unit_at hq hna
  have ep : Γ ⊢[PRAAx] pred (qchP m) ≐ two * (two * m) := pred_succ _
  have e4 : Γ ⊢[PRAAx] pw x (pred (qchP m)) ≐ pw x m * pw x m * (pw x m * pw x m) :=
    (congrAp2 powF ep (.eqRefl x)).eqTrans ((Common.pw_double x (two * m)).eqTrans
      (congrMul (Common.pw_double x m) (Common.pw_double x m)))
  have r : Γ ⊢[PRAAx] rem (pw x m) (qchP m) ≐ rem (qchR m x) (qchP m) := (rem_rem' (pw x m) hM).eqSymm
  have r2 : Γ ⊢[PRAAx] rem (pw x m * pw x m) (qchP m) ≐ rem (qchR m x * qchR m x) (qchP m) :=
    rem_mul_congr hM r r
  have r4 : Γ ⊢[PRAAx] rem (pw x m * pw x m * (pw x m * pw x m)) (qchP m) ≐
      rem (qchR m x * qchR m x * (qchR m x * qchR m x)) (qchP m) :=
    rem_mul_congr hM r2 r2
  have one_r : Γ ⊢[PRAAx] rem one (qchP m) ≐ succ zero := qch_small hM (qch_lt_one hq)
  exact r4.eqSymm.eqTrans ((congrAp2 remF e4 (.eqRefl (qchP m))).eqSymm.eqTrans (f.eqTrans one_r))

/-- `P ∣ s + c`, `P = c + d` and `s, d < P` give `s = d`. -/
theorem qch_root_of_dvd {P s c d : PTm k} (hM : Γ ⊢[PRAAx] P ≐ succ (pred P)) (hs : Γ ⊢[PRAAx] lt s P)
    (hd : Γ ⊢[PRAAx] lt d P) (e : Γ ⊢[PRAAx] P ≐ c + d) (h : Γ ⊢[PRAAx] dvd P (s + c)) :
    Γ ⊢[PRAAx] s ≐ d := by
  have w : Γ ⊢[PRAAx] s + c ≐ P * quo (s + c) P := DiophantineNumberTheory.Coprime.eq_of_dvd' hM h
  have e2 : Γ ⊢[PRAAx] s + P * succ zero ≐ d + P * quo (s + c) P := by ipra_lc natEq w + natEq e
  have r : Γ ⊢[PRAAx] rem s P ≐ rem d P := Foundations.ChineseRemainder.rem_eq_of_eq hM e2
  exact (qch_small hM hs).eqSymm.eqTrans (r.eqTrans (qch_small hM hd))

/-- The four cases, from `s⁴ ≡ 1`: `p ∣ (s + (p − 1))(s + (p − j))(s + 1)(s + j)`, then Euclid's lemma. -/
theorem qch_cases_gen {P J P1 J3 K s : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime P)
    (hM : Γ ⊢[PRAAx] P ≐ succ (pred P)) (h1 : Γ ⊢[PRAAx] lt (succ zero) P) (hJ : Γ ⊢[PRAAx] lt J P)
    (hP1 : Γ ⊢[PRAAx] lt P1 P) (hJ3 : Γ ⊢[PRAAx] lt J3 P) (hs : Γ ⊢[PRAAx] lt s P)
    (e1 : Γ ⊢[PRAAx] P ≐ succ P1) (eJ : Γ ⊢[PRAAx] P ≐ J + J3)
    (eK : Γ ⊢[PRAAx] J * J + succ zero ≐ P * K)
    (hf : Γ ⊢[PRAAx] rem (s * s * (s * s)) P ≐ succ zero) :
    Γ ⊢[PRAAx] (((s ≐ succ zero) ⋎ (s ≐ J)) ⋎ (s ≐ P1)) ⋎ (s ≐ J3) := by
  have es : Γ ⊢[PRAAx] s * s * (s * s) ≐ P * quo (s * s * (s * s)) P + succ zero :=
    (Prf.andE₁ (div_mod_at (x := s * s * (s * s)) hM)).eqTrans (congrAdd (.eqRefl _) hf)
  have c : Γ ⊢[PRAAx] (s + P1) * (s + J3) * (s + succ zero) * (s + J) +
      P * (J + K * P * s + K * P + K * (s * s)) ≐
      zero + P * (J * P * s + J * P + J * (s * s) + K + P * (s * s) + P * s +
        quo (s * s * (s * s)) P + two * (s * (s * s)) + s * s + succ zero) := by
    ipra_lc natEq es - (𝔞 J + 𝔞 s) * (𝔞 J3 + 𝔞 s) * (𝔞 s + 1) * natEq e1 -
      (𝔞 J + 𝔞 s) * (𝔞 s + 1) * (𝔞 P + 𝔞 s - 1) * natEq eJ - (𝔞 s + 1) * (𝔞 P + 𝔞 s - 1) * natEq eK
  have hd : Γ ⊢[PRAAx] dvd P ((s + P1) * (s + J3) * (s + succ zero) * (s + J)) :=
    (Foundations.ChineseRemainder.rem_eq_of_eq hM c).eqTrans (qch_small hM (Order.zero_lt_of_eq_succ hM))
  have f0 : Γ ⊢[PRAAx] P ≐ P1 + succ zero := by ipra_lc natEq e1
  have f1 : Γ ⊢[PRAAx] P ≐ J3 + J := by ipra_lc natEq eJ
  have f2 : Γ ⊢[PRAAx] P ≐ succ zero + P1 := by ipra_lc natEq e1
  refine .orE (euclid_lemma_at hp hd) ?_ ?_
  · refine .orE (euclid_lemma_at hp.wk Prf.hyp0) ?_ ?_
    · refine .orE (euclid_lemma_at hp.wk.wk Prf.hyp0) ?_ ?_
      · exact .orI₁ (.orI₁ (.orI₁ (qch_root_of_dvd hM.wk.wk.wk hs.wk.wk.wk h1.wk.wk.wk f0.wk.wk.wk Prf.hyp0)))
      · exact .orI₁ (.orI₁ (.orI₂ (qch_root_of_dvd hM.wk.wk.wk hs.wk.wk.wk hJ.wk.wk.wk f1.wk.wk.wk Prf.hyp0)))
    · exact .orI₁ (.orI₂ (qch_root_of_dvd hM.wk.wk hs.wk.wk hP1.wk.wk f2.wk.wk Prf.hyp0))
  · exact .orI₂ (qch_root_of_dvd hM.wk hs.wk hJ3.wk eJ.wk Prf.hyp0)

/-- **`quart_four_cases`**: for a unit `x`, `r(x) ∈ {1, j, p − 1, p − j}`. -/
theorem quart_four_cases {m x : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m))
    (hx : Γ ⊢[PRAAx] gcd x (qchP m) ≐ succ zero) :
    Γ ⊢[PRAAx] (((qchR m x ≐ succ zero) ⋎ (qchR m x ≐ qchJ m)) ⋎ (qchR m x ≐ qchW2 m)) ⋎
      (qchR m x ≐ qchW3 m) :=
  qch_cases_gen hq (qch_hM hq) (qch_lt_one hq) (qch_J_lt hq) (qch_W2_lt hq) (qch_W3_lt hq)
    (AnalyticNumberTheory.Multiplicative.rem_lt' (qch_hM hq) _) (qch_e1 hq) (qch_eJ hq) (qch_eK hq)
    (qch_fourth hq hx)

theorem qch_sum_zero {u E0 E1 E2 E3 : PTm k} (h0 : Γ ⊢[PRAAx] u ≐ zero) :
    Γ ⊢[PRAAx] u * E0 + u * E1 + u * E2 + u * E3 ≐ zero := by
  ipra_lc (𝔞 E0 + 𝔞 E1 + 𝔞 E2 + 𝔞 E3) * natEq h0

theorem qch_le_one {X0 X1 X2 X3 d0 d1 d2 d3 : PTm k} (h0 : Γ ⊢[PRAAx] X0 ≐ d0) (h1 : Γ ⊢[PRAAx] X1 ≐ d1)
    (h2 : Γ ⊢[PRAAx] X2 ≐ d2) (h3 : Γ ⊢[PRAAx] X3 ≐ d3) (hd : Γ ⊢[PRAAx] d0 + d1 + d2 + d3 ≐ succ zero) :
    Γ ⊢[PRAAx] le (X0 + X1 + X2 + X3) (succ zero) :=
  le_congr ((congrAdd (congrAdd (congrAdd h0 h1) h2) h3).eqTrans hd).eqSymm (.eqRefl _) (le_refl _)

/-- The bound from the case split: at most one of the four bits is `1`. -/
theorem qch_bound_gen {u r W0 W1 W2 W3 : PTm k} (hux : Γ ⊢[PRAAx] (u ≐ zero) ⋎ (u ≐ succ zero))
    (hc : Γ ⊢[PRAAx] (u ≐ succ zero) ⟶ ((((r ≐ W0) ⋎ (r ≐ W1)) ⋎ (r ≐ W2)) ⋎ (r ≐ W3)))
    (n01 : Γ ⊢[PRAAx] neg (W0 ≐ W1)) (n02 : Γ ⊢[PRAAx] neg (W0 ≐ W2)) (n03 : Γ ⊢[PRAAx] neg (W0 ≐ W3))
    (n12 : Γ ⊢[PRAAx] neg (W1 ≐ W2)) (n13 : Γ ⊢[PRAAx] neg (W1 ≐ W3)) (n23 : Γ ⊢[PRAAx] neg (W2 ≐ W3)) :
    Γ ⊢[PRAAx] le (u * eqb r W0 + u * eqb r W1 + u * eqb r W2 + u * eqb r W3) (succ zero) := by
  refine .orE hux ?_ ?_
  · have h0 : ((u ≐ zero) :: Γ) ⊢[PRAAx] u ≐ zero := Prf.hyp0
    exact le_congr (qch_sum_zero h0).eqSymm (.eqRefl _) (zero_le (succ zero))
  · let Δ : List (Fm PTm k) := (u ≐ succ zero) :: Γ
    have h1 : Δ ⊢[PRAAx] u ≐ succ zero := Prf.hyp0
    have m01 : Δ ⊢[PRAAx] neg (W0 ≐ W1) := n01.wk
    have m02 : Δ ⊢[PRAAx] neg (W0 ≐ W2) := n02.wk
    have m03 : Δ ⊢[PRAAx] neg (W0 ≐ W3) := n03.wk
    have m12 : Δ ⊢[PRAAx] neg (W1 ≐ W2) := n12.wk
    have m13 : Δ ⊢[PRAAx] neg (W1 ≐ W3) := n13.wk
    have m23 : Δ ⊢[PRAAx] neg (W2 ≐ W3) := n23.wk
    refine .orE (.impE hc.wk h1) ?_ ?_
    · refine .orE Prf.hyp0 ?_ ?_
      · refine .orE Prf.hyp0 ?_ ?_
        · exact qch_le_one (qch_bit1 h1.wk.wk.wk Prf.hyp0) (qch_bit0 Prf.hyp0 m01.wk.wk.wk)
            (qch_bit0 Prf.hyp0 m02.wk.wk.wk) (qch_bit0 Prf.hyp0 m03.wk.wk.wk) (by ipra_lc)
        · exact qch_le_one (qch_bit0 Prf.hyp0 (Order.ne_symm m01.wk.wk.wk)) (qch_bit1 h1.wk.wk.wk Prf.hyp0)
            (qch_bit0 Prf.hyp0 m12.wk.wk.wk) (qch_bit0 Prf.hyp0 m13.wk.wk.wk) (by ipra_lc)
      · exact qch_le_one (qch_bit0 Prf.hyp0 (Order.ne_symm m02.wk.wk))
          (qch_bit0 Prf.hyp0 (Order.ne_symm m12.wk.wk)) (qch_bit1 h1.wk.wk Prf.hyp0)
          (qch_bit0 Prf.hyp0 m23.wk.wk) (by ipra_lc)
    · exact qch_le_one (qch_bit0 Prf.hyp0 (Order.ne_symm m03.wk)) (qch_bit0 Prf.hyp0 (Order.ne_symm m13.wk))
        (qch_bit0 Prf.hyp0 (Order.ne_symm m23.wk)) (qch_bit1 h1.wk Prf.hyp0) (by ipra_lc)

theorem qch_bound_at {m c : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] le (inst2 quartC0 c m + inst2 quartC1 c m + inst2 quartC2 c m + inst2 quartC3 c m)
      (succ zero) := by
  simp only [inst2_quartC0, inst2_quartC1, inst2_quartC2, inst2_quartC3]
  exact qch_bound_gen (Common.eqb_zero_or_one _ _) (.impI (quart_four_cases hq.wk (Common.eq_of_eqb Prf.hyp0)))
    (qch_ne01 hq) (qch_ne02 hq) (qch_ne03 hq) (qch_ne12 hq) (qch_ne13 hq) (qch_ne23 hq)

/-- `hb`: `c₀ + c₁ + c₂ + c₃ ≤ 1`. -/
theorem quart_bound {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift p) ⟶
      le (inst2 quartC0 (var 0) (Syn.shift m) + inst2 quartC1 (var 0) (Syn.shift m) +
        inst2 quartC2 (var 0) (Syn.shift m) + inst2 quartC3 (var 0) (Syn.shift m)) (succ zero)) := by
  have hq : Γ.map Fm.shift ⊢[PRAAx] Primes.prime (qchP (Syn.shift m)) :=
    AnalyticNumberTheory.Valuation.prime_congr (qch_shift_pm hpm) (AnalyticNumberTheory.Fermat.prime_shift hp)
  exact .allI (.impI (qch_bound_at hq.wk))

/-! ## Target 3: multiplicativity (`hm0 … hm3`) -/

/-! ### The multiplication table `w_a w_b ≡ w_{a+b}` -/

theorem qch_a11 {P J P1 K : PTm k} (e1 : Γ ⊢[PRAAx] P ≐ succ P1) (eK : Γ ⊢[PRAAx] J * J + succ zero ≐ P * K) :
    Γ ⊢[PRAAx] J * J + P * succ zero ≐ P1 + P * K := by
  ipra_lc natEq e1 + natEq eK

theorem qch_a12 {P J P1 J3 : PTm k} (e1 : Γ ⊢[PRAAx] P ≐ succ P1) (eJ : Γ ⊢[PRAAx] P ≐ J + J3) :
    Γ ⊢[PRAAx] J * P1 + P * succ zero ≐ J3 + P * J := by
  ipra_lc natEq eJ - 𝔞 J * natEq e1

theorem qch_a13 {P J J3 K : PTm k} (eJ : Γ ⊢[PRAAx] P ≐ J + J3) (eK : Γ ⊢[PRAAx] J * J + succ zero ≐ P * K) :
    Γ ⊢[PRAAx] J * J3 + P * K ≐ succ zero + P * J := by
  ipra_lc -natEq eK - 𝔞 J * natEq eJ

theorem qch_a21 {P J P1 J3 : PTm k} (e1 : Γ ⊢[PRAAx] P ≐ succ P1) (eJ : Γ ⊢[PRAAx] P ≐ J + J3) :
    Γ ⊢[PRAAx] P1 * J + P * succ zero ≐ J3 + P * J := by
  ipra_lc natEq eJ - 𝔞 J * natEq e1

theorem qch_a22 {P P1 : PTm k} (e1 : Γ ⊢[PRAAx] P ≐ succ P1) :
    Γ ⊢[PRAAx] P1 * P1 + P * two ≐ succ zero + P * P := by
  ipra_lc (1 - 𝔞 P - 𝔞 P1) * natEq e1

theorem qch_a23 {P J P1 J3 : PTm k} (e1 : Γ ⊢[PRAAx] P ≐ succ P1) (eJ : Γ ⊢[PRAAx] P ≐ J + J3) :
    Γ ⊢[PRAAx] P1 * J3 + P * (J + succ zero) ≐ J + P * P := by
  ipra_lc (1 - 𝔞 P) * natEq eJ - 𝔞 J3 * natEq e1

theorem qch_a31 {P J J3 K : PTm k} (eJ : Γ ⊢[PRAAx] P ≐ J + J3) (eK : Γ ⊢[PRAAx] J * J + succ zero ≐ P * K) :
    Γ ⊢[PRAAx] J3 * J + P * K ≐ succ zero + P * J := by
  ipra_lc -natEq eK - 𝔞 J * natEq eJ

theorem qch_a32 {P J P1 J3 : PTm k} (e1 : Γ ⊢[PRAAx] P ≐ succ P1) (eJ : Γ ⊢[PRAAx] P ≐ J + J3) :
    Γ ⊢[PRAAx] J3 * P1 + P * (J + succ zero) ≐ J + P * P := by
  ipra_lc (1 - 𝔞 P) * natEq eJ - 𝔞 J3 * natEq e1

theorem qch_a33 {P J P1 J3 K : PTm k} (e1 : Γ ⊢[PRAAx] P ≐ succ P1) (eJ : Γ ⊢[PRAAx] P ≐ J + J3)
    (eK : Γ ⊢[PRAAx] J * J + succ zero ≐ P * K) :
    Γ ⊢[PRAAx] J3 * J3 + P * (two * J + succ zero) ≐ P1 + P * (K + P) := by
  ipra_lc natEq e1 + (𝔞 J - 𝔞 J3 - 𝔞 P) * natEq eJ + natEq eK

theorem qch_t0 {m w : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hw : Γ ⊢[PRAAx] lt w (qchP m)) :
    Γ ⊢[PRAAx] rem (succ zero * w) (qchP m) ≐ w :=
  (congrAp2 remF (one_mul w) (.eqRefl (qchP m))).eqTrans (qch_small (qch_hM hq) hw)

theorem qch_tx0 {m w : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hw : Γ ⊢[PRAAx] lt w (qchP m)) :
    Γ ⊢[PRAAx] rem (w * succ zero) (qchP m) ≐ w :=
  (congrAp2 remF (Common.mul_one_right w) (.eqRefl (qchP m))).eqTrans (qch_small (qch_hM hq) hw)

theorem qch_t11 {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] rem (qchJ m * qchJ m) (qchP m) ≐ qchW2 m :=
  qch_rem_val (qch_hM hq) (qch_W2_lt hq) (qch_a11 (qch_e1 hq) (qch_eK hq))

theorem qch_t12 {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] rem (qchJ m * qchW2 m) (qchP m) ≐ qchW3 m :=
  qch_rem_val (qch_hM hq) (qch_W3_lt hq) (qch_a12 (qch_e1 hq) (qch_eJ hq))

theorem qch_t13 {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] rem (qchJ m * qchW3 m) (qchP m) ≐ succ zero :=
  qch_rem_val (qch_hM hq) (qch_lt_one hq) (qch_a13 (qch_eJ hq) (qch_eK hq))

theorem qch_t21 {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] rem (qchW2 m * qchJ m) (qchP m) ≐ qchW3 m :=
  qch_rem_val (qch_hM hq) (qch_W3_lt hq) (qch_a21 (qch_e1 hq) (qch_eJ hq))

theorem qch_t22 {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] rem (qchW2 m * qchW2 m) (qchP m) ≐ succ zero :=
  qch_rem_val (qch_hM hq) (qch_lt_one hq) (qch_a22 (qch_e1 hq))

theorem qch_t23 {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] rem (qchW2 m * qchW3 m) (qchP m) ≐ qchJ m :=
  qch_rem_val (qch_hM hq) (qch_J_lt hq) (qch_a23 (qch_e1 hq) (qch_eJ hq))

theorem qch_t31 {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] rem (qchW3 m * qchJ m) (qchP m) ≐ succ zero :=
  qch_rem_val (qch_hM hq) (qch_lt_one hq) (qch_a31 (qch_eJ hq) (qch_eK hq))

theorem qch_t32 {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] rem (qchW3 m * qchW2 m) (qchP m) ≐ qchJ m :=
  qch_rem_val (qch_hM hq) (qch_J_lt hq) (qch_a32 (qch_e1 hq) (qch_eJ hq))

theorem qch_t33 {m : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] rem (qchW3 m * qchW3 m) (qchP m) ≐ qchW2 m :=
  qch_rem_val (qch_hM hq) (qch_W2_lt hq) (qch_a33 (qch_e1 hq) (qch_eJ hq) (qch_eK hq))

/-! ### Multiplication by `w_a` is injective on residues -/

/-- `[a = b] = [c = d]` from `a = b ↔ c = d`. -/
theorem qch_eqb_iff {a b c d : PTm k} (h1 : Γ ⊢[PRAAx] (a ≐ b) ⟶ (c ≐ d))
    (h2 : Γ ⊢[PRAAx] (c ≐ d) ⟶ (a ≐ b)) : Γ ⊢[PRAAx] eqb a b ≐ eqb c d := by
  refine .orE (eq_or_ne a b) ?_ ?_
  · have h0 : ((a ≐ b) :: Γ) ⊢[PRAAx] a ≐ b := Prf.hyp0
    exact (eqb_of_eq h0).eqTrans (eqb_of_eq (.impE h1.wk h0)).eqSymm
  · have h0 : (neg (a ≐ b) :: Γ) ⊢[PRAAx] neg (a ≐ b) := Prf.hyp0
    have hn : (neg (a ≐ b) :: Γ) ⊢[PRAAx] neg (c ≐ d) := .impI (.impE h0.wk (.impE h2.wk.wk Prf.hyp0))
    exact (eqb_of_ne h0).eqTrans (eqb_of_ne hn).eqSymm

/-- With `w v ≡ z`, `w' w ≡ 1`, `w' z ≡ v`: `[w s mod P = z] = [s = v]` for `s < P`. -/
theorem qch_inj {P w w' v z s : PTm k} (hM : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (h1 : Γ ⊢[PRAAx] lt (succ zero) P) (hv : Γ ⊢[PRAAx] lt v P) (hs : Γ ⊢[PRAAx] lt s P)
    (t1 : Γ ⊢[PRAAx] rem (w * v) P ≐ z) (t2 : Γ ⊢[PRAAx] rem (w' * w) P ≐ succ zero)
    (t3 : Γ ⊢[PRAAx] rem (w' * z) P ≐ v) :
    Γ ⊢[PRAAx] eqb (rem (w * s) P) z ≐ eqb s v := by
  refine qch_eqb_iff ?_ ?_
  · refine .impI ?_
    let Δ : List (Fm PTm k) := (rem (w * s) P ≐ z) :: Γ
    have h0 : Δ ⊢[PRAAx] rem (w * s) P ≐ z := Prf.hyp0
    have hMΔ : Δ ⊢[PRAAx] P ≐ succ (pred P) := hM.wk
    have a1 : Δ ⊢[PRAAx] s ≐ rem (succ zero * s) P :=
      (qch_small hMΔ hs.wk).eqSymm.eqTrans (congrAp2 remF (one_mul s).eqSymm (.eqRefl P))
    have a2 : Δ ⊢[PRAAx] rem (succ zero * s) P ≐ rem (w' * w * s) P :=
      rem_mul_congr hMΔ ((qch_small hMΔ h1.wk).eqTrans t2.wk.eqSymm) (.eqRefl _)
    have a3 : Δ ⊢[PRAAx] w' * w * s ≐ w' * (w * s) := by ipra_lc
    have a4 : Δ ⊢[PRAAx] rem (w' * (w * s)) P ≐ rem (w' * rem (w * s) P) P :=
      rem_mul_congr hMΔ (.eqRefl _) (rem_rem' (w * s) hMΔ).eqSymm
    have a5 : Δ ⊢[PRAAx] rem (w' * rem (w * s) P) P ≐ v :=
      (congrAp2 remF (congrMul (.eqRefl w') h0) (.eqRefl P)).eqTrans t3.wk
    exact a1.eqTrans (a2.eqTrans ((congrAp2 remF a3 (.eqRefl P)).eqTrans (a4.eqTrans a5)))
  · refine .impI ?_
    have h0 : ((s ≐ v) :: Γ) ⊢[PRAAx] s ≐ v := Prf.hyp0
    exact (congrAp2 remF (congrMul (.eqRefl w) h0) (.eqRefl P)).eqTrans t1.wk

/-! ### The reading at `x y mod p` -/

/-- The unit bit is multiplicative. -/
theorem qch_unit_mul {p m x y : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] qchU m (rem (x * y) p) ≐ qchU m x * qchU m y :=
  (Common.congrEqb (DiophantineNumberTheory.QuarticStep.congrGcd (congrAp2 remF (.eqRefl (x * y)) hpm)
    (.eqRefl (qchP m))) (.eqRefl (succ zero))).eqTrans (qc_prin_bit (x := x) (y := y) (qch_hM hq))

/-- `r(x y mod p) = (r(x) r(y)) mod p`. -/
theorem qch_r_mul {p m x y : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] qchR m (rem (x * y) p) ≐ rem (qchR m x * qchR m y) (qchP m) := by
  have hM : Γ ⊢[PRAAx] qchP m ≐ succ (pred (qchP m)) := qch_hM hq
  have e1 : Γ ⊢[PRAAx] qchR m (rem (x * y) p) ≐ rem (pw (rem (x * y) (qchP m)) m) (qchP m) :=
    congrAp2 remF (congrAp2 powF (.eqRefl m) (congrAp2 remF (.eqRefl (x * y)) hpm)) (.eqRefl (qchP m))
  have e2 : Γ ⊢[PRAAx] rem (pw (rem (x * y) (qchP m)) m) (qchP m) ≐ rem (pw (x * y) m) (qchP m) :=
    Foundations.ChineseRemainder.rem_pow_congr hM (rem_rem' (x * y) hM) m
  have e3 : Γ ⊢[PRAAx] rem (pw (x * y) m) (qchP m) ≐ rem (pw x m * pw y m) (qchP m) :=
    congrAp2 remF (pw_mul_bases x y m) (.eqRefl (qchP m))
  have e4 : Γ ⊢[PRAAx] rem (pw x m * pw y m) (qchP m) ≐ rem (qchR m x * qchR m y) (qchP m) :=
    rem_mul_rems (pw x m) (pw y m) hM
  exact e1.eqTrans (e2.eqTrans (e3.eqTrans e4))

/-- The leaf `r(x) = w_a`: `[r(x y mod p) = w_k] = [r(y) = w_{k−a}]`, from three table entries. -/
theorem qch_leaf {p m x y w w' v z : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m))
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m) (hv : Γ ⊢[PRAAx] lt v (qchP m))
    (t1 : Γ ⊢[PRAAx] rem (w * v) (qchP m) ≐ z) (t2 : Γ ⊢[PRAAx] rem (w' * w) (qchP m) ≐ succ zero)
    (t3 : Γ ⊢[PRAAx] rem (w' * z) (qchP m) ≐ v) :
    Γ ⊢[PRAAx] (qchR m x ≐ w) ⟶ (eqb (qchR m (rem (x * y) p)) z ≐ eqb (qchR m y) v) := by
  have hM : Γ ⊢[PRAAx] qchP m ≐ succ (pred (qchP m)) := qch_hM hq
  have hi : Γ ⊢[PRAAx] eqb (rem (w * qchR m y) (qchP m)) z ≐ eqb (qchR m y) v :=
    qch_inj hM (qch_lt_one hq) hv (AnalyticNumberTheory.Multiplicative.rem_lt' hM (pw y m)) t1 t2 t3
  have hr : Γ ⊢[PRAAx] qchR m (rem (x * y) p) ≐ rem (qchR m x * qchR m y) (qchP m) := qch_r_mul hq hpm
  refine .impI ?_
  have h0 : ((qchR m x ≐ w) :: Γ) ⊢[PRAAx] qchR m x ≐ w := Prf.hyp0
  have e : ((qchR m x ≐ w) :: Γ) ⊢[PRAAx] qchR m (rem (x * y) p) ≐ rem (w * qchR m y) (qchP m) :=
    hr.wk.eqTrans (congrAp2 remF (congrMul h0 (.eqRefl (qchR m y))) (.eqRefl (qchP m)))
  exact (Common.congrEqb e (.eqRefl z)).eqTrans hi.wk

/-! ### The bit algebra -/

/-- A vanishing unit bit of `x` makes both sides `0`. -/
theorem qch_zero_gen {uR uX uY E E0 E1 E2 E3 A0 A1 A2 A3 : PTm k} (hu : Γ ⊢[PRAAx] uR ≐ uX * uY)
    (h0 : Γ ⊢[PRAAx] uX ≐ zero) :
    Γ ⊢[PRAAx] uR * E ≐ uX * E0 * A0 + uX * E1 * A1 + uX * E2 * A2 + uX * E3 * A3 := by
  ipra_lc 𝔞 E * natEq hu +
    (𝔞 uY * 𝔞 E - 𝔞 E0 * 𝔞 A0 - 𝔞 E1 * 𝔞 A1 - 𝔞 E2 * 𝔞 A2 - 𝔞 E3 * 𝔞 A3) * natEq h0

theorem qch_col0 {X0 X1 X2 X3 A0 A1 A2 A3 : PTm k} (h0 : Γ ⊢[PRAAx] X0 ≐ succ zero) (h1 : Γ ⊢[PRAAx] X1 ≐ zero)
    (h2 : Γ ⊢[PRAAx] X2 ≐ zero) (h3 : Γ ⊢[PRAAx] X3 ≐ zero) :
    Γ ⊢[PRAAx] X0 * A0 + X1 * A1 + X2 * A2 + X3 * A3 ≐ A0 := by
  ipra_lc 𝔞 A0 * natEq h0 + 𝔞 A1 * natEq h1 + 𝔞 A2 * natEq h2 + 𝔞 A3 * natEq h3

theorem qch_col1 {X0 X1 X2 X3 A0 A1 A2 A3 : PTm k} (h0 : Γ ⊢[PRAAx] X0 ≐ zero) (h1 : Γ ⊢[PRAAx] X1 ≐ succ zero)
    (h2 : Γ ⊢[PRAAx] X2 ≐ zero) (h3 : Γ ⊢[PRAAx] X3 ≐ zero) :
    Γ ⊢[PRAAx] X0 * A0 + X1 * A1 + X2 * A2 + X3 * A3 ≐ A1 := by
  ipra_lc 𝔞 A0 * natEq h0 + 𝔞 A1 * natEq h1 + 𝔞 A2 * natEq h2 + 𝔞 A3 * natEq h3

theorem qch_col2 {X0 X1 X2 X3 A0 A1 A2 A3 : PTm k} (h0 : Γ ⊢[PRAAx] X0 ≐ zero) (h1 : Γ ⊢[PRAAx] X1 ≐ zero)
    (h2 : Γ ⊢[PRAAx] X2 ≐ succ zero) (h3 : Γ ⊢[PRAAx] X3 ≐ zero) :
    Γ ⊢[PRAAx] X0 * A0 + X1 * A1 + X2 * A2 + X3 * A3 ≐ A2 := by
  ipra_lc 𝔞 A0 * natEq h0 + 𝔞 A1 * natEq h1 + 𝔞 A2 * natEq h2 + 𝔞 A3 * natEq h3

theorem qch_col3 {X0 X1 X2 X3 A0 A1 A2 A3 : PTm k} (h0 : Γ ⊢[PRAAx] X0 ≐ zero) (h1 : Γ ⊢[PRAAx] X1 ≐ zero)
    (h2 : Γ ⊢[PRAAx] X2 ≐ zero) (h3 : Γ ⊢[PRAAx] X3 ≐ succ zero) :
    Γ ⊢[PRAAx] X0 * A0 + X1 * A1 + X2 * A2 + X3 * A3 ≐ A3 := by
  ipra_lc 𝔞 A0 * natEq h0 + 𝔞 A1 * natEq h1 + 𝔞 A2 * natEq h2 + 𝔞 A3 * natEq h3

/-- At a unit `x`: the left side is `u(y) · E` and the collapsed right side is the same. -/
theorem qch_leaf_gen {uR uX uY rR wk E X0 X1 X2 X3 A0 A1 A2 A3 : PTm k} (hu : Γ ⊢[PRAAx] uR ≐ uX * uY)
    (hux : Γ ⊢[PRAAx] uX ≐ succ zero) (hl : Γ ⊢[PRAAx] eqb rR wk ≐ E)
    (hcol : Γ ⊢[PRAAx] X0 * A0 + X1 * A1 + X2 * A2 + X3 * A3 ≐ uY * E) :
    Γ ⊢[PRAAx] uR * eqb rR wk ≐ X0 * A0 + X1 * A1 + X2 * A2 + X3 * A3 :=
  (congrMul (hu.eqTrans ((congrMul hux (.eqRefl uY)).eqTrans (one_mul uY))) hl).eqTrans hcol.eqSymm

/-- **The engine of `hm0 … hm3`.** `W` lists the values `w₀ … w₃`, `V` the values `w_k, w_{k−1}, w_{k−2},
w_{k−3}` read off `y`, and `l_a` the leaves `r(x) = w_a → [r(R) = w_k] = [r(y) = V_a]`. -/
theorem qch_mul_gen {uR uX uY rR rX rY wk W0 W1 W2 W3 V0 V1 V2 V3 : PTm k}
    (hu : Γ ⊢[PRAAx] uR ≐ uX * uY) (hux : Γ ⊢[PRAAx] (uX ≐ zero) ⋎ (uX ≐ succ zero))
    (hc : Γ ⊢[PRAAx] (uX ≐ succ zero) ⟶ ((((rX ≐ W0) ⋎ (rX ≐ W1)) ⋎ (rX ≐ W2)) ⋎ (rX ≐ W3)))
    (n01 : Γ ⊢[PRAAx] neg (W0 ≐ W1)) (n02 : Γ ⊢[PRAAx] neg (W0 ≐ W2)) (n03 : Γ ⊢[PRAAx] neg (W0 ≐ W3))
    (n12 : Γ ⊢[PRAAx] neg (W1 ≐ W2)) (n13 : Γ ⊢[PRAAx] neg (W1 ≐ W3)) (n23 : Γ ⊢[PRAAx] neg (W2 ≐ W3))
    (l0 : Γ ⊢[PRAAx] (rX ≐ W0) ⟶ (eqb rR wk ≐ eqb rY V0))
    (l1 : Γ ⊢[PRAAx] (rX ≐ W1) ⟶ (eqb rR wk ≐ eqb rY V1))
    (l2 : Γ ⊢[PRAAx] (rX ≐ W2) ⟶ (eqb rR wk ≐ eqb rY V2))
    (l3 : Γ ⊢[PRAAx] (rX ≐ W3) ⟶ (eqb rR wk ≐ eqb rY V3)) :
    Γ ⊢[PRAAx] uR * eqb rR wk ≐
      uX * eqb rX W0 * (uY * eqb rY V0) + uX * eqb rX W1 * (uY * eqb rY V1) +
        uX * eqb rX W2 * (uY * eqb rY V2) + uX * eqb rX W3 * (uY * eqb rY V3) := by
  refine .orE hux ?_ ?_
  · have h0 : ((uX ≐ zero) :: Γ) ⊢[PRAAx] uX ≐ zero := Prf.hyp0
    exact qch_zero_gen hu.wk h0
  · let Δ : List (Fm PTm k) := (uX ≐ succ zero) :: Γ
    have h1 : Δ ⊢[PRAAx] uX ≐ succ zero := Prf.hyp0
    have hu1 : Δ ⊢[PRAAx] uR ≐ uX * uY := hu.wk
    have m01 : Δ ⊢[PRAAx] neg (W0 ≐ W1) := n01.wk
    have m02 : Δ ⊢[PRAAx] neg (W0 ≐ W2) := n02.wk
    have m03 : Δ ⊢[PRAAx] neg (W0 ≐ W3) := n03.wk
    have m12 : Δ ⊢[PRAAx] neg (W1 ≐ W2) := n12.wk
    have m13 : Δ ⊢[PRAAx] neg (W1 ≐ W3) := n13.wk
    have m23 : Δ ⊢[PRAAx] neg (W2 ≐ W3) := n23.wk
    have k0 : Δ ⊢[PRAAx] (rX ≐ W0) ⟶ (eqb rR wk ≐ eqb rY V0) := l0.wk
    have k1 : Δ ⊢[PRAAx] (rX ≐ W1) ⟶ (eqb rR wk ≐ eqb rY V1) := l1.wk
    have k2 : Δ ⊢[PRAAx] (rX ≐ W2) ⟶ (eqb rR wk ≐ eqb rY V2) := l2.wk
    have k3 : Δ ⊢[PRAAx] (rX ≐ W3) ⟶ (eqb rR wk ≐ eqb rY V3) := l3.wk
    refine .orE (.impE hc.wk h1) ?_ ?_
    · refine .orE Prf.hyp0 ?_ ?_
      · refine .orE Prf.hyp0 ?_ ?_
        · exact qch_leaf_gen hu1.wk.wk.wk h1.wk.wk.wk (.impE k0.wk.wk.wk Prf.hyp0)
            (qch_col0 (qch_bit1 h1.wk.wk.wk Prf.hyp0) (qch_bit0 Prf.hyp0 m01.wk.wk.wk)
              (qch_bit0 Prf.hyp0 m02.wk.wk.wk) (qch_bit0 Prf.hyp0 m03.wk.wk.wk))
        · exact qch_leaf_gen hu1.wk.wk.wk h1.wk.wk.wk (.impE k1.wk.wk.wk Prf.hyp0)
            (qch_col1 (qch_bit0 Prf.hyp0 (Order.ne_symm m01.wk.wk.wk)) (qch_bit1 h1.wk.wk.wk Prf.hyp0)
              (qch_bit0 Prf.hyp0 m12.wk.wk.wk) (qch_bit0 Prf.hyp0 m13.wk.wk.wk))
      · exact qch_leaf_gen hu1.wk.wk h1.wk.wk (.impE k2.wk.wk Prf.hyp0)
          (qch_col2 (qch_bit0 Prf.hyp0 (Order.ne_symm m02.wk.wk)) (qch_bit0 Prf.hyp0 (Order.ne_symm m12.wk.wk))
            (qch_bit1 h1.wk.wk Prf.hyp0) (qch_bit0 Prf.hyp0 m23.wk.wk))
    · exact qch_leaf_gen hu1.wk h1.wk (.impE k3.wk Prf.hyp0)
        (qch_col3 (qch_bit0 Prf.hyp0 (Order.ne_symm m03.wk)) (qch_bit0 Prf.hyp0 (Order.ne_symm m13.wk))
          (qch_bit0 Prf.hyp0 (Order.ne_symm m23.wk)) (qch_bit1 h1.wk Prf.hyp0))

/-! ### The four instances -/

theorem qch_mul_at0 {p m x y : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] inst2 quartC0 (rem (x * y) p) m ≐
      inst2 quartC0 x m * inst2 quartC0 y m + inst2 quartC1 x m * inst2 quartC3 y m +
        inst2 quartC2 x m * inst2 quartC2 y m + inst2 quartC3 x m * inst2 quartC1 y m := by
  simp only [inst2_quartC0, inst2_quartC1, inst2_quartC2, inst2_quartC3]
  exact qch_mul_gen (qch_unit_mul hq hpm) (Common.eqb_zero_or_one _ _)
    (.impI (quart_four_cases hq.wk (Common.eq_of_eqb Prf.hyp0)))
    (qch_ne01 hq) (qch_ne02 hq) (qch_ne03 hq) (qch_ne12 hq) (qch_ne13 hq) (qch_ne23 hq)
    (qch_leaf hq hpm (qch_lt_one hq) (qch_t0 hq (qch_lt_one hq)) (qch_t0 hq (qch_lt_one hq))
      (qch_t0 hq (qch_lt_one hq)))
    (qch_leaf hq hpm (qch_W3_lt hq) (qch_t13 hq) (qch_t31 hq) (qch_tx0 hq (qch_W3_lt hq)))
    (qch_leaf hq hpm (qch_W2_lt hq) (qch_t22 hq) (qch_t22 hq) (qch_tx0 hq (qch_W2_lt hq)))
    (qch_leaf hq hpm (qch_J_lt hq) (qch_t31 hq) (qch_t13 hq) (qch_tx0 hq (qch_J_lt hq)))

theorem qch_mul_at1 {p m x y : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] inst2 quartC1 (rem (x * y) p) m ≐
      inst2 quartC0 x m * inst2 quartC1 y m + inst2 quartC1 x m * inst2 quartC0 y m +
        inst2 quartC2 x m * inst2 quartC3 y m + inst2 quartC3 x m * inst2 quartC2 y m := by
  simp only [inst2_quartC0, inst2_quartC1, inst2_quartC2, inst2_quartC3]
  exact qch_mul_gen (qch_unit_mul hq hpm) (Common.eqb_zero_or_one _ _)
    (.impI (quart_four_cases hq.wk (Common.eq_of_eqb Prf.hyp0)))
    (qch_ne01 hq) (qch_ne02 hq) (qch_ne03 hq) (qch_ne12 hq) (qch_ne13 hq) (qch_ne23 hq)
    (qch_leaf hq hpm (qch_J_lt hq) (qch_t0 hq (qch_J_lt hq)) (qch_t0 hq (qch_lt_one hq))
      (qch_t0 hq (qch_J_lt hq)))
    (qch_leaf hq hpm (qch_lt_one hq) (qch_tx0 hq (qch_J_lt hq)) (qch_t31 hq) (qch_t31 hq))
    (qch_leaf hq hpm (qch_W3_lt hq) (qch_t23 hq) (qch_t22 hq) (qch_t21 hq))
    (qch_leaf hq hpm (qch_W2_lt hq) (qch_t32 hq) (qch_t13 hq) (qch_t11 hq))

theorem qch_mul_at2 {p m x y : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] inst2 quartC2 (rem (x * y) p) m ≐
      inst2 quartC0 x m * inst2 quartC2 y m + inst2 quartC1 x m * inst2 quartC1 y m +
        inst2 quartC2 x m * inst2 quartC0 y m + inst2 quartC3 x m * inst2 quartC3 y m := by
  simp only [inst2_quartC0, inst2_quartC1, inst2_quartC2, inst2_quartC3]
  exact qch_mul_gen (qch_unit_mul hq hpm) (Common.eqb_zero_or_one _ _)
    (.impI (quart_four_cases hq.wk (Common.eq_of_eqb Prf.hyp0)))
    (qch_ne01 hq) (qch_ne02 hq) (qch_ne03 hq) (qch_ne12 hq) (qch_ne13 hq) (qch_ne23 hq)
    (qch_leaf hq hpm (qch_W2_lt hq) (qch_t0 hq (qch_W2_lt hq)) (qch_t0 hq (qch_lt_one hq))
      (qch_t0 hq (qch_W2_lt hq)))
    (qch_leaf hq hpm (qch_J_lt hq) (qch_t11 hq) (qch_t31 hq) (qch_t32 hq))
    (qch_leaf hq hpm (qch_lt_one hq) (qch_tx0 hq (qch_W2_lt hq)) (qch_t22 hq) (qch_t22 hq))
    (qch_leaf hq hpm (qch_W3_lt hq) (qch_t33 hq) (qch_t13 hq) (qch_t12 hq))

theorem qch_mul_at3 {p m x y : PTm k} (hq : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] inst2 quartC3 (rem (x * y) p) m ≐
      inst2 quartC0 x m * inst2 quartC3 y m + inst2 quartC1 x m * inst2 quartC2 y m +
        inst2 quartC2 x m * inst2 quartC1 y m + inst2 quartC3 x m * inst2 quartC0 y m := by
  simp only [inst2_quartC0, inst2_quartC1, inst2_quartC2, inst2_quartC3]
  exact qch_mul_gen (qch_unit_mul hq hpm) (Common.eqb_zero_or_one _ _)
    (.impI (quart_four_cases hq.wk (Common.eq_of_eqb Prf.hyp0)))
    (qch_ne01 hq) (qch_ne02 hq) (qch_ne03 hq) (qch_ne12 hq) (qch_ne13 hq) (qch_ne23 hq)
    (qch_leaf hq hpm (qch_W3_lt hq) (qch_t0 hq (qch_W3_lt hq)) (qch_t0 hq (qch_lt_one hq))
      (qch_t0 hq (qch_W3_lt hq)))
    (qch_leaf hq hpm (qch_W2_lt hq) (qch_t12 hq) (qch_t31 hq) (qch_t33 hq))
    (qch_leaf hq hpm (qch_J_lt hq) (qch_t21 hq) (qch_t22 hq) (qch_t23 hq))
    (qch_leaf hq hpm (qch_lt_one hq) (qch_tx0 hq (qch_W3_lt hq)) (qch_t13 hq) (qch_t13 hq))

/-! ### `hm0 … hm3` -/

/-- `hm0`: `c₀(x y) = c₀c₀ + c₁c₃ + c₂c₂ + c₃c₁`. -/
theorem quart_mul0 {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift p)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift p)) ⟶
      (inst2 quartC0 (rem (var 1 * var 0) (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift m)) ≐
        inst2 quartC0 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC0 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC1 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC3 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC2 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC2 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC3 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC1 (var 0) (Syn.shift (Syn.shift m)))))) := by
  have hpm' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] Syn.shift (Syn.shift p) ≐ qchP (Syn.shift (Syn.shift m)) :=
    qch_shift_pm (qch_shift_pm hpm)
  have hq' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] Primes.prime (qchP (Syn.shift (Syn.shift m))) :=
    AnalyticNumberTheory.Valuation.prime_congr hpm'
      (AnalyticNumberTheory.Fermat.prime_shift (AnalyticNumberTheory.Fermat.prime_shift hp))
  exact .allI (.allI (.impI (.impI (qch_mul_at0 hq'.wk.wk hpm'.wk.wk))))

/-- `hm1`: `c₁(x y) = c₀c₁ + c₁c₀ + c₂c₃ + c₃c₂`. -/
theorem quart_mul1 {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift p)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift p)) ⟶
      (inst2 quartC1 (rem (var 1 * var 0) (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift m)) ≐
        inst2 quartC0 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC1 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC1 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC0 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC2 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC3 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC3 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC2 (var 0) (Syn.shift (Syn.shift m)))))) := by
  have hpm' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] Syn.shift (Syn.shift p) ≐ qchP (Syn.shift (Syn.shift m)) :=
    qch_shift_pm (qch_shift_pm hpm)
  have hq' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] Primes.prime (qchP (Syn.shift (Syn.shift m))) :=
    AnalyticNumberTheory.Valuation.prime_congr hpm'
      (AnalyticNumberTheory.Fermat.prime_shift (AnalyticNumberTheory.Fermat.prime_shift hp))
  exact .allI (.allI (.impI (.impI (qch_mul_at1 hq'.wk.wk hpm'.wk.wk))))

/-- `hm2`: `c₂(x y) = c₀c₂ + c₁c₁ + c₂c₀ + c₃c₃`. -/
theorem quart_mul2 {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift p)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift p)) ⟶
      (inst2 quartC2 (rem (var 1 * var 0) (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift m)) ≐
        inst2 quartC0 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC2 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC1 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC1 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC2 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC0 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC3 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC3 (var 0) (Syn.shift (Syn.shift m)))))) := by
  have hpm' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] Syn.shift (Syn.shift p) ≐ qchP (Syn.shift (Syn.shift m)) :=
    qch_shift_pm (qch_shift_pm hpm)
  have hq' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] Primes.prime (qchP (Syn.shift (Syn.shift m))) :=
    AnalyticNumberTheory.Valuation.prime_congr hpm'
      (AnalyticNumberTheory.Fermat.prime_shift (AnalyticNumberTheory.Fermat.prime_shift hp))
  exact .allI (.allI (.impI (.impI (qch_mul_at2 hq'.wk.wk hpm'.wk.wk))))

/-- `hm3`: `c₃(x y) = c₀c₃ + c₁c₂ + c₂c₁ + c₃c₀`. -/
theorem quart_mul3 {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift p)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift p)) ⟶
      (inst2 quartC3 (rem (var 1 * var 0) (Syn.shift (Syn.shift p))) (Syn.shift (Syn.shift m)) ≐
        inst2 quartC0 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC3 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC1 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC2 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC2 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC1 (var 0) (Syn.shift (Syn.shift m)) +
        inst2 quartC3 (var 1) (Syn.shift (Syn.shift m)) * inst2 quartC0 (var 0) (Syn.shift (Syn.shift m)))))) := by
  have hpm' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] Syn.shift (Syn.shift p) ≐ qchP (Syn.shift (Syn.shift m)) :=
    qch_shift_pm (qch_shift_pm hpm)
  have hq' : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] Primes.prime (qchP (Syn.shift (Syn.shift m))) :=
    AnalyticNumberTheory.Valuation.prime_congr hpm'
      (AnalyticNumberTheory.Fermat.prime_shift (AnalyticNumberTheory.Fermat.prime_shift hp))
  exact .allI (.allI (.impI (.impI (qch_mul_at3 hq'.wk.wk hpm'.wk.wk))))

/-! ## Target 4: the nine hypotheses at once -/

/-- The multiplicativity shape `hm_k` for `c (x y mod q) = a0(x) b0(y) + a1(x) b1(y) + a2(x) b2(y) + a3(x) b3(y)`. -/
abbrev qchMulF (c a0 b0 a1 b1 a2 b2 a3 b3 : PTm 2) (q t : PTm k) : Fm PTm k :=
  Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
    (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
    (inst2 c (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
      inst2 a0 (var 1) (Syn.shift (Syn.shift t)) * inst2 b0 (var 0) (Syn.shift (Syn.shift t)) +
      inst2 a1 (var 1) (Syn.shift (Syn.shift t)) * inst2 b1 (var 0) (Syn.shift (Syn.shift t)) +
      inst2 a2 (var 1) (Syn.shift (Syn.shift t)) * inst2 b2 (var 0) (Syn.shift (Syn.shift t)) +
      inst2 a3 (var 1) (Syn.shift (Syn.shift t)) * inst2 b3 (var 0) (Syn.shift (Syn.shift t))))))

/-- The bound shape `hb`. -/
abbrev qchBoundF (c0 c1 c2 c3 : PTm 2) (q t : PTm k) : Fm PTm k :=
  Fm.all (lt (var 0) (Syn.shift q) ⟶
    le (inst2 c0 (var 0) (Syn.shift t) + inst2 c1 (var 0) (Syn.shift t) + inst2 c2 (var 0) (Syn.shift t) +
      inst2 c3 (var 0) (Syn.shift t)) (succ zero))

/-- **The quartic character modulo `p = 4m + 1`** satisfies the nine hypotheses of step 73, with
`q = p` and parameter `t = m`. -/
theorem quartic_char {p m : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hpm : Γ ⊢[PRAAx] p ≐ qchP m) :
    Γ ⊢[PRAAx] qchMulF quartC0 quartC0 quartC0 quartC1 quartC3 quartC2 quartC2 quartC3 quartC1 p m ⋏
      (qchMulF quartC1 quartC0 quartC1 quartC1 quartC0 quartC2 quartC3 quartC3 quartC2 p m ⋏
      (qchMulF quartC2 quartC0 quartC2 quartC1 quartC1 quartC2 quartC0 quartC3 quartC3 p m ⋏
      (qchMulF quartC3 quartC0 quartC3 quartC1 quartC2 quartC2 quartC1 quartC3 quartC0 p m ⋏
      (qchBoundF quartC0 quartC1 quartC2 quartC3 p m ⋏
      ((inst2 quartC0 (rem (succ zero) p) m ≐ succ zero) ⋏
      ((inst2 quartC1 (rem (succ zero) p) m ≐ zero) ⋏
      ((inst2 quartC2 (rem (succ zero) p) m ≐ zero) ⋏
      (inst2 quartC3 (rem (succ zero) p) m ≐ zero)))))))) :=
  .andI (quart_mul0 hp hpm) (.andI (quart_mul1 hp hpm) (.andI (quart_mul2 hp hpm) (.andI (quart_mul3 hp hpm)
    (.andI (quart_bound hp hpm) (.andI (quart_one0 hp hpm) (.andI (quart_one1 hp hpm)
      (.andI (quart_one2 hp hpm) (quart_one3 hp hpm))))))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
