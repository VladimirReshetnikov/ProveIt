import IPRADerivations.Core.OrderCertificates
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.FactorialLambda
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd

/-!
# The Möbius function is multiplicative

Packet: `diophantine-number-theory/number_theory_ipra_2026-11-22`, `chapters/elementary.tex`, Theorem
`el:mobiuscancel`, first assertion: "The function `μ` is multiplicative … For coprime inputs, their prime supports
are disjoint. If either has a repeated prime factor, the product does too and both sides of multiplicativity are
zero. Otherwise the numbers of prime factors add and their parity signs multiply."

`μ` is the signed pair `μ = μ⁺ − μ⁻` of `Mobius` (`μ⁺ = [s = 0][ω even]`, `μ⁻ = [s = 0][ω odd]`, with `ω_N` the
number of prime divisors and `s_N` the number of primes whose square divides, both below a prime bound `N`).
For `a, b ≥ 1` with `gcd(a, b) = 1` and every `N`:

* `cop_val`: for a prime `q`, `v_q(a) = 0` or `v_q(b) = 0`;
* **`om_cop`**, **`sq_cop`**: `ω_N(ab) = ω_N(a) + ω_N(b)` and `s_N(ab) = s_N(a) + s_N(b)`;
* `par_add`: the parity bits of a sum (`[x + y even] = [x even][y even] + [x odd][y odd]`, …);
* `eqb_add_zero`: `[x + y = 0] = [x = 0][y = 0]`;
* **`mu_mul`**: `μ⁺(ab) = μ⁺(a)μ⁺(b) + μ⁻(a)μ⁻(b)` and `μ⁻(ab) = μ⁺(a)μ⁻(b) + μ⁻(a)μ⁺(b)`, that is
  `μ(ab) = μ(a) μ(b)`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.MobiusMult

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP isP_01 prime_of_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_mul val_one)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationAdd (val_coprime_cases)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (om sq muP muN omB sqB inst2_om inst2_sq zero_mul_l congrSg
  congrEqb' congrVal shift_mul' one_ne_zero' zero_ne_one')
open LeanProofs.IPRA.AnalyticNumberTheory.PhiDouble (two_pos')
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Pointwise -/

/-- For `x = 0`: `sg(x + y) = sg x + sg y` and `sg(x + y ∸ 1) = sg(x ∸ 1) + sg(y ∸ 1)`. -/
theorem sg_add_l {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ zero) :
    Γ ⊢[PRAAx] (sg (x + y) ≐ sg x + sg y) ⋏ (sg (monus (x + y) one) ≐ sg (monus x one) + sg (monus y one)) := by
  have e : Γ ⊢[PRAAx] x + y ≐ y := (congrAdd h (.eqRefl _)).eqTrans (zero_add y)
  have s0 : Γ ⊢[PRAAx] sg x ≐ zero := (congrSg h).eqTrans sg_zero
  have m0 : Γ ⊢[PRAAx] sg (monus x one) ≐ zero := (congrSg ((congrMonus h (.eqRefl _)).eqTrans (zero_monus _))).eqTrans sg_zero
  exact .andI ((congrSg e).eqTrans ((zero_add _).eqSymm.eqTrans (congrAdd s0.eqSymm (.eqRefl _))))
    ((congrSg (congrMonus e (.eqRefl _))).eqTrans ((zero_add _).eqSymm.eqTrans (congrAdd m0.eqSymm (.eqRefl _))))

/-- For `y = 0`, the same. -/
theorem sg_add_r {x y : PTm n} (h : Γ ⊢[PRAAx] y ≐ zero) :
    Γ ⊢[PRAAx] (sg (x + y) ≐ sg x + sg y) ⋏ (sg (monus (x + y) one) ≐ sg (monus x one) + sg (monus y one)) := by
  have e := add_comm (Γ := Γ) x y
  have h' := sg_add_l (y := x) h
  exact .andI ((congrSg e).eqTrans (h'.andE₁.eqTrans (add_comm _ _)))
    ((congrSg (congrMonus e (.eqRefl _))).eqTrans (h'.andE₂.eqTrans (add_comm _ _)))

/-- Coprime numbers share no prime: `v_q(a) = 0` or `v_q(b) = 0`. -/
theorem cop_val {q a b : PTm n} (hq : Γ ⊢[PRAAx] prime q) (ha : Γ ⊢[PRAAx] a ≐ succ (pred a))
    (hab : Γ ⊢[PRAAx] gcd a b ≐ one) : Γ ⊢[PRAAx] (val q a ≐ zero) ⋎ (val q b ≐ zero) :=
  val_coprime_cases (Prf.andE₁ hq) ha hab

alias distrib := LeanProofs.IPRA.mul_add

/-- The two valuation indicators add for a coprime product. -/
private theorem counts_pt_cop {q a b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a))
    (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hab : Γ ⊢[PRAAx] gcd a b ≐ one) :
    Γ ⊢[PRAAx] (inst2 omB q (a * b) ≐ inst2 omB q a + inst2 omB q b) ⋏
      (inst2 sqB q (a * b) ≐ inst2 sqB q a + inst2 sqB q b) := by
  simp only [inst2_om, inst2_sq]
  refine .orE (isP_01 q) ?_ ?_
  · let C : List (Fm PTm n) := (isP q ≐ zero) :: Γ
    have h0 : C ⊢[PRAAx] isP q ≐ zero := Prf.hyp0
    have masked (x y z : PTm n) : C ⊢[PRAAx] isP q * x ≐ isP q * y + isP q * z :=
      (zero_mul_l h0 _).eqTrans ((congrAdd (zero_mul_l h0 _) (zero_mul_l h0 _)).eqTrans (add_zero _)).eqSymm
    exact .andI (masked _ _ _) (masked _ _ _)
  · let C : List (Fm PTm n) := (isP q ≐ one) :: Γ
    have hq : C ⊢[PRAAx] prime q := prime_of_isP Prf.hyp0
    have hv := val_mul hq ha.wk hb.wk
    have s : C ⊢[PRAAx] (sg (val q a + val q b) ≐ sg (val q a) + sg (val q b)) ⋏
        (sg (monus (val q a + val q b) one) ≐ sg (monus (val q a) one) + sg (monus (val q b) one)) :=
      .orE (cop_val hq ha.wk hab.wk) (sg_add_l Prf.hyp0) (sg_add_r Prf.hyp0)
    have masked {x y z : PTm n} (e : C ⊢[PRAAx] x ≐ y + z) :
        C ⊢[PRAAx] isP q * x ≐ isP q * y + isP q * z :=
      (congrMul (.eqRefl _) e).eqTrans (distrib _ _ _)
    exact .andI (masked ((congrSg hv).eqTrans s.andE₁))
      (masked ((congrSg (congrMonus hv (.eqRefl _))).eqTrans s.andE₂))

theorem om_pt_cop {q a b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hab : Γ ⊢[PRAAx] gcd a b ≐ one) : Γ ⊢[PRAAx] inst2 omB q (a * b) ≐ inst2 omB q a + inst2 omB q b :=
  (counts_pt_cop ha hb hab).andE₁

theorem sq_pt_cop {q a b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hab : Γ ⊢[PRAAx] gcd a b ≐ one) : Γ ⊢[PRAAx] inst2 sqB q (a * b) ≐ inst2 sqB q a + inst2 sqB q b :=
  (counts_pt_cop ha hb hab).andE₂

/-! ## The counts -/

section Counts

variable {a b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
  (hab : Γ ⊢[PRAAx] gcd a b ≐ one)
include ha hb hab

theorem shifted :
    ((Γ.map Fm.shift) ⊢[PRAAx] Syn.shift a ≐ succ (pred (Syn.shift a))) ∧
      ((Γ.map Fm.shift) ⊢[PRAAx] Syn.shift b ≐ succ (pred (Syn.shift b))) ∧
      ((Γ.map Fm.shift) ⊢[PRAAx] gcd (Syn.shift a) (Syn.shift b) ≐ one) :=
  ⟨by simpa [Fm.shift, Syn.shift] using ha.shift, by simpa [Fm.shift, Syn.shift] using hb.shift, by
    have e := hab.shift
    simp only [Fm.shift, Fm.subst_eq, subst_ex2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at e
    exact e⟩

/-- **`ω_N(ab) = ω_N(a) + ω_N(b)`** for coprime `a, b ≥ 1`. -/
theorem om_cop (N : PTm n) : Γ ⊢[PRAAx] om N (a * b) ≐ om N a + om N b := by
  obtain ⟨ha', hb', hab'⟩ := shifted ha hb hab
  refine sum_add2 omB omB omB (.allI (.impI ?_))
  rw [shift_mul']
  exact om_pt_cop ha'.wk hb'.wk hab'.wk

/-- **`s_N(ab) = s_N(a) + s_N(b)`** for coprime `a, b ≥ 1`. -/
theorem sq_cop (N : PTm n) : Γ ⊢[PRAAx] sq N (a * b) ≐ sq N a + sq N b := by
  obtain ⟨ha', hb', hab'⟩ := shifted ha hb hab
  refine sum_add2 sqB sqB sqB (.allI (.impI ?_))
  rw [shift_mul']
  exact sq_pt_cop ha'.wk hb'.wk hab'.wk

end Counts

/-! ## Parity and zero tests of sums -/

/-- `[x even]`. -/
abbrev ev (x : PTm n) : PTm n := eqb (rem x two) zero
/-- `[x odd]`. -/
abbrev od (x : PTm n) : PTm n := eqb (rem x two) one

theorem par_base_alg {E O Ex Ox E0 O0 : PTm n} (h : Γ ⊢[PRAAx] E ≐ Ex) (h' : Γ ⊢[PRAAx] O ≐ Ox)
    (e0 : Γ ⊢[PRAAx] E0 ≐ one) (o0 : Γ ⊢[PRAAx] O0 ≐ zero) :
    Γ ⊢[PRAAx] (E ≐ Ex * E0 + Ox * O0) ⋏ (O ≐ Ex * O0 + Ox * E0) := by
  have left (x : PTm n) : Γ ⊢[PRAAx] x * E0 ≐ x :=
    (congrMul (.eqRefl _) e0).eqTrans (Common.mul_one_right x)
  exact .andI
    (h.eqTrans (((congrAdd (left Ex) (mul_eq_zero_of_right o0)).eqTrans (add_zero _)).eqSymm))
    (h'.eqTrans (((congrAdd (mul_eq_zero_of_right o0) (left Ox)).eqTrans (zero_add _)).eqSymm))

theorem par_step_alg {E O Ex Ox Ey Oy E1 O1 Ey1 Oy1 : PTm n} (pe : Γ ⊢[PRAAx] E1 ≐ O) (po : Γ ⊢[PRAAx] O1 ≐ E)
    (ihE : Γ ⊢[PRAAx] E ≐ Ex * Ey + Ox * Oy) (ihO : Γ ⊢[PRAAx] O ≐ Ex * Oy + Ox * Ey)
    (se : Γ ⊢[PRAAx] Ey1 ≐ Oy) (so : Γ ⊢[PRAAx] Oy1 ≐ Ey) :
    Γ ⊢[PRAAx] (E1 ≐ Ex * Ey1 + Ox * Oy1) ⋏ (O1 ≐ Ex * Oy1 + Ox * Ey1) := by
  have transport {u u' v v' : PTm n} (eu : Γ ⊢[PRAAx] u ≐ u') (ev : Γ ⊢[PRAAx] v ≐ v') :
      Γ ⊢[PRAAx] Ex * u + Ox * v ≐ Ex * u' + Ox * v' :=
    congrAdd (congrMul (.eqRefl _) eu) (congrMul (.eqRefl _) ev)
  exact .andI (pe.eqTrans (ihO.eqTrans (transport se.eqSymm so.eqSymm)))
    (po.eqTrans (ihE.eqTrans (transport so.eqSymm se.eqSymm)))

theorem rem_zero_two : Γ ⊢[PRAAx] rem (zero : PTm n) two ≐ zero :=
  (Division.div_mod_of_lt two_pos' (zero_lt' two_pos')).andE₂

/-- The parity bits of a sum. -/
abbrev ParF (x y : PTm n) : Fm PTm n :=
  (ev (x + y) ≐ ev x * ev y + od x * od y) ⋏ (od (x + y) ≐ ev x * od y + od x * ev y)

theorem par_add (x y : PTm n) : Γ ⊢[PRAAx] ParF x y := by
  have split : Γ ⊢[PRAAx] x + y ≐ (x + par y) + two * half y :=
    (congrAdd (.eqRefl _) ((half_par y).eqTrans (add_comm _ _))).eqTrans (add_assoc _ _ _).eqSymm
  have reduce := (congrAp2 remF split (.eqRefl two)).eqTrans (Division.div_mod_add_mul (.eqRefl two)).andE₂
  have read := Mobius.rem_par (Γ := Γ) y
  refine .orE (par_cases y) ?_ ?_
  · let Δ := (par y ≐ zero) :: Γ
    have h : Δ ⊢[PRAAx] par y ≐ zero := Prf.hyp0
    have er := reduce.wk.eqTrans (congrAp2 remF ((congrAdd (.eqRefl x) h).eqTrans (add_zero x)) (.eqRefl two))
    have ry := read.wk.eqTrans h
    exact par_base_alg (congrEqb' er (.eqRefl zero)) (congrEqb' er (.eqRefl one))
      (eqb_of_eq ry) ((congrEqb' ry (.eqRefl one)).eqTrans (eqb_of_ne zero_ne_one'))
  · let Δ := (par y ≐ one) :: Γ
    have h : Δ ⊢[PRAAx] par y ≐ one := Prf.hyp0
    have step : Δ ⊢[PRAAx] x + par y ≐ succ x :=
      (congrAdd (.eqRefl _) h).eqTrans ((add_succ x zero).eqTrans (congrSucc (add_zero x)))
    have er := reduce.wk.eqTrans (congrAp2 remF step (.eqRefl two))
    have ry := read.wk.eqTrans h
    have swap := Mobius.par_succ (Γ := Δ) x
    have bits := par_base_alg ((congrEqb' er (.eqRefl one)).eqTrans swap.andE₂)
      ((congrEqb' er (.eqRefl zero)).eqTrans swap.andE₁)
      (eqb_of_eq ry) ((congrEqb' ry (.eqRefl zero)).eqTrans (eqb_of_ne one_ne_zero'))
    exact .andI bits.andE₂ bits.andE₁

/-- `[x + y = 0] = [x = 0][y = 0]`. -/
theorem eqb_add_zero (x y : PTm n) : Γ ⊢[PRAAx] eqb (x + y) zero ≐ eqb x zero * eqb y zero := by
  refine .orE (eq_or_ne x zero) ?_ ?_
  · have h0 : ((x ≐ zero) :: Γ) ⊢[PRAAx] x ≐ zero := Prf.hyp0
    have e := (congrAdd h0 (.eqRefl y)).eqTrans (zero_add y)
    exact (congrEqb' e (.eqRefl _)).eqTrans ((one_mul _).eqSymm.eqTrans (congrMul (eqb_of_eq h0).eqSymm (.eqRefl _)))
  · have hn : (neg (x ≐ zero) :: Γ) ⊢[PRAAx] neg (x ≐ zero) := Prf.hyp0
    have ne : (neg (x ≐ zero) :: Γ) ⊢[PRAAx] neg (x + y ≐ zero) :=
      .impI (.impE hn.wk (Common.add_eq_zero_left Prf.hyp0))
    exact (eqb_of_ne ne).eqTrans (zero_mul_l (eqb_of_ne hn) _).eqSymm

theorem mu_alg {S Sa Sb E O Ea Oa Eb Ob : PTm n} (hs : Γ ⊢[PRAAx] S ≐ Sa * Sb)
    (he : Γ ⊢[PRAAx] E ≐ Ea * Eb + Oa * Ob) (ho : Γ ⊢[PRAAx] O ≐ Ea * Ob + Oa * Eb) :
    Γ ⊢[PRAAx] (S * E ≐ Sa * Ea * (Sb * Eb) + Sa * Oa * (Sb * Ob)) ⋏
      (S * O ≐ Sa * Ea * (Sb * Ob) + Sa * Oa * (Sb * Eb)) := by
  have x := natEq hs; have y := natEq he; have z := natEq ho
  refine .andI ?_ ?_
  · ipra_lc 𝔞 E * x + 𝔞 Sa * 𝔞 Sb * y
  · ipra_lc 𝔞 O * x + 𝔞 Sa * 𝔞 Sb * z

/-- **`el:mobiuscancel`, multiplicativity**: for coprime `a, b ≥ 1` and every bound `N`,
`μ⁺(ab) = μ⁺(a)μ⁺(b) + μ⁻(a)μ⁻(b)` and `μ⁻(ab) = μ⁺(a)μ⁻(b) + μ⁻(a)μ⁺(b)`, i.e. `μ(ab) = μ(a)μ(b)`. -/
theorem mu_mul {a b : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (hab : Γ ⊢[PRAAx] gcd a b ≐ one) (N : PTm n) :
    Γ ⊢[PRAAx] (muP N (a * b) ≐ muP N a * muP N b + muN N a * muN N b) ⋏
      (muN N (a * b) ≐ muP N a * muN N b + muN N a * muP N b) := by
  have s := (congrEqb' (sq_cop ha hb hab N) (.eqRefl zero)).eqTrans (eqb_add_zero _ _)
  have o := om_cop ha hb hab N
  have pa := par_add (Γ := Γ) (om N a) (om N b)
  have he : Γ ⊢[PRAAx] ev (om N (a * b)) ≐ ev (om N a) * ev (om N b) + od (om N a) * od (om N b) :=
    (congrEqb' (congrAp2 remF o (.eqRefl _)) (.eqRefl _)).eqTrans (Prf.andE₁ pa)
  have ho : Γ ⊢[PRAAx] od (om N (a * b)) ≐ ev (om N a) * od (om N b) + od (om N a) * ev (om N b) :=
    (congrEqb' (congrAp2 remF o (.eqRefl _)) (.eqRefl _)).eqTrans (Prf.andE₂ pa)
  exact mu_alg s he ho

end LeanProofs.IPRA.AnalyticNumberTheory.MobiusMult
