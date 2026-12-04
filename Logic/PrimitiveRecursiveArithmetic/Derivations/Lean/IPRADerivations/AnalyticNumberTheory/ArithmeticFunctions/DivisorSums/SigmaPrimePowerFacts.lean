import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.DivisorSums.DivisorFactor
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PlusPower

/-! Definitions of the ordinary divisor sum and arithmetic for splitting weighted divisor sums at a prime. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.SigmaMult

open_ipra exports

variable {n : ℕ}

/-- `[d ∣ K] d` over `0 = d`, `1 = K`. -/
def sB : PTm 2 := eqb (rem (var 1) (var 0)) zero * var 0

/-- `σ(K) = Σ_{d<K+1} [d ∣ K] d`. -/
abbrev sig (K : PTm n) : PTm n := ap2 (sumF sB) (succ K) K

theorem inst2_sB (d K : PTm n) : inst2 sB d K = eqb (rem K d) zero * d := by simp [inst2, sB]

theorem inst2_v0 {k : ℕ} (i z : PTm k) : inst2 (var 0 : PTm 2) i z = i := by simp [inst2]

end LeanProofs.IPRA.AnalyticNumberTheory.SigmaMult

namespace LeanProofs.IPRA.AnalyticNumberTheory.SigmaPrimePower

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorSplit (pos_of_dvd)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one eq_one_of_coprime_dvd)
open LeanProofs.IPRA.Combinatorics.Binomial (pos_mul eq_of_rem_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (congrEqb')
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (rem_one)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pos_pw {p : PTm n} (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (a : PTm n) :
    Γ ⊢[PRAAx] pw p a ≐ succ (pred (pw p a)) :=
  Common.pos_pw hp a

/-! ## The bodies -/

/-- `[pk ∣ pQ] pk` over `0 = k`, `1 = ⟨p, Q⟩`. -/
def hB : PTm 2 := eqb (rem (fstT (var 1) * sndT (var 1)) (fstT (var 1) * var 0)) zero * (fstT (var 1) * var 0)
/-- `(1 − [p ∣ d]) [d ∣ P] d` over `0 = d`, `1 = ⟨p, P⟩`. -/
def nB : PTm 2 := monus one (eqb (rem (var 0) (fstT (var 1))) zero) * (eqb (rem (sndT (var 1)) (var 0)) zero * var 0)

theorem hB_at (k p Q : PTm n) :
    Γ ⊢[PRAAx] inst2 hB k (pairT p Q) ≐ eqb (rem (p * Q) (p * k)) zero * (p * k) := by
  have e : inst2 hB k (pairT p Q) = eqb (rem (fstT (pairT p Q) * sndT (pairT p Q)) (fstT (pairT p Q) * k)) zero *
      (fstT (pairT p Q) * k) := by simp [inst2, hB]
  rw [e]
  exact congrMul (congrEqb' (congrAp2 remF (congrMul (fst_pair _ _) (snd_pair _ _)) (congrMul (fst_pair _ _) (.eqRefl _)))
    (.eqRefl _)) (congrMul (fst_pair _ _) (.eqRefl _))

theorem nB_at (d p P : PTm n) :
    Γ ⊢[PRAAx] inst2 nB d (pairT p P) ≐ monus one (eqb (rem d p) zero) * (eqb (rem P d) zero * d) := by
  have e : inst2 nB d (pairT p P) = monus one (eqb (rem d (fstT (pairT p P))) zero) *
      (eqb (rem (sndT (pairT p P)) d) zero * d) := by simp [inst2, nB]
  rw [e]
  exact congrMul (congrMonus (.eqRefl _) (congrEqb' (congrAp2 remF (.eqRefl _) (fst_pair _ _)) (.eqRefl _)))
    (congrMul (congrEqb' (congrAp2 remF (snd_pair _ _) (.eqRefl _)) (.eqRefl _)) (.eqRefl _))

/-! ## Pointwise facts -/

/-- `[pk ∣ pQ] = [k ∣ Q]` for `p, Q ≥ 1`. -/
theorem dvd_scale {p Q : PTm n} (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (k : PTm n) :
    Γ ⊢[PRAAx] eqb (rem (p * Q) (p * k)) zero ≐ eqb (rem Q k) zero := by
  refine .orE (zero_or_succ k) ?_ ?_
  · let C : List (Fm PTm n) := (k ≐ zero) :: Γ
    have scaled_zero : C ⊢[PRAAx] p * k ≐ zero :=
      mul_eq_zero_of_right Prf.hyp0
    have scaled_ne : C ⊢[PRAAx] neg (dvd (p * k) (p * Q)) :=
      .impI (succ_ne_zero' _ ((pos_of_dvd (pos_mul hp.wk.wk hQ.wk.wk) Prf.hyp0).eqSymm.eqTrans scaled_zero.wk))
    have ne : C ⊢[PRAAx] neg (dvd k Q) :=
      .impI (succ_ne_zero' _ ((pos_of_dvd hQ.wk.wk Prf.hyp0).eqSymm.eqTrans Prf.hyp1))
    exact (eqb_of_ne scaled_ne).eqTrans (eqb_of_ne ne).eqSymm
  · let C : List (Fm PTm n) := (k ≐ succ (pred k)) :: Γ
    have hk : C ⊢[PRAAx] k ≐ succ (pred k) := Prf.hyp0
    exact GcdFiber.eqb_iff (.impI (GcdFiber.dvd_cancel hp.wk.wk hk.wk Prf.hyp0))
      (.impI (GcdFiber.dvd_mul_both hp.wk.wk hk.wk Prf.hyp0))

/-- Split a weighted term using an equality indicator and its complement. -/
theorem split_weight {s t X H : PTm n} (h : ((s ≐ t) :: Γ) ⊢[PRAAx] H ≐ X) :
    Γ ⊢[PRAAx] X ≐ eqb s t * H + monus one (eqb s t) * X := by
  refine .orE (eq_or_ne s t) ?_ ?_
  · have h₁ := eqb_of_eq (Prf.hyp0 (Γ := Γ) (φ := s ≐ t))
    have h₀ := Common.eqb_compl_zero_of_eq (Prf.hyp0 (Γ := Γ) (φ := s ≐ t))
    ipra_lc -(𝔞 H * natEq h₁) - natEq h - 𝔞 X * natEq h₀
  · have h₀ := eqb_of_ne (Prf.hyp0 (Γ := Γ) (φ := neg (s ≐ t)))
    have h₁ := Common.eqb_compl_one_of_ne (Prf.hyp0 (Γ := Γ) (φ := neg (s ≐ t)))
    ipra_lc -(𝔞 H * natEq h₀) - 𝔞 X * natEq h₁

private theorem nonmultiple_divisor {p a d : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] dvd d (p * pw p a)) (hn : Γ ⊢[PRAAx] neg (dvd p d)) : Γ ⊢[PRAAx] d ≐ one := by
  have pp := prime_eq_succ_pred hp
  have pd := pos_of_dvd (pos_mul pp (pos_pw pp a)) hd
  have g := cop_pow pd (gcd_comm_one pd (gcd_prime hp hn)) (succ a)
  have h := LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep.congrGcd (Γ := Γ) (.eqRefl d)
    ((mul_comm p (pw p a)).eqTrans (pw_succ p a).eqSymm)
  exact eq_one_of_coprime_dvd pd (h.eqTrans g) hd

/-- Among the divisors of `p · p^a` not divisible by `p`, only `1` contributes to a weight with value one there. -/
theorem rest_weight {p d w : PTm n} (hp : Γ ⊢[PRAAx] prime p) (a : PTm n)
    (hw : ((one ≐ d) :: Γ) ⊢[PRAAx] w ≐ one) :
    Γ ⊢[PRAAx] monus one (eqb (rem d p) zero) * (eqb (rem (p * pw p a) d) zero * w) ≐ eqb one d * one := by
  refine .orE (eq_or_ne one d) ?_ ?_
  · let Δ : List (Fm PTm n) := (one ≐ d) :: Γ
    have d1 : Δ ⊢[PRAAx] one ≐ d := Prf.hyp0
    have hp2 := (Mobius.prime_two hp).wk (ψ := one ≐ d)
    have r : Δ ⊢[PRAAx] rem d p ≐ one :=
      (congrAp2 remF d1.eqSymm (.eqRefl _)).eqTrans (Euler.rem_small hp2 hp2)
    have hn : Δ ⊢[PRAAx] neg (dvd p d) := .impI (succ_ne_zero' _ (r.wk.eqSymm.eqTrans Prf.hyp0))
    have hd : Δ ⊢[PRAAx] dvd d (p * pw p a) :=
      (congrAp2 remF (.eqRefl _) d1.eqSymm).eqTrans (rem_one _)
    have wl := congrMul (Common.eqb_compl_one_of_ne hn) (congrMul (eqb_of_eq hd) hw)
    have wr := congrMul (eqb_of_eq d1) (.eqRefl one)
    exact wl.eqTrans ((one_mul _).eqTrans wr.eqSymm)
  · have hne : (neg (one ≐ d) :: Γ) ⊢[PRAAx] neg (one ≐ d) := Prf.hyp0
    have zr : (neg (one ≐ d) :: Γ) ⊢[PRAAx] eqb one d * one ≐ zero :=
      mul_eq_zero_of_left (eqb_of_ne hne)
    refine Prf.eqTrans ?_ zr.eqSymm
    refine .orE (eq_or_ne (rem d p) zero) ?_ ?_
    · exact mul_eq_zero_of_left (Common.eqb_compl_zero_of_eq Prf.hyp0)
    · refine .orE (eq_or_ne (rem (p * pw p a) d) zero) ?_ ?_
      · exact .botE _ (.impE hne.wk.wk (nonmultiple_divisor hp.wk.wk.wk Prf.hyp0 Prf.hyp1).eqSymm)
      · exact mul_eq_zero_of_right (mul_eq_zero_of_left (eqb_of_ne Prf.hyp0))

/-- The split of one divisor term: `[d ∣ pQ] d = [p ∣ d] h(d/p) + (1 − [p ∣ d]) [d ∣ pQ] d`. -/
theorem split_pt {p Q : PTm n} (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (d : PTm n) :
    Γ ⊢[PRAAx] eqb (rem (p * Q) d) zero * d ≐
      eqb (rem d p) zero * inst2 hB (quo d p) (pairT p Q) + monus one (eqb (rem d p) zero) * (eqb (rem (p * Q) d) zero * d) := by
  refine split_weight ?_
  have e := (eq_of_rem_zero (x := d) hp.wk Prf.hyp0).eqSymm
  exact (hB_at _ _ _).eqTrans
    (congrMul (congrEqb' (congrAp2 remF (.eqRefl _) e) (.eqRefl _)) e)

/-- The non-multiples of `p` dividing `p · p^a`: only `d = 1`. -/
theorem rest_pt {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) (a d : PTm n) :
    Γ ⊢[PRAAx] monus one (eqb (rem d p) zero) * (eqb (rem (p * pw p a) d) zero * d) ≐ eqb one d * one :=
  rest_weight hp a Prf.hyp0.eqSymm

alias sh_pw := PhiEvenPow.shift_pw'
theorem sh_P (p a : PTm n) : Syn.shift (p * pw p a) = Syn.shift p * pw (Syn.shift p) (Syn.shift a) := by
  simp [Syn.shift]

end LeanProofs.IPRA.AnalyticNumberTheory.SigmaPrimePower
