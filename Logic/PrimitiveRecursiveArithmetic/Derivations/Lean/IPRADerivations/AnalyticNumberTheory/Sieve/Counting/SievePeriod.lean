import IPRADerivations.AnalyticNumberTheory.Sieve.Counting.SieveRecursion

/-!
# The period of the sieve count

Packet: `analytic-number-theory/prime-counting-ipra`, `sections/sieve.tex`, after `eq:sv-ie`: "Put
`Q = ∏_i q_i` and `D = ∏_i (q_i − 1)`. […] `F(N + Q) − F(N) = D`. In particular `F(tQ + u) = tD + F(u)`."

For the count `Φ(x; P) = #{1 ≤ m ≤ x : gcd(m, P) = 1}` of `SieveRecursion` and every modulus `P ≥ 1`
(`D = φ(P)`; for a product of distinct primes `φ(P) = ∏ (q_i − 1)`):

    Φ(x + P; P) = Φ(x; P) + φ(P)                                                  (**`phi_period`**).

Splitting the unshifted coprime count at the end of the first period gives the unshifted formula
(`totient_period`). The count on `1 ≤ m ≤ x` follows by cancelling the contribution at zero.

* `rem_self'`, `cop_period`: `P mod P = 0` and `[gcd(m + P, P) = 1] = [gcd(m, P) = 1]`;
* `period_one`: `Φ(P; P) = φ(P)`;
* **`phi_period`** gives `Φ(x + P; P) = Φ(x; P) + φ(P)`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.SievePeriod

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (congrSg congrEqb' zero_mul_l)
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusBounds (shift_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.SieveRecursion (Phi)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Periodicity of the term -/

theorem add_alg (m P : PTm n) : Γ ⊢[PRAAx] m + P ≐ P * one + m := by ipra_ring

theorem self_alg (P : PTm n) : Γ ⊢[PRAAx] P ≐ P * one + zero := by ipra_ring

/-- `P mod P = 0`. -/
theorem rem_self' {P : PTm n} (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) : Γ ⊢[PRAAx] rem P P ≐ zero :=
  (congrAp2 remF (self_alg P) (.eqRefl _)).eqTrans ((rem_add_mul hP one zero).eqTrans (rem_zero P))

private theorem cop_period_mul {P : PTm n} (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) (c m : PTm n) :
    Γ ⊢[PRAAx] eqb (gcd (P * c + m) P) one ≐ eqb (gcd m P) one :=
  congrEqb' ((gcd_rem hP (P * c + m)).eqSymm.eqTrans
    ((congrGcd (rem_add_mul hP c m) (.eqRefl _)).eqTrans (gcd_rem hP m))) (.eqRefl _)

/-- `[gcd(m + P, P) = 1] = [gcd(m, P) = 1]`. -/
theorem cop_period {P : PTm n} (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) (m : PTm n) :
    Γ ⊢[PRAAx] eqb (gcd (m + P) P) one ≐ eqb (gcd m P) one :=
  (congrEqb' (congrGcd (add_alg m P) (.eqRefl _)) (.eqRefl _)).eqTrans (cop_period_mul hP one m)

/-- Offsetting a coprime count by a multiple of the modulus preserves the count. -/
theorem totient_tail {a c P : PTm n} (hP : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (ha : Γ ⊢[PRAAx] a ≐ P * c) (x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (offB totBody)) x (pairT a P) ≐ ap2 (sumF totBody) x P := by
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  rw [shift_pairT]
  refine (inst2_offB_pair totBody _ _ _).eqTrans ?_
  have shifted : Γ.map Fm.shift ⊢[PRAAx] Syn.shift a ≐ Syn.shift P * Syn.shift c := by
    simpa [Fm.shift, Syn.shift] using ha.shift
  refine (congrInst2 totBody (congrAdd shifted.wk (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  rw [inst2_tot, inst2_tot]
  exact cop_period_mul (shift_pos hP).wk _ _

/-- Adding one period adds exactly the coprime residues in that period. -/
theorem totient_period {P : PTm n} (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) (x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF totBody) (x + P) P ≐ ap2 (sumF totBody) x P + phi P := by
  refine (congrAp2 (sumF totBody) (add_comm x P) (.eqRefl _)).eqTrans ((sum_split totBody P x P).eqTrans ?_)
  exact (congrAdd (.eqRefl _) (totient_tail hP (c := one) ((mul_comm _ _).eqTrans (one_mul _)).eqSymm x)).eqTrans
    (add_comm _ _)

/-! ## One period -/

theorem one_mul_l {s X : PTm n} (h : Γ ⊢[PRAAx] s ≐ one) : Γ ⊢[PRAAx] s * X ≐ X := by
  ipra_lc 𝔞 X * natEq h

theorem cancel_alg {A t0 B C tP : PTm n} (h1 : Γ ⊢[PRAAx] A ≐ t0 + B) (h2 : Γ ⊢[PRAAx] A ≐ C + tP)
    (ht : Γ ⊢[PRAAx] t0 ≐ tP) : Γ ⊢[PRAAx] B ≐ C := by
  ipra_lc -natEq h1 + natEq h2 - natEq ht

private theorem phi_with_zero (x P : PTm n) :
    Γ ⊢[PRAAx] Phi x P + inst2 totBody zero P ≐ ap2 (sumF totBody) (succ x) P := by
  have zeroTerm : Γ ⊢[PRAAx] inst2 coB zero P ≐ zero := by
    rw [inst2_coB]
    exact zero_mul_l sg_zero _
  have positiveTerms : Γ ⊢[PRAAx] ap2 (sumF (shiftBody coB)) x P ≐ ap2 (sumF (shiftBody totBody)) x P := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    rw [inst2_shiftBody, inst2_shiftBody, inst2_coB, inst2_tot]
    exact one_mul_l (sg_succ _)
  have shifted := (sum_shift (Γ := Γ) coB x P).eqTrans
    ((congrAdd zeroTerm positiveTerms).eqTrans (zero_add _))
  exact ((congrAdd shifted (.eqRefl _)).eqTrans (add_comm _ _)).eqTrans (sum_shift totBody x P).eqSymm

/-- `Φ(P; P) = φ(P)`: a full period has `φ(P)` members coprime to `P`. -/
theorem period_one {P : PTm n} (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) : Γ ⊢[PRAAx] Phi P P ≐ phi P := by
  have endpoints : Γ ⊢[PRAAx] inst2 totBody zero P ≐ inst2 totBody P P := by
    rw [inst2_tot, inst2_tot]
    exact congrEqb' ((congrGcd (rem_self' hP).eqSymm (.eqRefl _)).eqTrans (gcd_rem hP P)) (.eqRefl _)
  exact add_right_cancel ((congrAdd (.eqRefl _) endpoints).eqSymm.eqTrans
    ((phi_with_zero P P).eqTrans (sum_succ' totBody P P)))

/-! ## Base and successor steps -/

theorem step_alg {U' U T1 V' V T2 ph : PTm n} (a : Γ ⊢[PRAAx] U' ≐ U + T1) (b : Γ ⊢[PRAAx] V' ≐ V + T2)
    (ih : Γ ⊢[PRAAx] U ≐ V + ph) (t : Γ ⊢[PRAAx] T1 ≐ T2) : Γ ⊢[PRAAx] U' ≐ V' + ph := by
  ipra_lc natEq a - natEq b + natEq ih + natEq t

theorem period_zero {P : PTm n} (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) :
    Γ ⊢[PRAAx] Phi (zero + P) P ≐ Phi zero P + phi P := by
  have ss := sum_succ' (Γ := Γ) coB zero P
  rw [inst2_coB] at ss
  have U0 : Γ ⊢[PRAAx] Phi zero P ≐ zero :=
    ss.eqTrans ((congrAdd (sum_zero coB P) (zero_mul_l sg_zero _)).eqTrans (zero_add zero))
  have e : Γ ⊢[PRAAx] Phi (zero + P) P ≐ phi P :=
    (congrAp2 (sumF coB) (congrSucc (zero_add P)) (.eqRefl _)).eqTrans (period_one hP)
  exact e.eqTrans ((zero_add _).eqSymm.eqTrans (congrAdd U0.eqSymm (.eqRefl _)))

theorem period_succ {x P : PTm n} (hP : Γ ⊢[PRAAx] P ≐ succ (pred P))
    (ih : Γ ⊢[PRAAx] Phi (x + P) P ≐ Phi x P + phi P) :
    Γ ⊢[PRAAx] Phi (succ x + P) P ≐ Phi (succ x) P + phi P := by
  have e1 : Γ ⊢[PRAAx] Phi (succ x + P) P ≐ Phi (succ (x + P)) P :=
    congrAp2 (sumF coB) (congrSucc (succ_add x P)) (.eqRefl _)
  have s1 := sum_succ' (Γ := Γ) coB (succ (x + P)) P
  have s2 := sum_succ' (Γ := Γ) coB (succ x) P
  rw [inst2_coB] at s1 s2
  have per : Γ ⊢[PRAAx] eqb (gcd (succ (x + P)) P) one ≐ eqb (gcd (succ x) P) one :=
    (congrEqb' (congrGcd (succ_add x P).eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans (cop_period hP (succ x))
  have t : Γ ⊢[PRAAx] sg (succ (x + P)) * eqb (gcd (succ (x + P)) P) one ≐
      sg (succ x) * eqb (gcd (succ x) P) one :=
    congrMul ((sg_succ _).eqTrans (sg_succ _).eqSymm) per
  exact e1.eqTrans (step_alg s1 s2 ih t)

/-- Variables: `0 = x`, `1 = P`. -/
abbrev perF : Fm PTm 2 :=
  (var 1 ≐ succ (pred (var 1))) ⟶
    (ap2 (sumF coB) (succ (var 0 + var 1)) (var 1) ≐ ap2 (sumF coB) (succ (var 0)) (var 1) + phi (var 1))

/-- **The period of the sieve count**. `Φ(x + P; P) = Φ(x; P) + φ(P)` for `P ≥ 1`. -/
theorem phi_period {P : PTm n} (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) (x : PTm n) :
    Γ ⊢[PRAAx] Phi (x + P) P ≐ Phi x P + phi P := by
  refine add_right_cancel (c := inst2 totBody zero P) ((phi_with_zero (x + P) P).eqTrans ?_)
  refine (congrAp2 (sumF totBody) (succ_add x P).eqSymm (.eqRefl _)).eqTrans ?_
  refine (totient_period hP (succ x)).eqTrans ((congrAdd (phi_with_zero x P).eqSymm (.eqRefl _)).eqTrans ?_)
  exact ((add_assoc _ _ _).eqTrans (congrAdd (.eqRefl _) (add_comm _ _))).eqTrans (add_assoc _ _ _).eqSymm

theorem per_open : ([] : List (Fm PTm 2)) ⊢[PRAAx] perF :=
  .impI (phi_period Prf.hyp0 (var 0))

end LeanProofs.IPRA.AnalyticNumberTheory.SievePeriod
