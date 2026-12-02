import IPRADerivations.AnalyticNumberTheory.GRH.EvaluatorTable
import IPRADerivations.AnalyticNumberTheory.GRH.RealCharClosure
import IPRADerivations.AnalyticNumberTheory.GRH.CrtTwist

/-!
# GRH in iPRA, step 64: the evaluator at the quadratic and the twisted characters

Step 63 (`GRH/EvaluatorTable`) computes the eigenvalue of the regularized vector `Ũ = (Ũ⁺, Ũ⁻)` at a real
character `χ = χ⁺ − χ⁻` under the hypothesis that the two parts have equal *unit-weighted* sums,
`Σ_{c<q} S(c) χ⁺(c, t) = Σ_{c<q} S(c) χ⁻(c, t)` (`reg_eval_mean_zero`, with `S = gaUnitB`,
`S(c) = [gcd(c, q) = 1]`, and the weighted sums the sums of `gaEvB gaUnitB χ^±` at `⟨q, t⟩`). The compiled
orthogonality results are unweighted: `QuadraticOrthogonality.quad_orth` (`Σ_{c<p} quadP = Σ_{c<p} quadM`)
and `CrtTwist.crt_fiber_sum` (one residue class modulo `Q`). This module supplies the weighted hypothesis
for the quadratic character modulo an odd prime `p` (parameter `p`) and for the twisted character
`quadTwistP`/`quadTwistM` of `GRH/RealCharClosure` (the quadratic character modulo `d` times the principal
character modulo `Q`, both lifted to `d · Q`, parameter `quadTwistPar d Q = ⟨⟨d, d⟩, ⟨Q, Q⟩⟩`), and states the
evaluator's eigenvalue at both.

**Results.**

1. `unit_absorb` (any body `χ`): if `χ(c, t) = S(c, q) · χ(c, t)` for `c < q` (an `Fm.all` hypothesis in
   the shape of `sum_congr_bounded`), the weighted sum is the plain sum,
   `Σ_{c<q} S(c, q) χ(c, t) = Σ_{c<q} χ(c, t)`.
2. `quad_unit_factor` (`quad_unit_factorP`, `quad_unit_factorM`): `quadP` and `quadM` (parameter `p`) satisfy
   the hypothesis of 1 for every `p`: each is `[gcd(c, p) = 1] · X`, and a bit is idempotent as a factor
   (`EvaluatorTable.et_bit_idem`).
3. `quad_hz` (odd prime `p`): the weighted hypothesis for the quadratic character, from 1, 2 and `quad_orth`.
4. For an odd prime `d`, `Q ≥ 1` and `gcd(Q, d) = 1` (the form `CrtTwist.crt_fiber_sum` wants):
   * `twist_unit_factor` (`twist_unit_factorP`, `twist_unit_factorM`): the twisted parts satisfy the
     hypothesis of 1 with `q = d · Q`, `t = quadTwistPar d Q`. Pointwise the twisted parts read
     `quadP(c mod d, d) · prinP(c mod Q, Q)` and `quadM(c mod d, d) · prinP(c mod Q, Q)` (`mzb_twistP_at`,
     `mzb_twistM_at`, through `rcc_readP`/`rcc_readM`/`rcc_lift_read`); such a product vanishes unless
     `gcd(c mod d, d) = gcd(c mod Q, Q) = 1`, and then `gcd(c, d Q) = 1` (`Multiplicative.cop_both`,
     `Multiplicative.gcd_rem`), so `S(c, d Q) = 1` (`mzb_gate`, `mzb_absorb_of`).
   * `twist_sum` (`twist_sumP`, `twist_sumM`): `Σ_{c<dQ} twistP(c) = (Σ_{b<d} quadP(b, d)) · Σ_{g<Q} prinP(g, Q)`
     and the same with `quadM`. The product `F(c mod d, d) · prinP(c mod Q, Q)` is the row sum
     `Σ_{g<Q} cell(c, g)` of the cell `twCellB F` (`cell(c, g) = twistB F (c, ⟨⟨Q, d⟩, ⟨g, d⟩⟩) · prinP(g, Q)`,
     collapsed by `ga_sum_single` at `g = c mod Q`, `mzb_row`); `Core/Fubini.fubini` exchanges the sums, each
     column is `prinP(g, Q) · Σ_{c<dQ} twistB F = prinP(g, Q) · Σ_{b<d} F(b, d)` (`gev_sum_scale`, then
     `crt_fiber_sum` after `d Q = Q d`, `mzb_col`), and `gev_sum_scale` pulls the constant out of the outer sum
     (`mzb_fiber_sum`).
5. `twist_hz`: the weighted hypothesis for the twisted character, from 1, 4 and `quad_orth`.
6. `reg_eval_quad`, `reg_eval_twist`: `reg_eval_mean_zero` at the two characters, i.e.
   `evP (Ũ⁺, Ũ⁻) = b q φ(q) · evP (A, 0) + K` and `evM (Ũ⁺, Ũ⁻) = b q φ(q) · evM (A, 0) + K` with the same
   `K`; `reg_series_quad`, `reg_series_twist` rewrite `evP (A, 0)`, `evM (A, 0)` as the truncated character
   series (`tab_eval_pos`, `tab_eval_neg`), so the signed value of `Ũ` is `b q φ(q)` times the truncated
   (twisted) series.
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

/-! ## Target 1: absorbing the unit weight -/

/-- Target 1: if `χ(c, t) = S(c, q) · χ(c, t)` for all `c < q`, then
`Σ_{c<q} S(c, q) χ(c, t) = Σ_{c<q} χ(c, t)`. -/
theorem unit_absorb (χ : PTm 2) {q t : PTm k}
    (hu : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      (inst2 χ (var 0) (Syn.shift t) ≐ inst2 gaUnitB (var 0) (Syn.shift q) * inst2 χ (var 0) (Syn.shift t)))) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB χ)) q (pairT q t) ≐ ap2 (sumF χ) q t := by
  refine sum_congr_bounded (gaEvB gaUnitB χ) χ (pairT q t) t q (.allI (.impI ?_))
  rw [shift_pairT]
  have h : (lt (var 0) (Syn.shift q) :: Γ.map Fm.shift) ⊢[PRAAx]
      inst2 χ (var 0) (Syn.shift t) ≐ inst2 gaUnitB (var 0) (Syn.shift q) * inst2 χ (var 0) (Syn.shift t) :=
    Prf.impE hu.allOpen.wk Prf.hyp0
  exact (gev_ev_at gaUnitB χ (var 0) (Syn.shift q) (Syn.shift t)).eqTrans h.eqSymm

/-! ## Target 2: the quadratic character carries its unit factor -/

/-- `χp(c) = S(c, p) · χp(c)`: `χp = [gcd(c, p) = 1] · rb p c` and the bit is idempotent. -/
theorem mzb_quadP_unit (c p : PTm k) :
    Γ ⊢[PRAAx] inst2 quadP c p ≐ inst2 gaUnitB c p * inst2 quadP c p := by
  have e : Γ ⊢[PRAAx] inst2 quadP c p ≐ eqb (gcd c p) (succ zero) * rb p c := by
    rw [inst2_quadP]; exact .eqRefl _
  exact e.eqTrans ((et_bit_idem (gcd c p) (succ zero) (rb p c)).eqTrans
    (congrMul (et_unit_at c p).eqSymm e.eqSymm))

/-- `χm(c) = S(c, p) · χm(c)`. -/
theorem mzb_quadM_unit (c p : PTm k) :
    Γ ⊢[PRAAx] inst2 quadM c p ≐ inst2 gaUnitB c p * inst2 quadM c p := by
  have e : Γ ⊢[PRAAx] inst2 quadM c p ≐ eqb (gcd c p) (succ zero) * monus (succ zero) (rb p c) := by
    rw [inst2_quadM]; exact .eqRefl _
  exact e.eqTrans ((et_bit_idem (gcd c p) (succ zero) (monus (succ zero) (rb p c))).eqTrans
    (congrMul (et_unit_at c p).eqSymm e.eqSymm))

/-- Target 2, positive part, in the shape of `unit_absorb`'s hypothesis (`q = t = p`). -/
theorem quad_unit_factorP (p : PTm k) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift p) ⟶
      (inst2 quadP (var 0) (Syn.shift p) ≐
        inst2 gaUnitB (var 0) (Syn.shift p) * inst2 quadP (var 0) (Syn.shift p))) :=
  .allI (.impI (mzb_quadP_unit (var 0) (Syn.shift p)))

/-- Target 2, negative part. -/
theorem quad_unit_factorM (p : PTm k) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift p) ⟶
      (inst2 quadM (var 0) (Syn.shift p) ≐
        inst2 gaUnitB (var 0) (Syn.shift p) * inst2 quadM (var 0) (Syn.shift p))) :=
  .allI (.impI (mzb_quadM_unit (var 0) (Syn.shift p)))

/-- Target 2: both parts. -/
theorem quad_unit_factor (p : PTm k) :
    Γ ⊢[PRAAx] (Fm.all (lt (var 0) (Syn.shift p) ⟶
        (inst2 quadP (var 0) (Syn.shift p) ≐
          inst2 gaUnitB (var 0) (Syn.shift p) * inst2 quadP (var 0) (Syn.shift p)))) ⋏
      (Fm.all (lt (var 0) (Syn.shift p) ⟶
        (inst2 quadM (var 0) (Syn.shift p) ≐
          inst2 gaUnitB (var 0) (Syn.shift p) * inst2 quadM (var 0) (Syn.shift p)))) :=
  .andI (quad_unit_factorP p) (quad_unit_factorM p)

/-! ## Target 3: the weighted orthogonality of the quadratic character -/

/-- Target 3: `Σ_{c<p} S(c) χp(c) = Σ_{c<p} S(c) χm(c)` for an odd prime `p`. -/
theorem quad_hz {p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB quadP)) p (pairT p p) ≐
      ap2 (sumF (gaEvB gaUnitB quadM)) p (pairT p p) := by
  have aP : Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB quadP)) p (pairT p p) ≐ ap2 (sumF quadP) p p :=
    unit_absorb quadP (quad_unit_factorP p)
  have aM : Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB quadM)) p (pairT p p) ≐ ap2 (sumF quadM) p p :=
    unit_absorb quadM (quad_unit_factorM p)
  exact aP.eqTrans ((quad_orth hp hodd).eqTrans aM.eqSymm)

/-! ## Target 6, quadratic part: the evaluator at the quadratic character -/

/-- Target 6 (quadratic character modulo an odd prime `p`, `q = t = p`): the eigenvalue of the regularized
vector is `b p φ(p)` times the evaluation of the table, plus the common constant `K`. -/
theorem reg_eval_quad (W : PTm 2) {N p y a b : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hodd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] (evP (regPB W) (regMB W) quadP quadM p (regPar N p y a b) p ≐
        regKt p b * evP (tabB W) (zero : PTm 2) quadP quadM p (tabPar N p y) p + regK W quadP N p y a b p) ⋏
      (evM (regPB W) (regMB W) quadP quadM p (regPar N p y a b) p ≐
        regKt p b * evM (tabB W) (zero : PTm 2) quadP quadM p (tabPar N p y) p + regK W quadP N p y a b p) :=
  reg_eval_mean_zero W quadP quadM (N := N) (y := y) (a := a) (b := b) (quad_hz hp hodd)

/-- Target 6 with the table evaluated: `evP (Ũ⁺, Ũ⁻) = b p φ(p) · Σ_{n<N} [gcd(n+1, p) = 1] W(n+1, y) χp((n+1) mod p)
+ K`, and the same for `evM` with `χm`. -/
theorem reg_series_quad (W : PTm 2) {N p y a b : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hodd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] (evP (regPB W) (regMB W) quadP quadM p (regPar N p y a b) p ≐
        regKt p b * ap2 (sumF (tabSerB W quadP)) N (pairT p (pairT y p)) + regK W quadP N p y a b p) ⋏
      (evM (regPB W) (regMB W) quadP quadM p (regPar N p y a b) p ≐
        regKt p b * ap2 (sumF (tabSerB W quadM)) N (pairT p (pairT y p)) + regK W quadP N p y a b p) := by
  have hz := quad_hz hp hodd
  have h1 : Γ ⊢[PRAAx] le (succ zero) p := rcc_prime_one_le hp
  have eP : Γ ⊢[PRAAx] evP (tabB W) (zero : PTm 2) quadP quadM p (tabPar N p y) p ≐
      ap2 (sumF (tabSerB W quadP)) N (pairT p (pairT y p)) :=
    tab_eval_pos W quadP quadM (N := N) (y := y) (t := p) h1
  have eM : Γ ⊢[PRAAx] evM (tabB W) (zero : PTm 2) quadP quadM p (tabPar N p y) p ≐
      ap2 (sumF (tabSerB W quadM)) N (pairT p (pairT y p)) :=
    tab_eval_neg W quadP quadM (N := N) (y := y) (t := p) h1
  exact .andI
    ((reg_eval_mean_zero_pos W quadP quadM (N := N) (y := y) (a := a) (b := b) hz).eqTrans
      (congrAdd (congrMul (.eqRefl _) eP) (.eqRefl _)))
    ((reg_eval_mean_zero_neg W quadP quadM (N := N) (y := y) (a := a) (b := b) hz).eqTrans
      (congrAdd (congrMul (.eqRefl _) eM) (.eqRefl _)))

/-! ## Shifts -/

theorem mzb_sh_par (d Q : PTm k) :
    Syn.shift (quadTwistPar d Q) = quadTwistPar (Syn.shift d) (Syn.shift Q) := by
  show Syn.shift (pairT (pairT d d) (pairT Q Q)) =
    pairT (pairT (Syn.shift d) (Syn.shift d)) (pairT (Syn.shift Q) (Syn.shift Q))
  simp only [shift_pairT]

theorem mzb_sh_sum (F : PTm 2) (a b : PTm k) :
    Syn.shift (ap2 (sumF F) a b) = ap2 (sumF F) (Syn.shift a) (Syn.shift b) := by
  first
  | (simp only [Syn.shift, subst_ap2]; done)
  | (simp [Syn.shift]; done)

/-! ## Target 4(a): reading the twisted character and its unit factor -/

/-- The lifted principal negative part vanishes. -/
theorem mzb_prinM_lift (c Q : PTm k) : Γ ⊢[PRAAx] inst2 (liftB prinM) c (pairT Q Q) ≐ zero := by
  refine (rcc_lift_read prinM c Q Q).eqTrans ?_
  rw [inst2_prinM]
  exact .eqRefl _

/-- `twistP(c) = quadP(c mod d, d) · prinP(c mod Q, Q)`. -/
theorem mzb_twistP_at (c d Q : PTm k) :
    Γ ⊢[PRAAx] inst2 quadTwistP c (quadTwistPar d Q) ≐ inst2 quadP (rem c d) d * inst2 prinP (rem c Q) Q := by
  have r : Γ ⊢[PRAAx] inst2 quadTwistP c (quadTwistPar d Q) ≐
      inst2 (liftB quadP) c (pairT d d) * inst2 (liftB prinP) c (pairT Q Q) +
        inst2 (liftB quadM) c (pairT d d) * inst2 (liftB prinM) c (pairT Q Q) :=
    rcc_readP (liftB quadP) (liftB quadM) (liftB prinP) (liftB prinM) c (pairT d d) (pairT Q Q)
  have e : Γ ⊢[PRAAx] inst2 (liftB quadP) c (pairT d d) * inst2 (liftB prinP) c (pairT Q Q) +
        inst2 (liftB quadM) c (pairT d d) * inst2 (liftB prinM) c (pairT Q Q) ≐
      inst2 quadP (rem c d) d * inst2 prinP (rem c Q) Q :=
    (congrAdd (congrMul (rcc_lift_read quadP c d d) (rcc_lift_read prinP c Q Q))
      (mul_eq_zero_of_right (mzb_prinM_lift c Q))).eqTrans (add_zero _)
  exact r.eqTrans e

/-- `twistM(c) = quadM(c mod d, d) · prinP(c mod Q, Q)`. -/
theorem mzb_twistM_at (c d Q : PTm k) :
    Γ ⊢[PRAAx] inst2 quadTwistM c (quadTwistPar d Q) ≐ inst2 quadM (rem c d) d * inst2 prinP (rem c Q) Q := by
  have r : Γ ⊢[PRAAx] inst2 quadTwistM c (quadTwistPar d Q) ≐
      inst2 (liftB quadP) c (pairT d d) * inst2 (liftB prinM) c (pairT Q Q) +
        inst2 (liftB quadM) c (pairT d d) * inst2 (liftB prinP) c (pairT Q Q) :=
    rcc_readM (liftB quadP) (liftB quadM) (liftB prinP) (liftB prinM) c (pairT d d) (pairT Q Q)
  have e : Γ ⊢[PRAAx] inst2 (liftB quadP) c (pairT d d) * inst2 (liftB prinM) c (pairT Q Q) +
        inst2 (liftB quadM) c (pairT d d) * inst2 (liftB prinP) c (pairT Q Q) ≐
      inst2 quadM (rem c d) d * inst2 prinP (rem c Q) Q :=
    (congrAdd (mul_eq_zero_of_right (mzb_prinM_lift c Q))
      (congrMul (rcc_lift_read quadM c d d) (rcc_lift_read prinP c Q Q))).eqTrans (zero_add _)
  exact r.eqTrans e

/-- A value that vanishes unless `gcd(c, q) = 1` is absorbed by `S(c, q)`. -/
theorem mzb_absorb_of {T c q : PTm k} (h : Γ ⊢[PRAAx] (T ≐ zero) ⋎ (gcd c q ≐ succ zero)) :
    Γ ⊢[PRAAx] T ≐ inst2 gaUnitB c q * T := by
  refine .orE h ?_ ?_
  · have h0 : ((T ≐ zero) :: Γ) ⊢[PRAAx] T ≐ zero := Prf.hyp0
    exact h0.eqTrans (mul_eq_zero_of_right (a := inst2 gaUnitB c q) h0).eqSymm
  · have h1 : ((gcd c q ≐ succ zero) :: Γ) ⊢[PRAAx] inst2 gaUnitB c q ≐ succ zero :=
      (et_unit_at c q).eqTrans (eqb_of_eq Prf.hyp0)
    exact ((congrMul h1 (.eqRefl T)).eqTrans (one_mul T)).eqSymm

/-- `F(c mod d, d) · prinP(c mod Q, Q)` is `0` or `gcd(c, d Q) = 1`, when `F` carries its unit factor
modulo `d` and `d, Q ≥ 1`. -/
theorem mzb_gate (F : PTm 2) {c d Q : PTm k} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hF : Γ ⊢[PRAAx] inst2 F (rem c d) d ≐ inst2 gaUnitB (rem c d) d * inst2 F (rem c d) d) :
    Γ ⊢[PRAAx] (inst2 F (rem c d) d * inst2 prinP (rem c Q) Q ≐ zero) ⋎ (gcd c (d * Q) ≐ succ zero) := by
  refine .orE (Common.eqb_zero_or_one (gcd (rem c d) d) (succ zero)) ?_ ?_
  · let Δ : List (Fm PTm k) := (eqb (gcd (rem c d) d) (succ zero) ≐ zero) :: Γ
    have u0 : Δ ⊢[PRAAx] inst2 gaUnitB (rem c d) d ≐ zero := (et_unit_at (rem c d) d).eqTrans Prf.hyp0
    have a0 : Δ ⊢[PRAAx] inst2 F (rem c d) d ≐ zero := hF.wk.eqTrans (mul_eq_zero_of_left u0)
    have z : Δ ⊢[PRAAx] inst2 F (rem c d) d * inst2 prinP (rem c Q) Q ≐ zero := mul_eq_zero_of_left a0
    exact .orI₁ z
  · refine .orE (Common.eqb_zero_or_one (gcd (rem c Q) Q) (succ zero)).wk ?_ ?_
    · let Δ : List (Fm PTm k) :=
        (eqb (gcd (rem c Q) Q) (succ zero) ≐ zero) :: (eqb (gcd (rem c d) d) (succ zero) ≐ one) :: Γ
      have p0 : Δ ⊢[PRAAx] inst2 prinP (rem c Q) Q ≐ zero := by
        rw [inst2_prinP]; exact Prf.hyp0
      have z : Δ ⊢[PRAAx] inst2 F (rem c d) d * inst2 prinP (rem c Q) Q ≐ zero := mul_eq_zero_of_right p0
      exact .orI₁ z
    · let Δ : List (Fm PTm k) :=
        (eqb (gcd (rem c Q) Q) (succ zero) ≐ one) :: (eqb (gcd (rem c d) d) (succ zero) ≐ one) :: Γ
      have g1 : Δ ⊢[PRAAx] gcd c d ≐ one :=
        (AnalyticNumberTheory.Multiplicative.gcd_rem hd.wk.wk c).eqSymm.eqTrans (Common.eq_of_eqb Prf.hyp1)
      have g2 : Δ ⊢[PRAAx] gcd c Q ≐ one :=
        (AnalyticNumberTheory.Multiplicative.gcd_rem hQ.wk.wk c).eqSymm.eqTrans (Common.eq_of_eqb Prf.hyp0)
      have g : Δ ⊢[PRAAx] gcd c (d * Q) ≐ one :=
        AnalyticNumberTheory.Multiplicative.cop_both hd.wk.wk hQ.wk.wk g1 g2
      exact .orI₂ g

/-- `twistP(c) = S(c, d Q) · twistP(c)` for `d, Q ≥ 1`. -/
theorem mzb_twistP_unit {c d Q : PTm k} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) :
    Γ ⊢[PRAAx] inst2 quadTwistP c (quadTwistPar d Q) ≐
      inst2 gaUnitB c (d * Q) * inst2 quadTwistP c (quadTwistPar d Q) := by
  have e : Γ ⊢[PRAAx] inst2 quadTwistP c (quadTwistPar d Q) ≐ inst2 quadP (rem c d) d * inst2 prinP (rem c Q) Q :=
    mzb_twistP_at c d Q
  have g : Γ ⊢[PRAAx] (inst2 quadP (rem c d) d * inst2 prinP (rem c Q) Q ≐ zero) ⋎ (gcd c (d * Q) ≐ succ zero) :=
    mzb_gate quadP hd hQ (mzb_quadP_unit (rem c d) d)
  have h : Γ ⊢[PRAAx] (inst2 quadTwistP c (quadTwistPar d Q) ≐ zero) ⋎ (gcd c (d * Q) ≐ succ zero) :=
    .orE g (.orI₁ (e.wk.eqTrans Prf.hyp0)) (.orI₂ Prf.hyp0)
  exact mzb_absorb_of h

/-- `twistM(c) = S(c, d Q) · twistM(c)` for `d, Q ≥ 1`. -/
theorem mzb_twistM_unit {c d Q : PTm k} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) :
    Γ ⊢[PRAAx] inst2 quadTwistM c (quadTwistPar d Q) ≐
      inst2 gaUnitB c (d * Q) * inst2 quadTwistM c (quadTwistPar d Q) := by
  have e : Γ ⊢[PRAAx] inst2 quadTwistM c (quadTwistPar d Q) ≐ inst2 quadM (rem c d) d * inst2 prinP (rem c Q) Q :=
    mzb_twistM_at c d Q
  have g : Γ ⊢[PRAAx] (inst2 quadM (rem c d) d * inst2 prinP (rem c Q) Q ≐ zero) ⋎ (gcd c (d * Q) ≐ succ zero) :=
    mzb_gate quadM hd hQ (mzb_quadM_unit (rem c d) d)
  have h : Γ ⊢[PRAAx] (inst2 quadTwistM c (quadTwistPar d Q) ≐ zero) ⋎ (gcd c (d * Q) ≐ succ zero) :=
    .orE g (.orI₁ (e.wk.eqTrans Prf.hyp0)) (.orI₂ Prf.hyp0)
  exact mzb_absorb_of h

/-- Target 4(a), positive part, in the shape of `unit_absorb`'s hypothesis (`q = d Q`, `t = quadTwistPar d Q`). -/
theorem twist_unit_factorP {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (d * Q)) ⟶
      (inst2 quadTwistP (var 0) (Syn.shift (quadTwistPar d Q)) ≐
        inst2 gaUnitB (var 0) (Syn.shift (d * Q)) * inst2 quadTwistP (var 0) (Syn.shift (quadTwistPar d Q)))) := by
  have hd' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift d ≐ succ (pred (Syn.shift d)) :=
    Common.pos_shift (prime_eq_succ_pred hp)
  have hQ' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift Q ≐ succ (pred (Syn.shift Q)) :=
    Common.pos_shift (Common.pos_of_one_le hQ)
  refine .allI (.impI ?_)
  simp only [rcc_shift_mul, mzb_sh_par]
  exact mzb_twistP_unit hd'.wk hQ'.wk

/-- Target 4(a), negative part. -/
theorem twist_unit_factorM {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (d * Q)) ⟶
      (inst2 quadTwistM (var 0) (Syn.shift (quadTwistPar d Q)) ≐
        inst2 gaUnitB (var 0) (Syn.shift (d * Q)) * inst2 quadTwistM (var 0) (Syn.shift (quadTwistPar d Q)))) := by
  have hd' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift d ≐ succ (pred (Syn.shift d)) :=
    Common.pos_shift (prime_eq_succ_pred hp)
  have hQ' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift Q ≐ succ (pred (Syn.shift Q)) :=
    Common.pos_shift (Common.pos_of_one_le hQ)
  refine .allI (.impI ?_)
  simp only [rcc_shift_mul, mzb_sh_par]
  exact mzb_twistM_unit hd'.wk hQ'.wk

/-- Target 4(a): both parts. -/
theorem twist_unit_factor {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] (Fm.all (lt (var 0) (Syn.shift (d * Q)) ⟶
        (inst2 quadTwistP (var 0) (Syn.shift (quadTwistPar d Q)) ≐
          inst2 gaUnitB (var 0) (Syn.shift (d * Q)) * inst2 quadTwistP (var 0) (Syn.shift (quadTwistPar d Q))))) ⋏
      (Fm.all (lt (var 0) (Syn.shift (d * Q)) ⟶
        (inst2 quadTwistM (var 0) (Syn.shift (quadTwistPar d Q)) ≐
          inst2 gaUnitB (var 0) (Syn.shift (d * Q)) * inst2 quadTwistM (var 0) (Syn.shift (quadTwistPar d Q))))) :=
  .andI (twist_unit_factorP hp hQ) (twist_unit_factorM hp hQ)

/-! ## Target 4(b): the sum of a twisted part -/

/-- The cell `twistB F (c, ⟨x, ⟨g, snd x⟩⟩) · prinP(g, fst x)`, i.e. at `x = ⟨Q, d⟩`
`[c mod Q = g] · F(c mod d, d) · prinP(g, Q)`: variables `0 = c`, `1 = g`, `2 = x`. -/
def twCellB (F : PTm 2) : PTm 3 :=
  inst2 (twistB F) (var 0) (pairT (var 2) (pairT (var 1) (sndT (var 2)))) * inst2 prinP (var 1) (fstT (var 2))

theorem inst3_twCellB (F : PTm 2) (c g x : PTm k) :
    inst3 (twCellB F) c g x = inst2 (twistB F) c (pairT x (pairT g (sndT x))) * inst2 prinP g (fstT x) := by
  first
  | (simp only [inst3, twCellB, PTm.subst_mul, subst_inst2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; done)
  | (simp only [inst3, twCellB, PTm.subst_mul, subst_inst2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; rfl)
  | (simp [inst3, twCellB]; done)

/-- The cell at `x = ⟨Q, d⟩`. -/
theorem mzb_cell_at (F : PTm 2) (c g Q d : PTm k) :
    Γ ⊢[PRAAx] inst3 (twCellB F) c g (pairT Q d) ≐
      inst2 (twistB F) c (pairT (pairT Q d) (pairT g d)) * inst2 prinP g Q := by
  rw [inst3_twCellB]
  exact congrMul
    (congrInst2 (twistB F) (.eqRefl c) (congrPairT (.eqRefl _) (congrPairT (.eqRefl g) (snd_pair Q d))))
    (congrInst2 prinP (.eqRefl g) (fst_pair Q d))

/-- The cell as a row term: `[c mod Q = g] · F(c mod d, d) · prinP(g, Q)`. -/
theorem mzb_cell_row (F : PTm 2) (g c Q d : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB (twCellB F)) g (pairT c (pairT Q d)) ≐
      (eqb (rem c Q) g * inst2 F (rem c d) d) * inst2 prinP g Q :=
  (ga_row_at (twCellB F) c g (pairT Q d)).eqTrans
    ((mzb_cell_at F c g Q d).eqTrans (congrMul (twistB_at F c Q d g d) (.eqRefl _)))

/-- The cell as a column term: `prinP(g, Q) · twistB F (c, ⟨⟨Q, d⟩, ⟨g, d⟩⟩)`. -/
theorem mzb_cell_col (F : PTm 2) (c g Q d : PTm k) :
    Γ ⊢[PRAAx] inst2 (colB (twCellB F)) c (pairT g (pairT Q d)) ≐
      inst2 prinP g Q * inst2 (twistB F) c (pairT (pairT Q d) (pairT g d)) :=
  (ga_col_at (twCellB F) c g (pairT Q d)).eqTrans ((mzb_cell_at F c g Q d).eqTrans (mul_comm _ _))

/-- The row of `c`: `Σ_{g<Q} cell(c, g) = F(c mod d, d) · prinP(c mod Q, Q)` for `Q ≥ 1`. -/
theorem mzb_row (F : PTm 2) {c Q : PTm k} (d : PTm k) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) :
    Γ ⊢[PRAAx] inst2 (oB (twCellB F)) c (pairT Q (pairT Q d)) ≐ inst2 F (rem c d) d * inst2 prinP (rem c Q) Q := by
  have h1 : Γ ⊢[PRAAx] inst2 (oB (twCellB F)) c (pairT Q (pairT Q d)) ≐
      ap2 (sumF (rowB (twCellB F))) Q (pairT c (pairT Q d)) :=
    oB_at (twCellB F) c Q (pairT Q d)
  have hr : Γ ⊢[PRAAx] lt (rem c Q) Q := AnalyticNumberTheory.Multiplicative.rem_lt' hQ c
  have hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶ (neg (Syn.shift (rem c Q) ≐ var 0) ⟶
      (inst2 (rowB (twCellB F)) (var 0) (Syn.shift (pairT c (pairT Q d))) ≐ zero))) := by
    simp only [shift_pairT, ga_sh_rem]
    refine .allI (.impI (.impI ?_))
    exact (mzb_cell_row F (var 0) (Syn.shift c) (Syn.shift Q) (Syn.shift d)).eqTrans
      (mul_eq_zero_of_left (mul_eq_zero_of_left (eqb_of_ne Prf.hyp0)))
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (rowB (twCellB F))) Q (pairT c (pairT Q d)) ≐
      inst2 (rowB (twCellB F)) (rem c Q) (pairT c (pairT Q d)) :=
    ga_sum_single (rowB (twCellB F)) hr hz
  have hE : Γ ⊢[PRAAx] eqb (rem c Q) (rem c Q) * inst2 F (rem c d) d ≐ inst2 F (rem c d) d :=
    (congrMul (eqb_of_eq (.eqRefl (rem c Q))) (.eqRefl _)).eqTrans (one_mul _)
  have h3 : Γ ⊢[PRAAx] inst2 (rowB (twCellB F)) (rem c Q) (pairT c (pairT Q d)) ≐
      inst2 F (rem c d) d * inst2 prinP (rem c Q) Q :=
    (mzb_cell_row F (rem c Q) c Q d).eqTrans (congrMul hE (.eqRefl _))
  exact h1.eqTrans (h2.eqTrans h3)

/-- The column of `g < Q`: `Σ_{c<dQ} cell(c, g) = (Σ_{b<d} F(b, d)) · prinP(g, Q)` for coprime `Q, d ≥ 1`. -/
theorem mzb_col (F : PTm 2) {Q d g : PTm k} (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (hg : Γ ⊢[PRAAx] lt g Q) :
    Γ ⊢[PRAAx] inst2 (pB (twCellB F)) g (pairT (d * Q) (pairT Q d)) ≐ ap2 (sumF F) d d * inst2 prinP g Q := by
  have h1 : Γ ⊢[PRAAx] inst2 (pB (twCellB F)) g (pairT (d * Q) (pairT Q d)) ≐
      ap2 (sumF (colB (twCellB F))) (d * Q) (pairT g (pairT Q d)) :=
    ga_colSum_at (twCellB F) g (d * Q) (pairT Q d)
  have hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (d * Q)) ⟶
      (inst2 (colB (twCellB F)) (var 0) (Syn.shift (pairT g (pairT Q d))) ≐
        Syn.shift (inst2 prinP g Q) * inst2 (twistB F) (var 0) (Syn.shift (pairT (pairT Q d) (pairT g d))))) := by
    refine .allI (.impI ?_)
    simp only [shift_pairT, ga_sh_inst2]
    exact mzb_cell_col F (var 0) (Syn.shift g) (Syn.shift Q) (Syn.shift d)
  have h2 : Γ ⊢[PRAAx] ap2 (sumF (colB (twCellB F))) (d * Q) (pairT g (pairT Q d)) ≐
      inst2 prinP g Q * ap2 (sumF (twistB F)) (d * Q) (pairT (pairT Q d) (pairT g d)) :=
    gev_sum_scale (colB (twCellB F)) (twistB F) (N := d * Q) (K := inst2 prinP g Q)
      (x := pairT (pairT Q d) (pairT g d)) (y := pairT g (pairT Q d)) hp
  have h3 : Γ ⊢[PRAAx] ap2 (sumF (twistB F)) (d * Q) (pairT (pairT Q d) (pairT g d)) ≐ ap2 (sumF F) d d :=
    (congrAp2 (sumF (twistB F)) (mul_comm d Q) (.eqRefl _)).eqTrans (crt_fiber_sum F d hQ hd hc hg)
  have h4 : Γ ⊢[PRAAx] inst2 prinP g Q * ap2 (sumF (twistB F)) (d * Q) (pairT (pairT Q d) (pairT g d)) ≐
      ap2 (sumF F) d d * inst2 prinP g Q :=
    (congrMul (.eqRefl _) h3).eqTrans (mul_comm _ _)
  exact h1.eqTrans (h2.eqTrans h4)

/-- `Σ_{c<dQ} Σ_{g<Q} cell(c, g) = (Σ_{b<d} F(b, d)) · Σ_{g<Q} prinP(g, Q)` for coprime `Q, d ≥ 1`. -/
theorem mzb_fiber_sum (F : PTm 2) {d Q : PTm k} (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (twCellB F))) (d * Q) (pairT Q (pairT Q d)) ≐
      ap2 (sumF F) d d * ap2 (sumF prinP) Q Q := by
  have hQ' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift Q ≐ succ (pred (Syn.shift Q)) := Common.pos_shift hQ
  have hd' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift d ≐ succ (pred (Syn.shift d)) := Common.pos_shift hd
  have hc' : Γ.map Fm.shift ⊢[PRAAx] gcd (Syn.shift Q) (Syn.shift d) ≐ one :=
    AnalyticNumberTheory.Euler.shift_cop hc
  have hp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      (inst2 (pB (twCellB F)) (var 0) (Syn.shift (pairT (d * Q) (pairT Q d))) ≐
        Syn.shift (ap2 (sumF F) d d) * inst2 prinP (var 0) (Syn.shift Q))) := by
    refine .allI (.impI ?_)
    simp only [shift_pairT, rcc_shift_mul, mzb_sh_sum]
    exact mzb_col F hQ'.wk hd'.wk hc'.wk Prf.hyp0
  have s1 : Γ ⊢[PRAAx] ap2 (sumF (oB (twCellB F))) (d * Q) (pairT Q (pairT Q d)) ≐
      ap2 (sumF (pB (twCellB F))) Q (pairT (d * Q) (pairT Q d)) :=
    fubini (twCellB F) (d * Q) Q (pairT Q d)
  have s2 : Γ ⊢[PRAAx] ap2 (sumF (pB (twCellB F))) Q (pairT (d * Q) (pairT Q d)) ≐
      ap2 (sumF F) d d * ap2 (sumF prinP) Q Q :=
    gev_sum_scale (pB (twCellB F)) prinP (N := Q) (K := ap2 (sumF F) d d) (x := Q)
      (y := pairT (d * Q) (pairT Q d)) hp
  exact s1.eqTrans s2

/-- Target 4(b), positive part: `Σ_{c<dQ} twistP(c) = (Σ_{b<d} quadP(b, d)) · Σ_{g<Q} prinP(g, Q)`. -/
theorem twist_sumP {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF quadTwistP) (d * Q) (quadTwistPar d Q) ≐
      ap2 (sumF quadP) d d * ap2 (sumF prinP) Q Q := by
  have hQ1 : Γ ⊢[PRAAx] Q ≐ succ (pred Q) := Common.pos_of_one_le hQ
  have hd1 : Γ ⊢[PRAAx] d ≐ succ (pred d) := prime_eq_succ_pred hp
  have hQ' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift Q ≐ succ (pred (Syn.shift Q)) := Common.pos_shift hQ1
  have t1 : Γ ⊢[PRAAx] ap2 (sumF quadTwistP) (d * Q) (quadTwistPar d Q) ≐
      ap2 (sumF (oB (twCellB quadP))) (d * Q) (pairT Q (pairT Q d)) := by
    refine sum_congr_bounded quadTwistP (oB (twCellB quadP)) (quadTwistPar d Q) (pairT Q (pairT Q d)) (d * Q)
      (.allI (.impI ?_))
    simp only [mzb_sh_par, shift_pairT]
    exact (mzb_twistP_at (var 0) (Syn.shift d) (Syn.shift Q)).eqTrans
      (mzb_row quadP (c := var 0) (Syn.shift d) hQ'.wk).eqSymm
  exact t1.eqTrans (mzb_fiber_sum quadP hQ1 hd1 hc)

/-- Target 4(b), negative part: `Σ_{c<dQ} twistM(c) = (Σ_{b<d} quadM(b, d)) · Σ_{g<Q} prinP(g, Q)`. -/
theorem twist_sumM {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF quadTwistM) (d * Q) (quadTwistPar d Q) ≐
      ap2 (sumF quadM) d d * ap2 (sumF prinP) Q Q := by
  have hQ1 : Γ ⊢[PRAAx] Q ≐ succ (pred Q) := Common.pos_of_one_le hQ
  have hd1 : Γ ⊢[PRAAx] d ≐ succ (pred d) := prime_eq_succ_pred hp
  have hQ' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift Q ≐ succ (pred (Syn.shift Q)) := Common.pos_shift hQ1
  have t1 : Γ ⊢[PRAAx] ap2 (sumF quadTwistM) (d * Q) (quadTwistPar d Q) ≐
      ap2 (sumF (oB (twCellB quadM))) (d * Q) (pairT Q (pairT Q d)) := by
    refine sum_congr_bounded quadTwistM (oB (twCellB quadM)) (quadTwistPar d Q) (pairT Q (pairT Q d)) (d * Q)
      (.allI (.impI ?_))
    simp only [mzb_sh_par, shift_pairT]
    exact (mzb_twistM_at (var 0) (Syn.shift d) (Syn.shift Q)).eqTrans
      (mzb_row quadM (c := var 0) (Syn.shift d) hQ'.wk).eqSymm
  exact t1.eqTrans (mzb_fiber_sum quadM hQ1 hd1 hc)

/-- Target 4(b): both parts. -/
theorem twist_sum {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    Γ ⊢[PRAAx] (ap2 (sumF quadTwistP) (d * Q) (quadTwistPar d Q) ≐
        ap2 (sumF quadP) d d * ap2 (sumF prinP) Q Q) ⋏
      (ap2 (sumF quadTwistM) (d * Q) (quadTwistPar d Q) ≐
        ap2 (sumF quadM) d d * ap2 (sumF prinP) Q Q) :=
  .andI (twist_sumP hp hQ hc) (twist_sumM hp hQ hc)

/-! ## Target 5: the weighted orthogonality of the twisted character -/

/-- Target 5: `Σ_{c<dQ} S(c) twistP(c) = Σ_{c<dQ} S(c) twistM(c)` for an odd prime `d`, `Q ≥ 1`,
`gcd(Q, d) = 1`. -/
theorem twist_hz {d Q : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB quadTwistP)) (d * Q) (pairT (d * Q) (quadTwistPar d Q)) ≐
      ap2 (sumF (gaEvB gaUnitB quadTwistM)) (d * Q) (pairT (d * Q) (quadTwistPar d Q)) := by
  have aP : Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB quadTwistP)) (d * Q) (pairT (d * Q) (quadTwistPar d Q)) ≐
      ap2 (sumF quadTwistP) (d * Q) (quadTwistPar d Q) :=
    unit_absorb quadTwistP (twist_unit_factorP hp hQ)
  have aM : Γ ⊢[PRAAx] ap2 (sumF (gaEvB gaUnitB quadTwistM)) (d * Q) (pairT (d * Q) (quadTwistPar d Q)) ≐
      ap2 (sumF quadTwistM) (d * Q) (quadTwistPar d Q) :=
    unit_absorb quadTwistM (twist_unit_factorM hp hQ)
  have e : Γ ⊢[PRAAx] ap2 (sumF quadP) d d * ap2 (sumF prinP) Q Q ≐
      ap2 (sumF quadM) d d * ap2 (sumF prinP) Q Q :=
    congrMul (quad_orth hp hodd) (.eqRefl _)
  exact aP.eqTrans ((twist_sumP hp hQ hc).eqTrans (e.eqTrans (aM.eqTrans (twist_sumM hp hQ hc)).eqSymm))

/-! ## Target 6, twisted part: the evaluator at the twisted character -/

/-- Target 6 (twisted character, `q = d Q`, `t = quadTwistPar d Q`): the eigenvalue of the regularized vector
is `b (d Q) φ(d Q)` times the evaluation of the table, plus the common constant `K`. -/
theorem reg_eval_twist (W : PTm 2) {N d Q y a b : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d)
    (hodd : Γ ⊢[PRAAx] par d ≐ one) (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    Γ ⊢[PRAAx] (evP (regPB W) (regMB W) quadTwistP quadTwistM (d * Q) (regPar N (d * Q) y a b)
          (quadTwistPar d Q) ≐
        regKt (d * Q) b * evP (tabB W) (zero : PTm 2) quadTwistP quadTwistM (d * Q) (tabPar N (d * Q) y)
            (quadTwistPar d Q) +
          regK W quadTwistP N (d * Q) y a b (quadTwistPar d Q)) ⋏
      (evM (regPB W) (regMB W) quadTwistP quadTwistM (d * Q) (regPar N (d * Q) y a b)
          (quadTwistPar d Q) ≐
        regKt (d * Q) b * evM (tabB W) (zero : PTm 2) quadTwistP quadTwistM (d * Q) (tabPar N (d * Q) y)
            (quadTwistPar d Q) +
          regK W quadTwistP N (d * Q) y a b (quadTwistPar d Q)) :=
  reg_eval_mean_zero W quadTwistP quadTwistM (N := N) (y := y) (a := a) (b := b) (twist_hz hp hodd hQ hc)

/-- Target 6 with the table evaluated: the signed value of `Ũ` at the twisted character is
`b (d Q) φ(d Q)` times the truncated twisted series. -/
theorem reg_series_twist (W : PTm 2) {N d Q y a b : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime d)
    (hodd : Γ ⊢[PRAAx] par d ≐ one) (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) :
    Γ ⊢[PRAAx] (evP (regPB W) (regMB W) quadTwistP quadTwistM (d * Q) (regPar N (d * Q) y a b)
          (quadTwistPar d Q) ≐
        regKt (d * Q) b * ap2 (sumF (tabSerB W quadTwistP)) N (pairT (d * Q) (pairT y (quadTwistPar d Q))) +
          regK W quadTwistP N (d * Q) y a b (quadTwistPar d Q)) ⋏
      (evM (regPB W) (regMB W) quadTwistP quadTwistM (d * Q) (regPar N (d * Q) y a b)
          (quadTwistPar d Q) ≐
        regKt (d * Q) b * ap2 (sumF (tabSerB W quadTwistM)) N (pairT (d * Q) (pairT y (quadTwistPar d Q))) +
          regK W quadTwistP N (d * Q) y a b (quadTwistPar d Q)) := by
  have hz := twist_hz hp hodd hQ hc
  have h1 : Γ ⊢[PRAAx] le (succ zero) (d * Q) :=
    rcc_one_le_mod (q := d * Q) (rcc_prime_one_le hp) hQ (.eqRefl _)
  have eP : Γ ⊢[PRAAx] evP (tabB W) (zero : PTm 2) quadTwistP quadTwistM (d * Q) (tabPar N (d * Q) y)
        (quadTwistPar d Q) ≐
      ap2 (sumF (tabSerB W quadTwistP)) N (pairT (d * Q) (pairT y (quadTwistPar d Q))) :=
    tab_eval_pos W quadTwistP quadTwistM (N := N) (y := y) (t := quadTwistPar d Q) h1
  have eM : Γ ⊢[PRAAx] evM (tabB W) (zero : PTm 2) quadTwistP quadTwistM (d * Q) (tabPar N (d * Q) y)
        (quadTwistPar d Q) ≐
      ap2 (sumF (tabSerB W quadTwistM)) N (pairT (d * Q) (pairT y (quadTwistPar d Q))) :=
    tab_eval_neg W quadTwistP quadTwistM (N := N) (y := y) (t := quadTwistPar d Q) h1
  exact .andI
    ((reg_eval_mean_zero_pos W quadTwistP quadTwistM (N := N) (y := y) (a := a) (b := b) hz).eqTrans
      (congrAdd (congrMul (.eqRefl _) eP) (.eqRefl _)))
    ((reg_eval_mean_zero_neg W quadTwistP quadTwistM (N := N) (y := y) (a := a) (b := b) hz).eqTrans
      (congrAdd (congrMul (.eqRefl _) eM) (.eqRefl _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
