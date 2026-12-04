import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeight
import IPRADerivations.Core.CongruenceTactic

/-!
# Variation of the compiled root weight with the exponent

At a common denominator, maximality of the successor numerator weight
and homogeneous Bernoulli bound a single weight drop. Iteration yields a
linear allowance in the numerator increment, with the dyadic rounding
cost included explicitly.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- At a fixed positive denominator the compiled weight decreases with the numerator. -/
theorem rw_exponent_anti (K b n : PTm k) {a c : PTm k}
    (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one n) (hac : Γ ⊢[PRAAx] le a c) :
    Γ ⊢[PRAAx] le (rootWeight K c b n) (rootWeight K a b n) := by
  let w := rootWeight K a b n
  let u := rootWeight K c b n
  refine .orE (lt_or_le w u) ?_ Prf.hyp0
  have hwu : (lt w u :: Γ) ⊢[PRAAx] lt w u := Prf.hyp0
  have bad := rw_spec_gt K a b n (lt_of_lt_of_le hwu (rw_le K c b n))
  have raised := Common.mul_le_mul (pw_le_pw b hwu) (pw_le_pw_exp hn.wk hac.wk)
  exact le_lt_absurd _ (le_trans raised (rw_spec_le K c b n hb.wk)) bad

/-- One numerator step drops the normalized weight by at most `n/b + 2^-K`. -/
theorem rw_exponent_step (K a b n : PTm k) (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one n) :
    Γ ⊢[PRAAx] le (b*rootWeight K a b n) (b*rootWeight K (succ a) b n+(pw two K*n+b)) := by
  let w := rootWeight K a b n
  let u := rootWeight K (succ a) b n
  let v := succ u
  let d := monus w v
  let F := pw v (pred b)
  refine .orE (lt_or_le u w) ?_ ?_
  · have huv : (lt u w :: Γ) ⊢[PRAAx] le v w := Prf.hyp0
    have cap := le_trans huv (rw_le K a b n)
    have bad := rw_spec_gt K (succ a) b n (lt_of_lt_of_le (Prf.hyp0 : (lt u w :: Γ) ⊢[PRAAx] lt u w)
      (rw_le K a b n))
    have lePow : (lt u w :: Γ) ⊢[PRAAx] le (pw w b) (pw v b*n) := by
      apply Common.mul_cancel_le (pw_one_le hn.wk a)
      exact le_congr (mul_comm _ _) ((congrMul (.eqRefl _) (pw_succ n a)).eqTrans (by ipra_ring))
        (le_trans (rw_spec_le K a b n hb.wk) (le_of_lt bad))
    have e : (lt u w :: Γ) ⊢[PRAAx] b ≐ succ (pred b) := Common.pos_of_one_le hb.wk
    have vPow : (lt u w :: Γ) ⊢[PRAAx] pw v b ≐ F*v :=
      (congrAp2 powF e (.eqRefl _)).eqTrans (pw_succ v (pred b))
    have bern : (lt u w :: Γ) ⊢[PRAAx] le (F*(v+b*d)) (pw w b) := by
      apply le_congr ?_ (congrAp2 powF e.eqSymm (eq_add_of_le huv).eqSymm)
        (pw_bernoulli v d (pred b))
      exact (congrAdd (pw_succ v (pred b)) (congrMul (congrMul e.eqSymm (.eqRefl F)) (.eqRefl d))).eqTrans
        (by ipra_ring)
    have linear : (lt u w :: Γ) ⊢[PRAAx] le (v+b*d) (v*n) :=
      Common.mul_cancel_le (pw_one_le (Common.one_le_succ u) (pred b))
      (le_trans bern (le_congr (.eqRefl _) ((congrMul vPow (.eqRefl n)).eqTrans (by ipra_ring)) lePow))
    have spend := le_trans (le_add_left (b*d) v) (le_trans linear (mul_le_mul_right n cap))
    have finish := add_le_add_left (b*v) spend
    exact le_congr ((congrMul (.eqRefl _) (eq_add_of_le huv)).eqTrans (by ipra_ring)).eqSymm
      (by dsimp only [v]; ipra_ring) finish
  · exact le_trans (mul_le_mul_left b Prf.hyp0) (le_add_right _ _)

private def expDrift (K a b n r : PTm k) : Fm PTm k :=
  le (b*rootWeight K a b n) (b*rootWeight K (a+r) b n+r*(pw two K*n+b))

ipra_subst expDrift [subst_rootWeight, pw, two]

/-- The one-step estimate accumulates linearly in the integer numerator increment. -/
theorem rw_exponent_drift (K a b n r : PTm k) (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one n) :
    Γ ⊢[PRAAx] le (b*rootWeight K a b n) (b*rootWeight K (a+r) b n+r*(pw two K*n+b)) := by
  have hall : Γ ⊢[PRAAx] Fm.all (expDrift (Syn.shift K) (Syn.shift a) (Syn.shift b) (Syn.shift n) (var 0)) := by
    ipra_qfind (le_QF _ _) [expDrift, subst_le, subst_rootWeight, subst_ap2, pw, two]
    · change Γ ⊢[PRAAx] le (b*rootWeight K a b n) (b*rootWeight K (a+zero) b n+zero*(pw two K*n+b))
      have same : Γ ⊢[PRAAx] rootWeight K a b n ≐ rootWeight K (a+zero) b n := by
        ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
          with [.eqRefl _, (add_zero _).eqSymm, .eqRefl _, .eqRefl _]
      exact le_congr (.eqRefl _) ((congrMul (.eqRefl _) same).eqTrans (by ipra_ring)) (le_refl _)
    · let Ks := Syn.shift K
      let as := Syn.shift a
      let bs := Syn.shift b
      let ns := Syn.shift n
      let j : PTm (k+1) := var 0
      let φ := expDrift Ks as bs ns j
      let Δ := φ :: Γ.map Fm.shift
      have hbs : Δ ⊢[PRAAx] le one bs := (Order.shift_one_le hb).wk
      have hns : Δ ⊢[PRAAx] le one ns := (Order.shift_one_le hn).wk
      have step := rw_exponent_step Ks (as+j) bs ns hbs hns
      have next : Δ ⊢[PRAAx] rootWeight Ks (succ (as+j)) bs ns ≐ rootWeight Ks (as+succ j) bs ns := by
        ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
          with [.eqRefl _, (add_succ _ _).eqSymm, .eqRefl _, .eqRefl _]
      have ih : Δ ⊢[PRAAx] expDrift Ks as bs ns j := Prf.hyp0
      change Δ ⊢[PRAAx] le (bs*rootWeight Ks as bs ns)
        (bs*rootWeight Ks (as+succ j) bs ns+succ j*(pw two Ks*ns+bs))
      exact le_trans ih (le_congr (.eqRefl _)
        ((congrAdd (congrAdd (congrMul (.eqRefl _) next) (.eqRefl _)) (.eqRefl _)).eqTrans (by ipra_ring))
        (add_le_add_right (j*(pw two Ks*ns+bs)) step))
  change Γ ⊢[PRAAx] expDrift K a b n r
  simpa only [subst_expDrift, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hall.allE r

/-- Cleared normalized root-weight variation, uniformly at indices at most `N`. -/
theorem rw_exponent_drop (K a b n r N : PTm k) (hb : Γ ⊢[PRAAx] le one b)
    (hn : Γ ⊢[PRAAx] le one n) (hnN : Γ ⊢[PRAAx] le n N) :
    Γ ⊢[PRAAx] le (b*monus (rootWeight K a b n) (rootWeight K (a+r) b n)) (r*(pw two K*N+b)) := by
  let w := rootWeight K a b n
  let u := rootWeight K (a+r) b n
  let d := monus w u
  have anti := rw_exponent_anti K b n hb hn (le_add_right a r)
  have eq : Γ ⊢[PRAAx] b*w ≐ b*u+b*d :=
    (congrMul (.eqRefl b) (eq_add_of_le anti)).eqTrans (by ipra_ring)
  have gap := Order.monus_le_of_le_add (rw_exponent_drift K a b n r hb hn)
  have hbGap : Γ ⊢[PRAAx] le (b*d) (r*(pw two K*n+b)) :=
    le_congr ((congrMonus eq (.eqRefl _)).eqTrans (add_monus' _ _)) (.eqRefl _) gap
  exact le_trans hbGap (mul_le_mul_left r (add_le_add_right b (mul_le_mul_left (pw two K) hnN)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
