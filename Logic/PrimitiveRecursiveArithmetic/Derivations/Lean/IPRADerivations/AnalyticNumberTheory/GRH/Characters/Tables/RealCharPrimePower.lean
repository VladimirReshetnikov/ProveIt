import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RealCharDivisor
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt

/-!
# The real character divisor sum at a prime power

The literal convolution sum on the divisors of a prime power agrees with the geometric sum
over its exponents. The equality links the local geometric factor bounds to the divisor row.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt
  (dvd_iff_le_val pw_dvd_pw pw_inj_exp val_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (dvd_of_eq' dvd_le' dvd_self' dvd_trans' eq_one_of_dvd_one gcd_greatest')
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation
  (val cof_eq cof_eq_succ_pred cof_not_dvd pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (p_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorSplit (pos_of_dvd)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.AnalyticNumberTheory.DirichletLeibniz (cvB cv_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (one_inst congrEqb')
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusInversion (shift_inst2)
open LeanProofs.IPRA.Signum (sg_succ)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- A divisor of a prime power is the power at its own valuation, and its exponent is bounded. -/
theorem divisor_of_prime_power {p d e : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] dvd d (pw p e)) :
    Γ ⊢[PRAAx] (d ≐ pw p (val p d)) ⋏ le (val p d) e := by
  have hp₂ := hp.andE₁
  have he := pw_pos' (p_pos hp₂) e
  have hdpos := pos_of_dvd he hd
  let c := quo d (pw p (val p d))
  have hc := cof_eq_succ_pred hp₂ hdpos
  have cofDvd : Γ ⊢[PRAAx] dvd c d :=
    dvd_of_eq' hc ((cof_eq hp₂).eqTrans (mul_comm _ _))
  have hcop := Totient.coprime_pow hc (gcd_comm_one hc (gcd_prime hp (cof_not_dvd hp₂ hdpos))) e
  have cDvdOne := dvd_congr hcop (gcd_greatest' hc (dvd_self' hc)
    (dvd_trans' hc hdpos cofDvd hd))
  have exactPower : Γ ⊢[PRAAx] d ≐ pw p (val p d) :=
    (cof_eq hp₂).eqTrans ((congrMul (.eqRefl _) (eq_one_of_dvd_one hc cDvdOne)).eqTrans
      (Common.mul_one_right _))
  have bound := (dvd_iff_le_val hp₂ he).1 (dvd_congr_left exactPower hd)
  exact .andI exactPower (le_congr (.eqRefl _) (val_pw e hp₂) bound)

/-- Grid entry `[d = p^j] w(d,z)`, with parameter `⟨p,z⟩`. -/
private def divisorGrid (w : PTm 2) : PTm 3 :=
  eqb (var 0) (pw (fstT (var 2)) (var 1)) * Syn.subst ![var 0, sndT (var 2)] w

private theorem divisor_grid_at (w : PTm 2) (d j p z : PTm k) :
    Γ ⊢[PRAAx] inst3 (divisorGrid w) d j (pairT p z) ≐ eqb d (pw p j) * inst2 w d z := by
  have h : inst3 (divisorGrid w) d j (pairT p z) =
      eqb d (pw (fstT (pairT p z)) j) * inst2 w d (sndT (pairT p z)) := by
    simp only [inst3, divisorGrid, PTm.subst_mul, subst_eqb, pw, subst_ap2, subst_fstT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, subst_reindex2, subst_sndT,
      Matrix.head_cons, Matrix.tail_cons]
  rw [h]
  exact congrMul (congrEqb' (.eqRefl _) (congrPw (fst_pair _ _) (.eqRefl _)))
    (congrInst2 w (.eqRefl _) (snd_pair _ _))

private theorem divisor_grid_row (w : PTm 2) (d j p z : PTm k) :
    Γ ⊢[PRAAx] inst2 (rowB (divisorGrid w)) j (pairT d (pairT p z)) ≐ eqb d (pw p j) * inst2 w d z := by
  rw [inst2_rowB]
  exact (congrInst3 (divisorGrid w) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
    (divisor_grid_at w d j p z)

private theorem eqb_pow_exp {p a b : PTm k} (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] eqb (pw p a) (pw p b) ≐ eqb a b :=
  Permutation.eqb_swap (.impI (.impI (.impE Prf.hyp1 (congrPw (.eqRefl p) Prf.hyp0))))
    (.impI (pw_inj_exp hp.wk Prf.hyp0))

private theorem divisor_row_true (w : PTm 2) {p d e : PTm k} (z : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hd : Γ ⊢[PRAAx] dvd d (pw p e)) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (divisorGrid w))) (succ e) (pairT d (pairT p z)) ≐ inst2 w d z := by
  have hh := divisor_of_prime_power hp hd
  let j := val p d
  have hpow : Γ.map Fm.shift ⊢[PRAAx] Syn.shift d ≐ pw (Syn.shift p) (Syn.shift j) := by
    simpa [j, Syn.shift] using Order.shift_eq hh.andE₁
  have hj := Order.lt_succ_of_le hh.andE₂
  have hp' := (WeightedMangoldt.prime_shift hp).andE₁
  have hsum := sum_scale_bounded (rowB (divisorGrid w)) (dB (one : PTm 2))
    (succ e) (inst2 w d z) (pairT j zero) (pairT d (pairT p z)) (.allI (.impI (by
      simp only [shift_pairT, shift_inst2, inst2_dB, one_inst]
      refine (divisor_grid_row w _ _ _ _).eqTrans ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) ?_))
      exact (congrEqb' hpow.wk (.eqRefl _)).eqTrans ((eqb_pow_exp hp'.wk).eqTrans
        ((congrEqb' (fst_pair _ _).eqSymm (.eqRefl _)).eqTrans (Common.mul_one_right' _))))))
  have hdelta := sum_delta (one : PTm 2) (x := zero) hj
  rw [one_inst] at hdelta
  exact hsum.eqTrans ((congrMul (.eqRefl _) hdelta).eqTrans (Common.mul_one_right _))

private theorem divisor_row_false (w : PTm 2) {p d e : PTm k} (z : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hd : Γ ⊢[PRAAx] neg (dvd d (pw p e))) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (divisorGrid w))) (succ e) (pairT d (pairT p z)) ≐ zero := by
  have hn : Γ.map Fm.shift ⊢[PRAAx] neg (dvd (Syn.shift d) (pw (Syn.shift p) (Syn.shift e))) := by
    simpa [Fm.shift, Syn.shift] using hd.shift
  have hp' := (WeightedMangoldt.prime_shift hp).andE₁
  refine sum_zero_of_bounded _ _ _ (.allI (.impI ?_))
  simp only [shift_succ'', shift_pairT]
  refine (divisor_grid_row w _ _ _ _).eqTrans (mul_eq_zero_of_left (eqb_of_ne (.impI ?_)))
  exact .impE hn.wk.wk
    (dvd_congr_left Prf.hyp0.eqSymm (pw_dvd_pw hp'.wk.wk (Order.le_of_lt_succ Prf.hyp1)))

private theorem divisor_column (w : PTm 2) {p e j : PTm k} (z : PTm k)
    (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] lt j (succ e)) :
    Γ ⊢[PRAAx] ap2 (sumF (colB (divisorGrid w))) (succ (pw p e)) (pairT j (pairT p z)) ≐
      inst2 w (pw p j) z := by
  have hm := pw_pos' (p_pos hp) e
  have hdiv := pw_dvd_pw hp (Order.le_of_lt_succ hj)
  have hc := Order.lt_succ_of_le (dvd_le' (pw_pos' (p_pos hp) j) hdiv hm)
  refine (sum_congr_bounded (colB (divisorGrid w)) (dB w) _
    (pairT (pw p j) z) _ (.allI (.impI ?_))).eqTrans (sum_delta w hc)
  simp only [shift_pairT, inst2_colB, inst2_dB]
  have hshift : Syn.shift (pw p j) = pw (Syn.shift p) (Syn.shift j) := by simp [Syn.shift]
  rw [hshift]
  refine (congrInst3 (divisorGrid w) (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans
    ((divisor_grid_at w _ _ _ _).eqTrans (congrMul ?_ (congrInst2 w (.eqRefl _) (snd_pair _ _).eqSymm)))
  exact (eqb_comm' _ _).eqTrans (congrEqb' (fst_pair _ _).eqSymm (.eqRefl _))

private theorem divisor_row (w : PTm 2) {p e : PTm k} (d z : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] inst2 (cvB w one) d (pairT (pw p e) z) ≐
      inst2 (oB (divisorGrid w)) d (pairT (succ e) (pairT p z)) := by
  have e₁ := cv_at (Γ := Γ) w one d (pw p e) z
  rw [one_inst] at e₁
  refine e₁.eqTrans (.eqTrans ?_ (oB_at (divisorGrid w) d (succ e) (pairT p z)).eqSymm)
  refine .orE (eq_or_ne (rem (pw p e) d) zero) ?_ ?_
  · have hd : ((dvd d (pw p e)) :: Γ) ⊢[PRAAx] dvd d (pw p e) := Prf.hyp0
    have hg := (congrSg (pos_of_dvd (pw_pos' (p_pos hp.andE₁.wk) e) hd)).eqTrans (sg_succ _)
    refine (congrMul (congrMul hg (eqb_of_eq hd)) (Common.mul_one_right _)).eqTrans ?_
    exact (congrMul (Common.mul_one_right _) (.eqRefl _)).eqTrans
      ((one_mul _).eqTrans (divisor_row_true w z hp.wk hd).eqSymm)
  · exact (mul_eq_zero_of_left (mul_eq_zero_of_right (eqb_of_ne Prf.hyp0))).eqTrans
      (divisor_row_false w z hp.wk Prf.hyp0).eqSymm

private theorem power_part_at (w : PTm 2) (j p z : PTm k) :
    Γ ⊢[PRAAx] inst2 (powerCharPart w) j (pairT p z) ≐ inst2 w (pw p j) z := by
  simp only [inst2, powerCharPart, subst_reindex2, pw, subst_ap2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 w (congrAp2 powF (.eqRefl j) (fst_pair p z)) (snd_pair p z)

/-- Reindex the sum of any natural body over the divisors of `p^e` by the exponents `0,…,e`. -/
theorem natural_divisor_sum_prime_power (w : PTm 2) {p : PTm k}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (e z : PTm k) :
    Γ ⊢[PRAAx] DirichletLeibniz.conv w one (pw p e) z ≐
      ap2 (sumF (powerCharPart w)) (succ e) (pairT p z) := by
  let a := divisorGrid w
  let M := succ (pw p e)
  let N := succ e
  let y := pairT p z
  have hp' := WeightedMangoldt.prime_shift hp
  have hM : Syn.shift M = succ (pw (Syn.shift p) (Syn.shift e)) := by simp [M, Syn.shift]
  have row := sum_congr_bounded (cvB w one) (oB a) (pairT (pw p e) z) (pairT N y) M
    (.allI (.impI (by
      simp only [N, y, shift_pairT, shift_succ'']
      rw [show Syn.shift (pw p e) = pw (Syn.shift p) (Syn.shift e) by simp [Syn.shift]]
      exact divisor_row w _ _ hp'.wk)))
  refine row.eqTrans ((fubini a M N y).eqTrans ?_)
  refine sum_congr_bounded (pB a) (powerCharPart w) (pairT M y) y N (.allI (.impI ?_))
  simp only [N, y, shift_pairT, shift_succ'', hM]
  refine (pB_at a _ _ _).eqTrans ((divisor_column w _ hp'.andE₁.wk Prf.hyp0).eqTrans ?_)
  exact (power_part_at w _ _ _).eqSymm

private theorem conv_zero_right (w : PTm 2) (m z : PTm k) : Γ ⊢[PRAAx] DirichletLeibniz.conv w zero m z ≐ zero := by
  refine sum_zero_of_bounded _ _ _ (.allI (.impI ?_))
  simp only [shift_pairT]
  have hp := cv_at (Γ := lt (var 0) (Syn.shift (succ m)) :: Γ.map Fm.shift)
    w zero (var 0) (Syn.shift m) (Syn.shift z)
  simp only [inst2, ConciseIPRA.PTm.subst_zero] at hp
  exact hp.eqTrans (mul_eq_zero_of_right (mul_zero _))

/-- The existing literal signed convolution row equals the local geometric power sum. -/
theorem real_char_divisor_prime_power (χp χm : PTm 2) {p : PTm k}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (e q t : PTm k) :
    Γ ⊢[PRAAx] ZT.eq ((realCharDivisorBody χp χm).val (pw p e) (pairT q t))
      ((realPowerBody χp χm).sum (succ e) (pairT p (pairT q t))) := by
  have atDivisor := ZT.toZ_eq (real_char_divisor_at (Γ := Γ) χp χm (pw p e) q t)
  apply ZT.derive
  rw [atDivisor, ConvolutionSignedAlgebra.toZ_convolution, ZB.toZ_sum]
  simp only [ZB.ofNat, realPowerBody]
  rw [natEq (natural_divisor_sum_prime_power (Γ := Γ) _ hp e (pairT q t)),
    natEq (natural_divisor_sum_prime_power (Γ := Γ) _ hp e (pairT q t)),
    natEq (conv_zero_right (Γ := Γ) _ (pw p e) (pairT q t)),
    natEq (conv_zero_right (Γ := Γ) _ (pw p e) (pairT q t)),
    Q.mk_zero, map_zero, _root_.add_zero, _root_.sub_zero]

private theorem bound_through_eq {a b l : ZT k} (heq : Γ ⊢[PRAAx] ZT.eq a b)
    (hle : Γ ⊢[PRAAx] zle l b) : Γ ⊢[PRAAx] zle l a :=
  zle_of_toZ _ ((zle_toZ hle).trans (ZT.toZ_eq heq).symm)

/-- The literal divisor sum is nonnegative at every prime power, and at least one at even exponents. -/
theorem real_char_divisor_prime_power_bounds (χp χm : PTm 2) {q t : PTm k}
    (hmul : Γ ⊢[PRAAx] realPeriodicMul χp χm q t)
    (honeP : Γ ⊢[PRAAx] inst2 χp (rem one q) t ≐ one)
    (honeM : Γ ⊢[PRAAx] inst2 χm (rem one q) t ≐ zero)
    {p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (e : PTm k)
    (hb : let x := (realPeriodicBody χp χm).val p (pairT q t)
      Γ ⊢[PRAAx] le (x.pos + x.neg) one) :
    let a := (realCharDivisorBody χp χm).val (pw p e) (pairT q t)
    Γ ⊢[PRAAx] zle (ZT.natLit 0) a ⋏ ((par e ≐ zero) ⟶ zle (ZT.natLit 1) a) := by
  have eq := real_char_divisor_prime_power χp χm hp e q t
  have bounds := real_power_factor_bounds χp χm hmul honeP honeM p e hb
  exact .andI (bound_through_eq eq bounds.andE₁)
    (.impI (bound_through_eq eq.wk (.impE bounds.andE₂.wk Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
