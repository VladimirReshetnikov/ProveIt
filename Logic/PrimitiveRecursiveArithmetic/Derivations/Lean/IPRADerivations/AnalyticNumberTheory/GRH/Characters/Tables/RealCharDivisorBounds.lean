import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RealCharPrimePower

/-!
# Positivity of the real character divisor sum

Removing the full least-prime power leaves a smaller coprime cofactor. The local factors are
nonnegative, and the corresponding factors of a square have even exponents and are at least one.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation
  (val cof_eq cof_eq_succ_pred cof_lt_of_dvd coprime_prime_power_cofactor pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (p_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (mul_mul_mul_comm)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one)
open LeanProofs.IPRA.Signum (sg sg_succ sg_zero)

variable {k : Nat} {Γ : List (Fm PTm k)}

private theorem rcd_subst_val {m : Nat} (σ : Fin k → PTm m) (b : ZB) (i z : PTm k) :
    (b.val i z).subst σ = b.val (Syn.subst σ i) (Syn.subst σ z) := by
  simp only [ZB.val, ZT.subst, subst_inst2]

private theorem rcd_mul_at {b : ZB} {a c z : PTm k}
    (h : Γ ⊢[PRAAx] ConvolutionSignedAlgebra.multiplicative b z)
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hc : Γ ⊢[PRAAx] c ≐ succ (pred c))
    (hg : Γ ⊢[PRAAx] gcd a c ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (b.val (a * c) z) (b.val a z * b.val c z) := by
  have hA := Prf.allE a h.andE₂
  simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_eq, ZT.subst_eq, ZT.subst_mul, subst_le, subst_ex2,
    subst_up_shift', rcd_subst_val, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_inst_shift, Syn.subst_var, Syn.up_one, Syn.up_zero, Syn.inst_zero] at hA
  have hC := Prf.allE c hA
  simp only [Fm.subst_imp, Fm.subst_eq, ZT.subst_eq, ZT.subst_mul, subst_le, subst_ex2, rcd_subst_val,
    PTm.subst_mul, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] at hC
  exact .impE (.impE (.impE hC (Common.one_le_of_pos ha)) (Common.one_le_of_pos hc)) hg

private theorem rcd_bound_through_eq {a b l : ZT k} (heq : Γ ⊢[PRAAx] ZT.eq a b)
    (hle : Γ ⊢[PRAAx] zle l b) : Γ ⊢[PRAAx] zle l a :=
  zle_of_toZ _ ((zle_toZ hle).trans (ZT.toZ_eq heq).symm)

private theorem rcd_mul_bound (j : Nat) (hj : j * j = j) {a c : ZT k}
    (ha : Γ ⊢[PRAAx] zle (ZT.natLit j) a) (hc : Γ ⊢[PRAAx] zle (ZT.natLit j) c) :
    Γ ⊢[PRAAx] zle (ZT.natLit j) (a * c) := by
  let u := ZT.natLit (n := k) j
  let x := monus (a.pos + u.neg) (u.pos + a.neg)
  let y := monus (c.pos + u.neg) (u.pos + c.neg)
  have ha' := zle_toZ ha
  have hc' := zle_toZ hc
  refine zle_of_toZ (num j * x + num j * y + x * y) ?_
  rw [ZT.toZ_mul, ← ha', ← hc']
  simp only [ZT.toZ_natLit, Q.mk_add, Q.mk_mul, Q.mk_num, map_add, map_mul, map_natCast]
  have hj' : (j : Groth (Q Γ)) * (j : Groth (Q Γ)) = (j : Groth (Q Γ)) := by
    simpa only [Nat.cast_mul] using congrArg (fun j : Nat => (j : Groth (Q Γ))) hj
  linear_combination -hj'

private theorem rcd_val_congr (b : ZB) {n m z : PTm k} (h : Γ ⊢[PRAAx] n ≐ m) :
    Γ ⊢[PRAAx] ZT.eq (b.val n z) (b.val m z) :=
  congrAdd (congrInst2 b.pos h (.eqRefl _)) (congrInst2 b.neg h.eqSymm (.eqRefl _))

private theorem rcd_square_factor {p a c n : PTm k}
    (h : Γ ⊢[PRAAx] n ≐ pw p a * c) :
    Γ ⊢[PRAAx] n * n ≐ pw p (a + a) * (c * c) :=
  (congrMul h h).eqTrans ((mul_mul_mul_comm _ _ _ _).eqTrans
    (congrMul (pw_add _ _ _).eqSymm (.eqRefl _)))

private theorem rcd_mul_square_coprime {u v : PTm k}
    (hu : Γ ⊢[PRAAx] u ≐ succ (pred u)) (hv : Γ ⊢[PRAAx] v ≐ succ (pred v))
    (hg : Γ ⊢[PRAAx] gcd u v ≐ one) :
    Γ ⊢[PRAAx] gcd (u * u) (v * v) ≐ one := by
  have hv₂ := pw_pos' hv two
  have hg' := gcd_comm_one hv₂ (Totient.coprime_pow hu hg two)
  have hsq := gcd_comm_one (pw_pos' hu two) (Totient.coprime_pow hv₂ hg' two)
  exact (DiophantineNumberTheory.QuarticStep.congrGcd (Common.pw_two u).eqSymm (Common.pw_two v).eqSymm).eqTrans hsq

private theorem bounds_after_peeling (χp χm : PTm 2) {q t p n : PTm k}
    (hmul : Γ ⊢[PRAAx] realPeriodicMul χp χm q t)
    (honeP : Γ ⊢[PRAAx] inst2 χp (rem one q) t ≐ one)
    (honeM : Γ ⊢[PRAAx] inst2 χm (rem one q) t ≐ zero)
    (hmulD : Γ ⊢[PRAAx] ConvolutionSignedAlgebra.multiplicative (realCharDivisorBody χp χm) (pairT q t))
    (hb : let x := (realPeriodicBody χp χm).val p (pairT q t) ; Γ ⊢[PRAAx] le (x.pos + x.neg) one)
    (hn : Γ ⊢[PRAAx] n ≐ succ (pred n)) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hc : let c := quo n (pw p (val p n))
      let f := realCharDivisorBody χp χm
      Γ ⊢[PRAAx] zle (ZT.natLit 0) (f.val c (pairT q t)) ⋏ zle (ZT.natLit 1) (f.val (c * c) (pairT q t))) :
    let f := realCharDivisorBody χp χm
    Γ ⊢[PRAAx] zle (ZT.natLit 0) (f.val n (pairT q t)) ⋏ zle (ZT.natLit 1) (f.val (n * n) (pairT q t)) := by
  let b := realCharDivisorBody χp χm
  let a := val p n
  let u := pw p a
  let c := quo n u
  let u₂ := pw p (a + a)
  have hp₂ := hp.andE₁
  have hu := pw_pos' (p_pos hp₂) a
  have hc' := cof_eq_succ_pred hp₂ hn
  have hcop := coprime_prime_power_cofactor hp hn
  have hn' := cof_eq hp₂ (m := n)
  have factor := ZT.derive ((ZT.toZ_eq (rcd_val_congr b (z := pairT q t) hn')).trans
    (ZT.toZ_eq (rcd_mul_at hmulD hu hc' hcop)))
  have bound := real_char_divisor_prime_power_bounds χp χm hmul honeP honeM hp a hb
  refine .andI (rcd_bound_through_eq factor (rcd_mul_bound 0 rfl bound.andE₁ hc.andE₁)) ?_
  have hU₂ : Γ ⊢[PRAAx] u₂ ≐ u * u := pw_add _ _ _
  have hsqcop := (DiophantineNumberTheory.QuarticStep.congrGcd hU₂ (.eqRefl (c * c))).eqTrans (rcd_mul_square_coprime hu hc' hcop)
  have factorSq := ZT.derive ((ZT.toZ_eq (rcd_val_congr b (z := pairT q t) (rcd_square_factor hn'))).trans
    (ZT.toZ_eq (rcd_mul_at hmulD (pw_pos' (p_pos hp₂) (a + a)) (Common.pos_mul hc' hc') hsqcop)))
  have boundSq := (real_char_divisor_prime_power_bounds χp χm hmul honeP honeM hp (a + a) hb).andE₂
  exact rcd_bound_through_eq factorSq (rcd_mul_bound 1 rfl (.impE boundSq (par_self_add a)) hc.andE₂)


private abbrev divisorBounds (b : ZB) (n z : PTm k) : Fm PTm k :=
  zle (ZT.natLit 0) (b.val n z) ⋏ zle (ZT.natLit 1) (b.val (n * n) z)

private abbrev gap (j : Nat) (x : ZT k) : PTm k :=
  monus ((ZT.natLit j).pos + x.neg) (x.pos + (ZT.natLit j).neg)

private def divisorViol (b : ZB) : PTm 2 :=
  sg (var 0) * (gap 0 (b.val (var 0) (var 1)) + gap 1 (b.val (var 0 * var 0) (var 1)))

private theorem divisor_viol_at (b : ZB) (n z : PTm k) :
    inst2 (divisorViol b) n z =
      sg n * (gap 0 (b.val n z) + gap 1 (b.val (n * n) z)) := by
  change Syn.subst ![n, z] (divisorViol b) = _
  simp only [divisorViol, gap, Signum.sg, ZB.val, ZT.natLit, ZT.ofNat, PTm.subst_mul, PTm.subst_add,
    PTm.subst_monus, PTm.subst_num, subst_inst2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem violation_of_bounds {b : ZB} {n z : PTm k} (h : Γ ⊢[PRAAx] divisorBounds b n z) :
    Γ ⊢[PRAAx] inst2 (divisorViol b) n z ≐ zero := by
  rw [divisor_viol_at]
  exact mul_eq_zero_of_right ((congrAdd h.andE₁ h.andE₂).eqTrans (zero_add _))

private theorem bounds_of_violation {b : ZB} {n z : PTm k}
    (hn : Γ ⊢[PRAAx] n ≐ succ (pred n)) (h : Γ ⊢[PRAAx] inst2 (divisorViol b) n z ≐ zero) :
    Γ ⊢[PRAAx] divisorBounds b n z := by
  rw [divisor_viol_at] at h
  have hg := (congrSg hn).eqTrans (sg_succ _)
  have hs := (one_mul _).eqSymm.eqTrans ((congrMul hg.eqSymm (.eqRefl _)).eqTrans h)
  have left := le_congr (.eqRefl _) hs (le_add_right _ _)
  have right := le_congr (.eqRefl _) hs (le_add_left _ _)
  exact .andI ((monus_zero _).eqSymm.eqTrans left) ((monus_zero _).eqSymm.eqTrans right)

private theorem bounds_at_unit {b : ZB} {n z : PTm k} (hn : Γ ⊢[PRAAx] n ≐ one)
    (h : Γ ⊢[PRAAx] ConvolutionSignedAlgebra.multiplicative b z) : Γ ⊢[PRAAx] divisorBounds b n z := by
  have hs := (congrMul hn hn).eqTrans (one_mul _)
  have e₁ := ZT.derive ((ZT.toZ_eq (rcd_val_congr b (z := z) hn)).trans (ZT.toZ_eq h.andE₁))
  have e₂ := ZT.derive ((ZT.toZ_eq (rcd_val_congr b (z := z) hs)).trans (ZT.toZ_eq h.andE₁))
  exact .andI (rcd_bound_through_eq e₁ (add_le_add_right zero (zero_le one)))
    (rcd_bound_through_eq e₂ (le_refl _))

private abbrev residueBound (χp χm : PTm 2) (q t : PTm k) : Fm PTm k :=
  Fm.all (lt (var 0) (Syn.shift q) ⟶
    le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one)

private theorem divisor_violation_step (χp χm : PTm 2) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q)
    (hmul : Γ ⊢[PRAAx] realPeriodicMul χp χm q t)
    (honeP : Γ ⊢[PRAAx] inst2 χp (rem one q) t ≐ one)
    (honeM : Γ ⊢[PRAAx] inst2 χm (rem one q) t ≐ zero)
    (hmulD : Γ ⊢[PRAAx] ConvolutionSignedAlgebra.multiplicative (realCharDivisorBody χp χm) (pairT q t))
    (hb : Γ ⊢[PRAAx] residueBound χp χm q t) (n : PTm k)
    (hV : Γ ⊢[PRAAx] ap2 (sumF (divisorViol (realCharDivisorBody χp χm))) n (pairT q t) ≐ zero) :
    Γ ⊢[PRAAx] inst2 (divisorViol (realCharDivisorBody χp χm)) n (pairT q t) ≐ zero := by
  let b := realCharDivisorBody χp χm
  refine .orE (zero_or_succ n) ?_ ?_
  · rw [divisor_viol_at]
    exact mul_eq_zero_of_left ((congrSg Prf.hyp0).eqTrans sg_zero)
  · refine violation_of_bounds (.orE (zero_or_succ (pred n)) ?_ ?_)
    · exact bounds_at_unit (Prf.hyp1.eqTrans (congrSucc Prf.hyp0)) hmulD.wk.wk
    · let Δ := (pred n ≐ succ (pred (pred n))) :: (n ≐ succ (pred n)) :: Γ
      let r := pred (pred n)
      let p := Primes.lpf (succ (succ r))
      let c := quo n (pw p (val p n))
      have hn : Δ ⊢[PRAAx] n ≐ succ (pred n) := Prf.hyp1
      have hn' : Δ ⊢[PRAAx] n ≐ succ (succ r) := hn.eqTrans (congrSucc Prf.hyp0)
      have hp : Δ ⊢[PRAAx] Primes.prime p := Primes.lpf_prime r
      have hd := dvd_congr hn'.eqSymm (Primes.lpf_dvd r).andE₁
      have hc := cof_eq_succ_pred hp.andE₁ hn
      have hlt := cof_lt_of_dvd hp.andE₁ hn hd
      have ih : Δ ⊢[PRAAx] divisorBounds b c (pairT q t) :=
        bounds_of_violation hc (sum_zero_elim _ hV.wk.wk hlt)
      exact bounds_after_peeling χp χm hmul.wk.wk honeP.wk.wk honeM.wk.wk hmulD.wk.wk
        (real_periodic_bound_at χp χm hq.wk.wk hb.wk.wk p) hn hp ih

private theorem rcd_subst_residue_bound {m : Nat} (σ : Fin k → PTm m) (χp χm : PTm 2) (q t : PTm k) :
    (residueBound χp χm q t).subst σ = residueBound χp χm (Syn.subst σ q) (Syn.subst σ t) := by
  simp only [residueBound, Fm.subst_all, Fm.subst_imp, subst_le, subst_lt, PTm.subst_add,
    subst_inst2, subst_up_shift', Syn.subst_var, Syn.up_zero,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem rcd_subst_periodic_mul {m : Nat} (σ : Fin k → PTm m) (χp χm : PTm 2) (q t : PTm k) :
    (realPeriodicMul χp χm q t).subst σ = realPeriodicMul χp χm (Syn.subst σ q) (Syn.subst σ t) := by
  simp only [realPeriodicMul, Fm.subst_all, ZT.subst_eq, ZT.subst_mul, rcd_subst_val, PTm.subst_mul,
    subst_up_shift', subst_pairT, Syn.subst_var, Syn.up_one, Syn.up_zero, Syn.shift_var]
  rfl

private theorem rcd_subst_multiplicative {m : Nat} (σ : Fin k → PTm m) (b : ZB) (z : PTm k) :
    (ConvolutionSignedAlgebra.multiplicative b z).subst σ =
      ConvolutionSignedAlgebra.multiplicative b (Syn.subst σ z) := by
  ipra_ind_simp [ConvolutionSignedAlgebra.multiplicative, Fm.subst_all, ZT.subst_eq, ZT.subst_mul,
    ZT.subst_natLit, subst_le, subst_ex2, subst_up_shift', rcd_subst_val, Syn.up_one, Syn.up_zero, Syn.shift_var]
  rfl

private theorem rcd_shift_unit {a : PTm 2} {q t c : PTm k}
    (h : Γ ⊢[PRAAx] inst2 a (rem one q) t ≐ c) :
    Γ.map Fm.shift ⊢[PRAAx] inst2 a (rem one (Syn.shift q)) (Syn.shift t) ≐ Syn.shift c := by
  simpa only [Fm.shift, Syn.shift, Fm.subst_eq, subst_inst2, rem, subst_ap2, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] using h.shift

/-- For positive `n` the literal divisor row is nonnegative at `n` and at least one at `n·n`. -/
theorem real_char_divisor_bounds (χp χm : PTm 2) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] realCharMulP χp χm q t)
    (hm : Γ ⊢[PRAAx] realCharMulM χp χm q t)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (honeP : Γ ⊢[PRAAx] inst2 χp (rem one q) t ≐ one)
    (honeM : Γ ⊢[PRAAx] inst2 χm (rem one q) t ≐ zero)
    {n : PTm k} (hn : Γ ⊢[PRAAx] le one n) :
    let b := realCharDivisorBody χp χm
    let z := pairT q t
    Γ ⊢[PRAAx] zle (ZT.natLit 0) (b.val n z) ⋏ zle (ZT.natLit 1) (b.val (n * n) z) := by
  let b := realCharDivisorBody χp χm
  let z := pairT q t
  let P : Fm PTm (k + 1) := ap2 (sumF (divisorViol b)) (var 0) (Syn.shift z) ≐ zero
  have hmul := real_periodic_mul χp χm hq hp hm
  have hmulD := real_char_divisor_multiplicative χp χm hq hp hm honeP honeM
  have result : Γ ⊢[PRAAx] P.subst (Syn.inst (succ n)) := by
    refine qfIndUpTo (succ n) (P := P) trivial ?_ ?_
    · simpa only [P, Fm.subst_eq, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
        ConciseIPRA.PTm.subst_zero] using sum_zero (Γ := Γ) (divisorViol b) z
    · simp only [P, Fm.subst_eq, subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift,
        ConciseIPRA.PTm.subst_zero]
      refine .impI ?_
      have hmul' : Γ.map Fm.shift ⊢[PRAAx] realPeriodicMul χp χm (Syn.shift q) (Syn.shift t) := by
        simpa only [Fm.shift, Syn.shift, rcd_subst_periodic_mul] using hmul.shift
      have hmulD' : Γ.map Fm.shift ⊢[PRAAx]
          ConvolutionSignedAlgebra.multiplicative b (pairT (Syn.shift q) (Syn.shift t)) := by
        simpa only [Fm.shift, Syn.shift, rcd_subst_multiplicative, subst_pairT] using hmulD.shift
      have hb' : Γ.map Fm.shift ⊢[PRAAx] residueBound χp χm (Syn.shift q) (Syn.shift t) := by
        have h : Γ ⊢[PRAAx] residueBound χp χm q t := hb
        simpa only [Fm.shift, Syn.shift, rcd_subst_residue_bound] using h.shift
      have h1P : Γ.map Fm.shift ⊢[PRAAx] inst2 χp (rem one (Syn.shift q)) (Syn.shift t) ≐ one := by
        simpa only [Syn.shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
          using rcd_shift_unit honeP
      have h1M : Γ.map Fm.shift ⊢[PRAAx] inst2 χm (rem one (Syn.shift q)) (Syn.shift t) ≐ zero := by
        simpa only [Syn.shift, ConciseIPRA.PTm.subst_zero] using rcd_shift_unit honeM
      have zShift : Syn.shift z = pairT (Syn.shift q) (Syn.shift t) := by simp only [z, shift_pairT]
      have ih : (lt (var 0) (Syn.shift (succ n)) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
          ap2 (sumF (divisorViol b)) (var 0) (pairT (Syn.shift q) (Syn.shift t)) ≐ zero := by
        simpa only [← zShift] using (Prf.hyp1 : (_ :: P :: Γ.map Fm.shift) ⊢[PRAAx] P)
      have hv := divisor_violation_step χp χm (Order.shift_one_le hq).wk.wk hmul'.wk.wk h1P.wk.wk h1M.wk.wk
        hmulD'.wk.wk hb'.wk.wk (var 0) ih
      have conclusion := (sum_succ' (divisorViol b) (var 0) (pairT (Syn.shift q) (Syn.shift t))).eqTrans
        ((congrAdd ih hv).eqTrans (zero_add _))
      simpa only [← zShift] using conclusion
  have hsum : Γ ⊢[PRAAx] ap2 (sumF (divisorViol b)) (succ n) z ≐ zero := by
    simpa only [P, Fm.subst_eq, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
      ConciseIPRA.PTm.subst_zero] using result
  exact bounds_of_violation (Common.pos_of_one_le hn) (sum_zero_elim_last (divisorViol b) hsum)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
