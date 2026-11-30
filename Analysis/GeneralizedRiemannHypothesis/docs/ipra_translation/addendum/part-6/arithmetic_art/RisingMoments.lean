import IPRADerivations.AnalyticNumberTheory.Fermat

/-! The mixed rising-factorial moments and finite-field power sums as
derivations in the actual ConciseIPRA object calculus. -/

namespace GRHPort.RisingMoments
open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (prime_shift)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev riseStep : PTm 3 := (var 1) * (var 2 + var 0)
def rise (x k : PTm n) := ap2 (rec2 one riseStep) k x
ipra_subst rise

theorem rise_zero (x : PTm n) : Γ ⊢[PRAAx] rise x zero ≐ one := by
  simpa [rise] using (rec2_zero (Γ := Γ) one riseStep x)
theorem rise_succ (x k : PTm n) : Γ ⊢[PRAAx] rise x (succ k) ≐ rise x k * (x+k) := by
  simpa [rise, riseStep] using (rec2_succ (Γ := Γ) one riseStep k x)

private abbrev frontF : Fm PTm 2 :=
  rise (var 1) (succ (var 0)) ≐ var 1 * rise (succ (var 1)) (var 0)
private theorem front0 : ([] : List (Fm PTm 2)) ⊢[PRAAx] frontF := by
  ipra_ind [subst_rise]
  · refine withEq (rise_succ (var 0) zero) fun a =>
      withEq (rise_zero (var 0)) fun b => withEq (rise_zero (succ (var 0))) fun c => ?_
    apply deriveNat; ipra_simps; rw [a,b,c]; ring
  · let k : PTm 2 := var 0
    let x : PTm 2 := var 1
    have ih : [frontF] ⊢[PRAAx] rise x (succ k) ≐ x * rise (succ x) k := Prf.hyp0
    refine withEq (rise_succ x (succ k)) fun a => withEq ih fun b =>
      withEq (rise_succ (succ x) k) fun c => ?_
    apply deriveNat; ipra_simps; rw [a,b,c]; ring

theorem rise_front (x k : PTm n) : Γ ⊢[PRAAx] rise x (succ k) ≐ x * rise (succ x) k := by
  simpa [frontF] using inst (Γ := Γ) front0 (![k,x] : Fin 2 → PTm n)

private abbrev body : PTm 2 := pw (succ (var 0)) (fstT (var 1)) * rise (succ (var 0)) (sndT (var 1))
def mixed (N e k : PTm n) := ap2 (sumF body) N (pairT e k)
ipra_subst mixed

theorem mixed_zero (e k : PTm n) : Γ ⊢[PRAAx] mixed zero e k ≐ zero := sum_zero _ _
theorem mixed_succ (N e k : PTm n) : Γ ⊢[PRAAx] mixed (succ N) e k ≐
    mixed N e k + pw (succ N) e * rise (succ N) k := by
  refine (sum_succ' body N (pairT e k)).eqTrans (congrAdd (.eqRefl _) ?_)
  simp only [inst2,body,PTm.subst_mul,subst_ap2,subst_rise,subst_fstT,subst_sndT,
    LeanProofs.ConciseIPRA.PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,pw]
  exact congrMul (congrAp2 powF (fst_pair _ _) (.eqRefl _))
    (congrAp2 _ (snd_pair _ _) (.eqRefl _))

private abbrev baseF : Fm PTm 2 :=
  succ (var 1) * mixed (var 0) zero (var 1) ≐ rise (var 0) (succ (var 1))
private theorem base0 : ([] : List (Fm PTm 2)) ⊢[PRAAx] baseF := by
  ipra_ind [subst_mixed,subst_rise]
  · let k : PTm 1 := var 0
    exact (congrMul (.eqRefl _) (mixed_zero zero k)).eqTrans ((mul_zero _).eqTrans
      ((rise_front zero k).eqTrans (zero_mul _)).eqSymm)
  · let N : PTm 2 := var 0
    let k : PTm 2 := var 1
    have ih : [baseF] ⊢[PRAAx] succ k * mixed N zero k ≐ rise N (succ k) := Prf.hyp0
    ipra_lc (𝔞 k + 1) * natEq (mixed_succ (Γ := [baseF]) N zero k) +
      (𝔞 k + 1) * 𝔞 (rise (succ N) k) * natEq (pw_zero (Γ := [baseF]) (succ N)) +
      natEq ih + natEq (rise_front (Γ := [baseF]) N k) - natEq (rise_succ (Γ := [baseF]) (succ N) k)

theorem mixed_base_identity (N k : PTm n) : Γ ⊢[PRAAx]
    succ k * mixed N zero k ≐ rise N (succ k) := by
  simpa [baseF] using inst (Γ := Γ) base0 (![N,k] : Fin 2 → PTm n)

private abbrev recF : Fm PTm 3 :=
  mixed (var 0) (succ (var 1)) (var 2) + mixed (var 0) (var 1) (var 2) * var 2
    ≐ mixed (var 0) (var 1) (succ (var 2))
private theorem rec0 : ([] : List (Fm PTm 3)) ⊢[PRAAx] recF := by
  ipra_ind [subst_mixed]
  · let e : PTm 2 := var 0
    let k : PTm 2 := var 1
    refine withEq (mixed_zero (succ e) k) fun a => withEq (mixed_zero e k) fun b =>
      withEq (mixed_zero e (succ k)) fun c => ?_
    apply deriveNat; ipra_simps; rw [a,b,c]; ring
  · let N : PTm 3 := var 0
    let e : PTm 3 := var 1
    let k : PTm 3 := var 2
    let x := succ N
    have ih : [recF] ⊢[PRAAx] mixed N (succ e) k + mixed N e k*k ≐ mixed N e (succ k) := Prf.hyp0
    ipra_lc natEq (mixed_succ (Γ := [recF]) N (succ e) k) +
      𝔞 k * natEq (mixed_succ (Γ := [recF]) N e k) -
      natEq (mixed_succ (Γ := [recF]) N e (succ k)) + natEq ih +
      𝔞 (rise x k) * natEq (pw_succ (Γ := [recF]) x e) -
      𝔞 (pw x e) * natEq (rise_succ (Γ := [recF]) x k)

theorem triangular_identity (N e k : PTm n) : Γ ⊢[PRAAx]
    mixed N (succ e) k + mixed N e k * k ≐ mixed N e (succ k) := by
  simpa [recF] using inst (Γ := Γ) rec0 (![N,e,k] : Fin 3 → PTm n)

theorem base_divides {s k : PTm n} (hp : Γ ⊢[PRAAx] prime (succ s))
    (bound : Γ ⊢[PRAAx] lt (succ k) (succ s)) : Γ ⊢[PRAAx] dvd (succ s) (mixed (succ s) zero k) := by
  have total := dvd_of_eq ((mixed_base_identity (Γ := Γ) (succ s) k).eqTrans (rise_front _ _))
  refine .orE (euclid_lemma_at hp total) ?_ Prf.hyp0
  exact le_lt_absurd _ (dvd_le Prf.hyp0 (congrSucc (pred_succ k).eqSymm)) bound.wk

theorem triangle_step {s e k : PTm n}
    (here : Γ ⊢[PRAAx] dvd (succ s) (mixed (succ s) e k))
    (next : Γ ⊢[PRAAx] dvd (succ s) (mixed (succ s) e (succ k))) :
    Γ ⊢[PRAAx] dvd (succ s) (mixed (succ s) (succ e) k) :=
  dvd_sub (dvd_congr (triangular_identity _ _ _).eqSymm next) (dvd_mul k here)

/-- A zero sum of canonical remainders encodes every lower-column divisibility
test in one quantifier-free induction formula. -/
private abbrev remBody : PTm 2 :=
  rem (mixed (succ (fstT (var 1))) (sndT (var 1)) (var 0)) (succ (fstT (var 1)))
def checksum (s e l : PTm n) := ap2 (sumF remBody) l (pairT s e)
ipra_subst checksum

private theorem rem_read (s e k : PTm n) : Γ ⊢[PRAAx]
    inst2 remBody k (pairT s e) ≐ rem (mixed (succ s) e k) (succ s) := by
  simp only [inst2, remBody,rem,subst_ap2,subst_mixed,subst_fstT,subst_sndT,
    LeanProofs.ConciseIPRA.PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
  refine congrAp2 remF ?_ (congrSucc (fst_pair _ _))
  apply congrAp2 _ (congrSucc (fst_pair _ _))
  let z := sndT (pairT s e)
  have pair : Γ ⊢[PRAAx] pairT z k ≐ pairT e k := by
    have h := Prf.eqCongr (Γ := Γ) (pairT (var 0) (var 1) : PTm 2)
      (σ := ![z,k]) (σ' := ![e,k]) (fun j => by fin_cases j; exact snd_pair _ _; exact .eqRefl _)
    simpa using h
  exact pair

theorem extract_cell {s e l k : PTm n} (h : Γ ⊢[PRAAx] checksum s e l ≐ zero)
    (b : Γ ⊢[PRAAx] lt k l) : Γ ⊢[PRAAx] dvd (succ s) (mixed (succ s) e k) :=
  (rem_read _ _ _).eqSymm.eqTrans (sum_zero_elim _ h b)

private theorem base_checksum {s : PTm n} (hp : Γ ⊢[PRAAx] prime (succ s)) :
    Γ ⊢[PRAAx] checksum s zero s ≐ zero := by
  apply sum_zero_of_bounded
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_pairT,LeanProofs.ConciseIPRA.PTm.subst_zero]
  apply Prf.eqTrans (rem_read _ _ _)
  have hp' := (prime_shift hp).wk (ψ := lt (var 0) (Syn.shift s))
  simp only [Syn.shift,LeanProofs.ConciseIPRA.PTm.subst_succ] at hp'
  apply base_divides hp'
  exact Order.succ_le_succ Prf.hyp0

private theorem shrink {s e l : PTm n}
    (h : Γ ⊢[PRAAx] checksum s e (succ l) ≐ zero) :
    Γ ⊢[PRAAx] checksum s (succ e) l ≐ zero := by
  apply sum_zero_of_bounded
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_pairT,LeanProofs.ConciseIPRA.PTm.subst_succ]
  apply Prf.eqTrans (rem_read _ _ _)
  have hh := (Order.shift_eq h).wk (ψ := lt (var 0) (Syn.shift l))
  simp only [Syn.shift,subst_checksum,LeanProofs.ConciseIPRA.PTm.subst_succ,
    LeanProofs.ConciseIPRA.PTm.subst_zero] at hh
  apply triangle_step
  · exact extract_cell hh (le_trans Prf.hyp0 (le_succ_self _))
  · exact extract_cell hh (Order.succ_le_succ Prf.hyp0)

private theorem width {s i : PTm n} (h : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] monus s i ≐ succ (monus s (succ i)) := by
  have a := eq_add_of_le h
  let r := monus s (succ i)
  have a' : Γ ⊢[PRAAx] s ≐ succ r + i := by ipra_lc natEq a
  exact (congrMonus a' (.eqRefl _)).eqTrans (add_monus _ _)

private theorem full_row {s N : PTm n} (hp : Γ ⊢[PRAAx] prime (succ s))
    (lim : Γ ⊢[PRAAx] le N s) : Γ ⊢[PRAAx] checksum s N (monus s N) ≐ zero := by
  let P : Fm PTm (n+1) := checksum (Syn.shift s) (var 0) (monus (Syn.shift s) (var 0)) ≐ zero
  have result : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    apply qfIndUpTo N (P := P) trivial
    · simp only [P,Fm.subst_eq,subst_checksum,PTm.subst_monus,Syn.subst_inst_shift,
        Syn.subst_var,Syn.inst_zero,LeanProofs.ConciseIPRA.PTm.subst_zero]
      exact (congrAp2 _ (monus_zero _) (.eqRefl _)).eqTrans (base_checksum hp)
    · simp only [P,Fm.subst_eq,subst_checksum,PTm.subst_monus,subst_repl_shift,Syn.subst_var,
        Syn.repl_zero,LeanProofs.ConciseIPRA.PTm.subst_zero]
      apply Prf.impI
      let i : PTm (n+1) := var 0
      let S := Syn.shift s
      let Δ := lt i (Syn.shift N) :: P :: Γ.map Fm.shift
      have a : Δ ⊢[PRAAx] lt i S := le_trans Prf.hyp0 (Order.shift_le lim).wk.wk
      have eq := width a
      have ih : Δ ⊢[PRAAx] checksum S i (monus S i) ≐ zero := Prf.hyp1
      exact shrink ((congrAp2 _ eq.eqSymm (.eqRefl _)).eqTrans ih)
  simpa [P] using result

theorem field_mixed {s e k : PTm n} (hp : Γ ⊢[PRAAx] prime (succ s))
    (bound : Γ ⊢[PRAAx] lt (k+e) s) :
    Γ ⊢[PRAAx] dvd (succ s) (mixed (succ s) e k) := by
  have eb : Γ ⊢[PRAAx] le e s := le_trans (le_add_left _ _) (le_of_lt bound)
  apply extract_cell (full_row hp eb)
  have a := eq_add_of_le eb
  let r := monus s e
  have eq : Γ ⊢[PRAAx] s ≐ r+e := by ipra_lc natEq a
  apply le_of_add_le_add_right (c := e)
  exact le_congr (succ_add _ _).eqSymm eq bound

private abbrev powBody : PTm 2 := pw (succ (var 0)) (var 1)
def powers (N e : PTm n) := ap2 (sumF powBody) N e
ipra_subst powers

theorem powers_zero (e : PTm n) : Γ ⊢[PRAAx] powers zero e ≐ zero := sum_zero _ _
theorem powers_succ (N e : PTm n) : Γ ⊢[PRAAx] powers (succ N) e ≐ powers N e + pw (succ N) e := by
  simpa [powers, inst2, powBody] using sum_succ' (Γ := Γ) powBody N e

private abbrev pureF : Fm PTm 2 := powers (var 0) (var 1) ≐ mixed (var 0) (var 1) zero
private theorem pure0 : ([] : List (Fm PTm 2)) ⊢[PRAAx] pureF := by
  ipra_ind [subst_powers,subst_mixed]
  · exact (powers_zero _).eqTrans (mixed_zero _ _).eqSymm
  · let N : PTm 2 := var 0
    let e : PTm 2 := var 1
    ipra_lc natEq (powers_succ (Γ := [pureF]) N e) - natEq (mixed_succ (Γ := [pureF]) N e zero) +
      natEq (Prf.hyp0 : [pureF] ⊢[PRAAx] pureF) -
      𝔞 (pw (succ N) e) * natEq (rise_zero (Γ := [pureF]) (succ N))

theorem pure_eq_mixed (N e : PTm n) : Γ ⊢[PRAAx] powers N e ≐ mixed N e zero := by
  simpa [pureF] using inst (Γ := Γ) pure0 (![N,e] : Fin 2 → PTm n)

/-- Sum over precisely 1,...,p-1.  The exponent offset enforces positivity. -/
theorem nonzero_power_moment {s h : PTm n} (hp : Γ ⊢[PRAAx] prime (succ s))
    (bound : Γ ⊢[PRAAx] lt (succ h) s) : Γ ⊢[PRAAx] dvd (succ s) (powers s (succ h)) := by
  have eq := field_mixed (k := zero) hp (lt_congr (zero_add _).eqSymm (.eqRefl _) bound)
  have full := dvd_congr (pure_eq_mixed _ _).eqSymm eq
  apply dvd_sub (dvd_congr (powers_succ _ _) full)
  apply dvd_of_eq (w := pw (succ s) h)
  exact (pw_succ _ _).eqTrans (mul_comm _ _)

theorem zeroth_power_moment (s : PTm n) : Γ ⊢[PRAAx] powers s zero ≐ s := by
  let P : Fm PTm 1 := powers (var 0) zero ≐ var 0
  have h : ([] : List (Fm PTm 1)) ⊢[PRAAx] P := by
    ipra_ind [P,subst_powers]
    · exact powers_zero _
    · exact (powers_succ _ _).eqTrans ((congrAdd Prf.hyp0 (pw_zero _)).eqTrans (succ_eq_add_one _).eqSymm)
  simpa [P] using inst (Γ := Γ) h (![s] : Fin 1 → PTm n)

#print axioms nonzero_power_moment
#print axioms zeroth_power_moment
#print axioms triangular_identity
#print axioms mixed_base_identity
#print axioms field_mixed
end GRHPort.RisingMoments
