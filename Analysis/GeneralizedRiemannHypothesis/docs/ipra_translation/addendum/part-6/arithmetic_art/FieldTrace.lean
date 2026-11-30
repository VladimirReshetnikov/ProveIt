import RisingMoments

/-! Rectangular trace and root count on the ordinary representatives. -/
namespace GRHPort.FieldTrace
open_ipra exports
open GRHPort.RisingMoments
open LeanProofs.IPRA.Foundations.ChineseRemainder
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev gbody : PTm 2 := pw (var 1) (var 0)
def gs (x t : PTm n) := ap2 (sumF gbody) t x
ipra_subst gs
theorem gs0 (x : PTm n) : Γ ⊢[PRAAx] gs x zero ≐ zero := sum_zero _ _
theorem gsS (x t : PTm n) : Γ ⊢[PRAAx] gs x (succ t) ≐ gs x t + pw x t := by
  simpa [gs,gbody,inst2] using sum_succ' (Γ := Γ) gbody t x
private abbrev rectB : PTm 2 :=
  gs (pw (succ (var 0)) (fstT (var 1))) (sndT (var 1))
def area (N d t : PTm n) := ap2 (sumF rectB) N (pairT d t)
ipra_subst area
theorem area0 (d t : PTm n) : Γ ⊢[PRAAx] area zero d t ≐ zero := sum_zero _ _
theorem areaS (N d t : PTm n) : Γ ⊢[PRAAx] area (succ N) d t ≐ area N d t + gs (pw (succ N) d) t := by
  refine (sum_succ' rectB N _).eqTrans (congrAdd (.eqRefl _) ?_)
  simp [inst2,rectB]
  exact congrAp2 _ (snd_pair _ _) (congrAp2 powF (fst_pair _ _) (.eqRefl _))

private abbrev trF : Fm PTm 3 :=
  area (var 0) (var 1) (succ (var 2)) ≐ area (var 0) (var 1) (var 2) + powers (var 0) (var 1 * var 2)
private theorem tr0 : ([] : List (Fm PTm 3)) ⊢[PRAAx] trF := by
  ipra_ind [subst_area,subst_powers]
  · exact (area0 _ _).eqTrans ((congrAdd (area0 _ _) (powers_zero _)).eqTrans (zero_add _)).eqSymm
  · let N : PTm 3 := var 0
    let d : PTm 3 := var 1
    let t : PTm 3 := var 2
    ipra_lc natEq (areaS (Γ := [trF]) N d (succ t)) - natEq (areaS (Γ := [trF]) N d t)
      - natEq (powers_succ (Γ := [trF]) N (d*t)) + natEq (Prf.hyp0 : [trF] ⊢[PRAAx] trF)
      + natEq (gsS (Γ := [trF]) (pw (succ N) d) t) + natEq (pw_pow (Γ := [trF]) (succ N) d t)
theorem area_column (N d t : PTm n) : Γ ⊢[PRAAx]
    area N d (succ t) ≐ area N d t + powers N (d*t) := by
  simpa [trF] using inst (Γ := Γ) tr0 (![N,d,t] : Fin 3 → PTm n)

private abbrev emptyF : Fm PTm 2 := area (var 0) (var 1) zero ≐ zero
private theorem empty0 : ([] : List (Fm PTm 2)) ⊢[PRAAx] emptyF := by
  ipra_ind [subst_area]
  · exact area0 _ _
  · exact (areaS _ _ _).eqTrans ((congrAdd Prf.hyp0 (gs0 _)).eqTrans (zero_add _))
private theorem empty (N d : PTm n) : Γ ⊢[PRAAx] area N d zero ≐ zero := by
  simpa [emptyF] using inst (Γ := Γ) empty0 (![N,d] : Fin 2 → PTm n)

private theorem cgAdd {s a b c e : PTm n} (h : Γ ⊢[PRAAx] rem a (succ s) ≐ rem b (succ s))
    (k : Γ ⊢[PRAAx] rem c (succ s) ≐ rem e (succ s)) :
    Γ ⊢[PRAAx] rem (a+c) (succ s) ≐ rem (b+e) (succ s) := by
  let p := succ s
  apply rem_eq_of_eq' (k₁ := quo b p + quo e p) (k₂ := quo a p + quo c p)
  ipra_lc natEq (eq_add_quo_of_rem_eq (Common.succ_pos s) h) + natEq (eq_add_quo_of_rem_eq (Common.succ_pos s) k)

private theorem same {s a b : PTm n} (eq : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] rem a (succ s) ≐ rem b (succ s) := congrAp2 remF eq (.eqRefl _)

private theorem addZeroMod {s a b c : PTm n} (h : Γ ⊢[PRAAx] rem a (succ s) ≐ rem b (succ s))
    (z : Γ ⊢[PRAAx] dvd (succ s) c) : Γ ⊢[PRAAx] rem (a+c) (succ s) ≐ rem b (succ s) :=
  (cgAdd h (z.eqTrans (rem_zero _).eqSymm)).eqTrans (same (add_zero _))

private theorem area_one (s d : PTm n) : Γ ⊢[PRAAx] area s d one ≐ s :=
  (area_column _ _ _).eqTrans ((congrAdd (empty _ _)
    ((congrAp2 _ (.eqRefl _) (mul_zero _)).eqTrans (zeroth_power_moment _))).eqTrans (zero_add _))

/-- The rectangular geometric trace is the single constant column modulo p. -/
theorem trace_mod {s d u : PTm n} (hp : Γ ⊢[PRAAx] prime (succ s))
    (prod : Γ ⊢[PRAAx] succ d * succ u ≐ s) :
    Γ ⊢[PRAAx] rem (area s (succ d) (succ u)) (succ s) ≐ rem s (succ s) := by
  let P : Fm PTm (n+1) := rem (area (Syn.shift s) (succ (Syn.shift d)) (succ (var 0))) (succ (Syn.shift s))
    ≐ rem (Syn.shift s) (succ (Syn.shift s))
  have out : Γ ⊢[PRAAx] P.subst (Syn.inst u) := by
    apply qfIndUpTo u (P := P) trivial
    · simpa [P] using same (area_one (Γ := Γ) s (succ d))
    · ipra_ind_simp [P,subst_area,subst_ap2,subst_repl_shift]
      apply Prf.impI
      let j : PTm (n+1) := var 0
      let S := Syn.shift s
      let D := Syn.shift d
      let Δ := lt j (Syn.shift u) :: P :: Γ.map Fm.shift
      have q : Δ ⊢[PRAAx] succ D * succ (Syn.shift u) ≐ S := by
        simpa [S,D,Syn.shift] using (Order.shift_eq prod).wk.wk
      have b : Δ ⊢[PRAAx] lt (succ D * succ j) S :=
        lt_congr (.eqRefl _) q (Order.mul_lt_mul_left (Common.one_le_succ _) (Order.succ_le_succ Prf.hyp0))
      have hp' : Δ ⊢[PRAAx] prime (succ S) := by
        simpa [S,Syn.shift] using (LeanProofs.IPRA.AnalyticNumberTheory.Fermat.prime_shift hp).wk.wk
      let z := succ D * j + D
      have ex : Δ ⊢[PRAAx] succ D * succ j ≐ succ z := by dsimp [z]; ipra_ring
      have h := nonzero_power_moment hp' (lt_congr ex (.eqRefl _) b)
      apply Prf.eqTrans (same (area_column _ _ _))
      exact addZeroMod (s := S) Prf.hyp1 (dvd_congr (congrAp2 _ (.eqRefl _) ex.eqSymm) h)
  simpa [P] using out

private theorem unit_small {s : PTm n} (hp : Γ ⊢[PRAAx] prime (succ s)) :
    Γ ⊢[PRAAx] rem one (succ s) ≐ one :=
  (Division.div_mod_of_lt (Prf.eqRefl _) hp.andE₁).andE₂

private theorem fix_product {s a b : PTm n} (pos : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (h : Γ ⊢[PRAAx] rem a (succ s) ≐ rem (a*b) (succ s)) :
    Γ ⊢[PRAAx] dvd (succ s) (a * pred b) := by
  apply dvd_of_rem_eq (x := a)
  exact h.eqTrans (same (show Γ ⊢[PRAAx] a*b ≐ a+a*pred b by ipra_lc 𝔞 a * natEq pos))

private theorem eqUnit {s b : PTm n} (hp : Γ ⊢[PRAAx] prime (succ s))
    (pos : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (h : Γ ⊢[PRAAx] dvd (succ s) (pred b)) : Γ ⊢[PRAAx] rem b (succ s) ≐ one := by
  apply (same (show Γ ⊢[PRAAx] b ≐ one + pred b by ipra_lc natEq pos)).eqTrans
  exact (addZeroMod (Prf.eqRefl _) h).eqTrans (unit_small hp)

theorem unit_period {s a : PTm n} (hp : Γ ⊢[PRAAx] prime (succ s))
    (bound : Γ ⊢[PRAAx] lt (succ a) (succ s)) : Γ ⊢[PRAAx] rem (pw (succ a) s) (succ s) ≐ one := by
  let x := succ a
  let b := pw x s
  have pos := Common.pos_pw (Γ := Γ) (Common.succ_pos a) s
  have f := fermat_at hp x
  have c : Γ ⊢[PRAAx] rem x (succ s) ≐ rem (x*b) (succ s) :=
    f.eqSymm.eqTrans (same ((pw_succ _ _).eqTrans (mul_comm _ _)))
  apply Prf.orE (euclid_lemma_at hp (fix_product pos c))
  · have z : (dvd (succ s) x :: Γ) ⊢[PRAAx] x ≐ zero := (Division.div_mod_of_lt (Prf.eqRefl _) bound.wk).andE₂.eqSymm.eqTrans Prf.hyp0
    exact succ_ne_zero' _ z
  · exact eqUnit hp.wk pos.wk Prf.hyp0

private abbrev telescopeF : Fm PTm 2 :=
  gs (var 1) (var 0) * var 1 + one ≐ gs (var 1) (var 0) + pw (var 1) (var 0)
private theorem telescope0 : ([] : List (Fm PTm 2)) ⊢[PRAAx] telescopeF := by
  ipra_ind [subst_gs,subst_ap2]
  · let y : PTm 1 := var 0
    refine withEq (gs0 y) fun a => withEq (pw_zero y) fun b => ?_
    apply deriveNat; ipra_simps; rw [a,b]; ring
  · let y : PTm 2 := var 1
    let t : PTm 2 := var 0
    ipra_lc (𝔞 y - 1) * natEq (gsS (Γ := [telescopeF]) y t) -
      natEq (pw_succ (Γ := [telescopeF]) y t) + natEq (Prf.hyp0 : [telescopeF] ⊢[PRAAx] telescopeF)

private theorem telescope (y t : PTm n) : Γ ⊢[PRAAx] gs y t*y+one ≐ gs y t+pw y t := by
  simpa [telescopeF] using inst (Γ := Γ) telescope0 (![t,y] : Fin 2 → PTm n)

theorem nonunit_filter {s y t : PTm n} (hp : Γ ⊢[PRAAx] prime (succ s))
    (pos : Γ ⊢[PRAAx] y ≐ succ (pred y))
    (non : Γ ⊢[PRAAx] neg (rem y (succ s) ≐ one)) (root : Γ ⊢[PRAAx] rem (pw y t) (succ s) ≐ one) :
    Γ ⊢[PRAAx] dvd (succ s) (gs y t) := by
  let J := gs y t
  let p := succ s
  have e : Γ ⊢[PRAAx] rem J p ≐ rem (J*y) p :=
    rem_of_balanced_add (Common.succ_pos s) (.eqRefl _) (telescope y t)
      (root.eqTrans (unit_small hp).eqSymm) (.eqRefl _)
  refine .orE (euclid_lemma_at hp (fix_product pos e)) Prf.hyp0 ?_
  exact .botE _ (.impE non.wk (eqUnit hp.wk pos.wk Prf.hyp0))

private abbrev unitF : Fm PTm 3 :=
  let p := succ (var 2)
  rem (var 1) p ≐ rem one p ⟶
    (rem (pw (var 1) (var 0)) p ≐ rem one p ⋏ rem (gs (var 1) (var 0)) p ≐ rem (var 0) p)
private theorem unit0 : ([] : List (Fm PTm 3)) ⊢[PRAAx] unitF := by
  ipra_ind (⟨trivial,⟨trivial,trivial⟩⟩) [subst_gs,subst_ap2]
  · exact .impI (.andI (same (pw_zero _)) (same (gs0 _)))
  · let y : PTm 3 := var 1
    let t : PTm 3 := var 0
    let s : PTm 3 := var 2
    let h := rem y (succ s) ≐ rem one (succ s)
    let Δ := h :: [unitF]
    apply Prf.impI
    have ih := Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] unitF) Prf.hyp0
    refine .andI ?_ ?_
    · exact (same (pw_succ y t)).eqTrans ((rem_mul_congr_both (Common.succ_pos s) ih.andE₁ Prf.hyp0).eqTrans (same (one_mul one)))
    · exact (same (gsS y t)).eqTrans ((cgAdd ih.andE₂ ih.andE₁).eqTrans (same (succ_eq_add_one t).eqSymm))

theorem unit_filter {s y : PTm n} (t : PTm n) (h : Γ ⊢[PRAAx] rem y (succ s) ≐ rem one (succ s)) :
    Γ ⊢[PRAAx] rem (gs y t) (succ s) ≐ rem t (succ s) := by
  have r := inst (Γ := Γ) unit0 (![t,y,s] : Fin 3 → PTm n)
  simp [unitF] at r
  exact (Prf.impE r h).andE₂

theorem root_filter {s d t a : PTm n} (hp : Γ ⊢[PRAAx] prime (succ s))
    (bound : Γ ⊢[PRAAx] lt (succ a) (succ s)) (prod : Γ ⊢[PRAAx] d*t ≐ s) :
    Γ ⊢[PRAAx] rem (gs (pw (succ a) d) t) (succ s) ≐ rem (t * eqb (rem (pw (succ a) d) (succ s)) one) (succ s) := by
  let x := succ a
  let y := pw x d
  let p := succ s
  have rt : Γ ⊢[PRAAx] rem (pw y t) p ≐ one :=
    (same ((pw_pow x d t).eqTrans (congrAp2 powF prod (.eqRefl _)))).eqTrans (unit_period hp bound)
  refine .orE (eq_or_ne (rem y p) one) ?_ ?_
  · have j := unit_filter (y := y) t (Prf.hyp0.eqTrans (unit_small hp.wk).eqSymm)
    exact j.eqTrans (same ((congrMul (.eqRefl t) (eqb_of_eq Prf.hyp0)).eqTrans ((mul_comm t one).eqTrans (one_mul t)))).eqSymm
  · have z := nonunit_filter hp.wk (Common.pos_pw (Common.succ_pos _) d) Prf.hyp0 rt.wk
    exact z.eqTrans ((same ((congrMul (.eqRefl t) (eqb_of_ne Prf.hyp0)).eqTrans (mul_zero t))).eqTrans (rem_zero _)).eqSymm

def mark (s d x : PTm n) := eqb (rem (pw x d) (succ s)) one
ipra_subst mark
abbrev countB : PTm 2 := mark (fstT (var 1)) (sndT (var 1)) (succ (var 0))
def count (N s d : PTm n) := ap2 (sumF countB) N (pairT s d)
ipra_subst count
theorem count0 (s d : PTm n) : Γ ⊢[PRAAx] count zero s d ≐ zero := sum_zero _ _
theorem countS (N s d : PTm n) : Γ ⊢[PRAAx] count (succ N) s d ≐ count N s d + mark s d (succ N) := by
  refine (sum_succ' countB N _).eqTrans (congrAdd (.eqRefl _) ?_)
  simp [inst2,countB]
  have h := Prf.eqCongr (Γ := Γ) (mark (var 0) (var 1) (var 2) : PTm 3)
    (σ := ![fstT (pairT s d),sndT (pairT s d),succ N]) (σ' := ![s,d,succ N])
    (fun j => by fin_cases j; exact fst_pair _ _; exact snd_pair _ _; exact .eqRefl _)
  simpa using h

theorem scaled_count {s d t : PTm n} (hp : Γ ⊢[PRAAx] prime (succ s))
    (prod : Γ ⊢[PRAAx] d*t ≐ s) : Γ ⊢[PRAAx] rem (area s d t) (succ s) ≐ rem (t*count s s d) (succ s) := by
  let P : Fm PTm (n+1) := rem (area (var 0) (Syn.shift d) (Syn.shift t)) (succ (Syn.shift s))
    ≐ rem (Syn.shift t * count (var 0) (Syn.shift s) (Syn.shift d)) (succ (Syn.shift s))
  have out : Γ ⊢[PRAAx] P.subst (Syn.inst s) := by
    apply qfIndUpTo s (P := P) trivial
    · simp [P]
      exact same ((area0 _ _).eqTrans ((congrMul (.eqRefl _) (count0 _ _)).eqTrans (mul_zero _)).eqSymm)
    · ipra_ind_simp [P,subst_area,subst_count,subst_ap2,subst_repl_shift]
      apply Prf.impI
      let i : PTm (n+1) := var 0
      let S := Syn.shift s
      let D := Syn.shift d
      let T := Syn.shift t
      let Δ := lt i S :: P :: Γ.map Fm.shift
      have q : Δ ⊢[PRAAx] D*T ≐ S := by simpa [D,T,S,Syn.shift] using (Order.shift_eq prod).wk.wk
      have hp' : Δ ⊢[PRAAx] prime (succ S) := by
        simpa [S,Syn.shift] using (LeanProofs.IPRA.AnalyticNumberTheory.Fermat.prime_shift hp).wk.wk
      have row := root_filter hp' (a := i) (Order.succ_le_succ Prf.hyp0) q
      apply Prf.eqTrans (same (areaS _ _ _))
      apply Prf.eqTrans (cgAdd Prf.hyp1 row)
      exact same ((mul_add _ _ _).eqSymm.eqTrans (congrMul (.eqRefl _) (countS _ _ _).eqSymm))
  simpa [P] using out

/-- Count of d-th roots using positive representatives, in trace form. -/
theorem root_trace {s d t : PTm n} (hp : Γ ⊢[PRAAx] prime (succ s))
    (prod : Γ ⊢[PRAAx] succ d * succ t ≐ s) :
    Γ ⊢[PRAAx] rem (succ t * count s s (succ d)) (succ s) ≐ rem s (succ s) :=
  (scaled_count hp prod).eqSymm.eqTrans (trace_mod hp prod)
#print axioms trace_mod
#print axioms root_filter
#print axioms root_trace
end GRHPort.FieldTrace
