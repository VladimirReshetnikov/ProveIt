import IPRADerivations.AnalyticNumberTheory.StepAt

/-!
# One stage of the contraction (`pnt_ipra_constructive_2026-11-14`, §"Integer thresholds and the modulus")

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `contraction.tex`: "The hypotheses of
Lemma con:one-step are therefore met at every rational `x ≥ P_{j+1}` … We retain only a decrement `δ` at each
step." Here the stage bound `D|ψ(m) − Fm| ≤ AFm` on `[2^s, X]` (a single iPRA formula `Stage`, all `m ≤ X`
at once, with one mesh `K` and one denominator `F = L!` fixed by `X`) improves to the stage bound with `A − 3`
on `[2^{s'}, X]`, where (`sN`)

  `s' = 2(s + P(c + 1)) + 2`,  `c = Lin + Cst` (`StepCondition`), `P = Pq D A` (`StepAt`).

Every `m ≥ 2^{s'}` has `ℓ(m) ≥ s' − 1`, hence `2s + 1 ≤ ℓ` and at least `c` blocks (`B_lower`), so
`StepAt.step_at` applies at `m`; the size conditions at `m` follow from those at `X` (`sizes_at`).

* `stage_restrict`: a stage bound up to `X` holds up to every `x ≤ X`;
* `clog_ge`: `2^s ≤ m` gives `s ≤ λ(m)`;
* `B_lower`: `2(σ₀ + P(c + 1)) ≤ ℓ` gives `c ≤ B`;
* `stage_advance`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.StageAdvance

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.BlockTests (one_le_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.StepCondition (DecLin DecCst mul_le2)
open LeanProofs.IPRA.AnalyticNumberTheory.StepParams (ell muP BP clog_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.StepAt (Pq step_at)
open LeanProofs.IPRA.AnalyticNumberTheory.FourthRootSum (Q4)
open LeanProofs.IPRA.AnalyticNumberTheory.PNTStageStep (pos_of_one_le)
open LeanProofs.IPRA.Analysis.Products (fact)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Restriction and logarithm facts -/

theorem stage_restrict {x X Y D A K L : PTm n} (hxX : Γ ⊢[PRAAx] le x X) (h : Γ ⊢[PRAAx] Stage X Y D A K L) :
    Γ ⊢[PRAAx] Stage x Y D A K L := by
  have hx : (Γ.map Fm.shift) ⊢[PRAAx] le (Syn.shift (succ x)) (Syn.shift (succ X)) := by
    simpa [Syn.shift] using Order.succ_le_succ (Order.shift_le hxX)
  exact .allI (.impI (.impI (.impE (.impE h.allOpen.wk.wk (lt_of_lt_of_le Prf.hyp1 hx.wk.wk)) Prf.hyp0)))

/-- The index of the opened stage lies below its ceiling. -/
theorem stage_index_le (X : PTm n) {φ : Fm PTm (n + 1)} :
    (φ :: lt (var 0) (Syn.shift (succ X)) :: Γ.map Fm.shift) ⊢[PRAAx] le (var 0) (Syn.shift X) := by
  have h : (φ :: lt (var 0) (Syn.shift (succ X)) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift (succ X)) := Prf.hyp1
  exact Order.le_of_lt_succ (by simpa [Syn.shift] using h)

/-- `2^s ≤ m` gives `s ≤ λ(m)`. -/
theorem clog_ge {s m : PTm n} (h : Γ ⊢[PRAAx] le (pw two s) m) : Γ ⊢[PRAAx] le s (clog m) := by
  refine .orE (lt_or_le (clog m) s) ?_ Prf.hyp0
  have p2 : (lt (clog m) s :: Γ) ⊢[PRAAx] (two : PTm n) ≐ succ (pred two) := pos_of_one_le (le_succ_self one)
  have a := pw_le_exp p2 (Prf.hyp0 : (lt (clog m) s :: Γ) ⊢[PRAAx] le (succ (clog m)) s)
  have e := natEq (pw_succ (Γ := lt (clog m) s :: Γ) two (clog m))
  have b := Prf.andE₁ (clog_spec (Γ := lt (clog m) s :: Γ) m)
  have c := one_le_pw' (Γ := lt (clog m) s :: Γ) (le_succ_self one) (clog m)
  have d : (lt (clog m) s :: Γ) ⊢[PRAAx] lt (pw two (clog m)) (pw two (clog m)) := by
    ipra_le sl a + sl h.wk + sl b + sl c with e
  exact lt_irrefl _ _ d

/-- At least `c` blocks: `2(σ₀ + P(c + 1)) ≤ ℓ` gives `c ≤ ⌊(ℓ − μ − σ₀)/P⌋`. -/
theorem B_lower {x s0 P c : PTm n} (hP : Γ ⊢[PRAAx] le one P)
    (hl : Γ ⊢[PRAAx] le (two * (s0 + P * succ c)) (ell x)) : Γ ⊢[PRAAx] le c (BP x s0 P) := by
  have twoSucc : Γ ⊢[PRAAx] (two : PTm n) ≐ succ one := .eqRefl _
  have halfMultiple := Division.mul_quo_le (x := ell x) twoSucc
  have halfRead := natEq (eq_add_of_le (Division.quo_le_self (x := ell x) twoSucc))
  have capacity : Γ ⊢[PRAAx] le (s0 + P * c) (monus (ell x) (muP x)) :=
    mul_le_cancel (d' := one) (by ipra_le sl hl + sl halfMultiple + 2 * 𝔞 P with 2 * halfRead)
  have hs0 : Γ ⊢[PRAAx] le s0 (monus (ell x) (muP x)) :=
    le_trans (by ipra_le 𝔞 P * 𝔞 c) capacity
  exact Division.le_quo_of_mul_le (pos_of_one_le hP)
    (by ipra_le sl capacity with natEq (eq_add_of_le hs0))

/-! ## Sizes at `m ≤ X` -/

alias q4_mono := SymmetryPointwise.Q4_mono

theorem pp_mono {m X : PTm n} (hX : Γ ⊢[PRAAx] le one X) (h : Γ ⊢[PRAAx] le m X) :
    Γ ⊢[PRAAx] le (pw m m) (pw X X) :=
  le_trans (pw_le_pw m h) (pw_le_exp (pos_of_one_le hX) h)

theorem p4_mono {m X : PTm n} (h : Γ ⊢[PRAAx] le m X) :
    Γ ⊢[PRAAx] le (pw two (two * (two * m))) (pw two (two * (two * X))) :=
  pw_le_exp (pos_of_one_le (le_succ_self one)) (le_scale two (le_scale two h))

theorem shift_one_le {x : PTm n} (h : Γ ⊢[PRAAx] le one x) :
    (Γ.map Fm.shift) ⊢[PRAAx] le one (Syn.shift x) := by
  simpa [Syn.shift] using Order.shift_le h

/-- Fixed ceiling, mesh, and denominator bounds for every stage. -/
structure StageSizeBounds (Γ : List (Fm PTm n)) (X K L : PTm n) : Prop where
  mesh_pos : Γ ⊢[PRAAx] le one K
  ceiling_pos : Γ ⊢[PRAAx] le one X
  fourth_power_le_mesh : Γ ⊢[PRAAx] le (Q4 X) K
  mesh_fourth_power : Γ ⊢[PRAAx] le (K * Q4 X) L
  mesh_exp : Γ ⊢[PRAAx] le (K * pw two (two * (two * X))) L
  mesh_ceiling : Γ ⊢[PRAAx] le (K * X) L
  ceiling_le_denominator : Γ ⊢[PRAAx] le X L
  ceiling_le_mesh : Γ ⊢[PRAAx] le X K
  mesh_self_power : Γ ⊢[PRAAx] le (K * pw X X) L
  twice_ceiling : Γ ⊢[PRAAx] le (two * X) (fact L)
  twice_mesh_ceiling : Γ ⊢[PRAAx] le (two * (K * X)) (fact L)
  denominator_bound : Γ ⊢[PRAAx] le (num 4 * K + two) (fact L)

theorem StageSizeBounds.shift {X K L : PTm n} (h : StageSizeBounds Γ X K L) :
    StageSizeBounds (Γ.map Fm.shift) (Syn.shift X) (Syn.shift K) (Syn.shift L) := by
  constructor
  · exact shift_one_le h.mesh_pos
  · exact shift_one_le h.ceiling_pos
  · simpa [Syn.shift] using Order.shift_le h.fourth_power_le_mesh
  · simpa [Syn.shift] using Order.shift_le h.mesh_fourth_power
  · simpa [Syn.shift] using Order.shift_le h.mesh_exp
  · simpa [Syn.shift] using Order.shift_le h.mesh_ceiling
  · exact Order.shift_le h.ceiling_le_denominator
  · exact Order.shift_le h.ceiling_le_mesh
  · simpa [Syn.shift] using Order.shift_le h.mesh_self_power
  · simpa [Syn.shift] using Order.shift_le h.twice_ceiling
  · simpa [Syn.shift] using Order.shift_le h.twice_mesh_ceiling
  · simpa [Syn.shift] using Order.shift_le h.denominator_bound

/-! ## The stage advance -/

/-- The block-count constant `c = Lin + Cst`. -/
abbrev Cc (D A s : PTm n) : PTm n := DecLin D A (Pq D A) s + DecCst D A (Pq D A) s

/-- The next stage exponent `s' = 2(s + P(c + 1)) + 2`. -/
abbrev sN (D A s : PTm n) : PTm n := two * (s + Pq D A * succ (Cc D A s)) + two

/-- The stage exponent grows at each advance. -/
theorem le_sN (D A s : PTm n) : Γ ⊢[PRAAx] le s (sN D A s) := by
  have h := mul_le_mul_right s (le_succ_self (Γ := Γ) one)
  exact le_trans (le_congr (one_mul s) (.eqRefl _) h)
    (le_trans (mul_le_mul_left two (le_add_right s _)) (le_add_right _ _))

/-- A positive base-two exponent gives a lower bound of two on its power. -/
theorem two_le_of_pow_bound {s m : PTm n} (hs : Γ ⊢[PRAAx] le one s)
    (hm : Γ ⊢[PRAAx] le (pw two s) m) : Γ ⊢[PRAAx] le two m :=
  le_trans (le_congr (pw_one two) (.eqRefl _) (pw_le_exp Common.two_pos hs)) hm

theorem le_sum5 {a b c d e : PTm n} : Γ ⊢[PRAAx] le a ((((a + b) + c) + d) + e) := by
  ipra_le 𝔞 b + 𝔞 c + 𝔞 d + 𝔞 e

theorem one_le_Cc {D A s : PTm n} (hA1 : Γ ⊢[PRAAx] le one A) : Γ ⊢[PRAAx] le one (Cc D A s) := by
  have a := one_le_mul hA1 hA1
  have b : Γ ⊢[PRAAx] le (num 3 * (A * A)) (Cc D A s) := le_sum5
  exact le_trans (by ipra_le 3 * sl a + 2) b

/-- The step at one point `m ∈ [2^{s'}, X]`. -/
theorem stage_point {m X s D A K L : PTm n} (hs0 : Γ ⊢[PRAAx] le one s) (hA1 : Γ ⊢[PRAAx] le one A)
    (hA4 : Γ ⊢[PRAAx] le A (two * (two * D))) (hD1 : Γ ⊢[PRAAx] le one D)
    (hAP : Γ ⊢[PRAAx] le (num 576 * D * Pq D A) (A * A)) (hZ : Γ ⊢[PRAAx] le (num 1600 * D) (pw two s))
    (hK : Γ ⊢[PRAAx] le one K) (hX1 : Γ ⊢[PRAAx] le one X) (hX4 : Γ ⊢[PRAAx] le (Q4 X) K)
    (hL4 : Γ ⊢[PRAAx] le (K * Q4 X) L) (hP : Γ ⊢[PRAAx] le (K * pw two (two * (two * X))) L)
    (hKx : Γ ⊢[PRAAx] le (K * X) L) (hxL : Γ ⊢[PRAAx] le X L) (hxK : Γ ⊢[PRAAx] le X K)
    (hNN : Γ ⊢[PRAAx] le (K * pw X X) L) (hF : Γ ⊢[PRAAx] le (two * X) (fact L))
    (h2K : Γ ⊢[PRAAx] le (two * (K * X)) (fact L)) (hF4 : Γ ⊢[PRAAx] le (num 4 * K + two) (fact L))
    (hst : Γ ⊢[PRAAx] Stage X (pw two s) D A K L)
    (hm : Γ ⊢[PRAAx] le (pw two (sN D A s)) m) (hmX : Γ ⊢[PRAAx] le m X) :
    Γ ⊢[PRAAx] le (D * absd (Psi wt m (pairT K (fact L))) (fact L * m) + num 3 * (fact L * m)) (A * (fact L * m)) := by
  have hc1 := one_le_Cc (D := D) (s := s) hA1
  have hPq := LeanProofs.IPRA.AnalyticNumberTheory.StepAt.one_le_Pq (Γ := Γ) D A
  have h2m := two_le_of_pow_bound (le_trans hs0 (le_sN D A s)) hm
  have hcg := clog_ge hm
  have hcl : Γ ⊢[PRAAx] clog m ≐ succ (ell m) := pos_of_one_le (clog_pos h2m)
  have ec := natEq hcl
  have hP1 : Γ ⊢[PRAAx] le one (Pq D A * succ (Cc D A s)) := one_le_mul hPq (le_trans hc1 (le_succ_self _))
  have hl : Γ ⊢[PRAAx] le (two * s + one) (ell m) := by
    ipra_le sl hcg + 2 * sl hP1 + 2 with ec
  have hlB : Γ ⊢[PRAAx] le (two * (s + Pq D A * succ (Cc D A s))) (ell m) := by ipra_le sl hcg + 1 with ec
  have hcB := B_lower hPq hlB
  have hAAP : Γ ⊢[PRAAx] le one (A * A * Pq D A) := one_le_mul (one_le_mul hA1 hA1) hPq
  have hBB : Γ ⊢[PRAAx] le (BP m s (Pq D A)) (A * A * Pq D A * BP m s (Pq D A)) := by
    have q := le_scale (BP m s (Pq D A)) hAAP
    ipra_le sl q
  have hq4 := q4_mono hmX
  have hp4 := p4_mono hmX
  have hpp := pp_mono hX1 hmX
  exact step_at h2m hs0 hl hK (le_trans hq4 hX4) (le_trans (le_scale _ hq4) hL4)
    (le_trans (le_scale _ hp4) hP) (le_trans (le_scale _ hmX) hKx) (le_trans hmX hxL)
    (le_trans hmX hxK) (le_trans (le_scale _ hpp) hNN) (le_trans (le_scale _ hmX) hF)
    (le_trans (le_scale _ (le_scale _ hmX)) h2K) hF4 hA1 hA4 hD1 hAP hZ
    (le_trans hcB hBB) (le_trans hc1 hcB) (stage_restrict hmX hst)

/-- The stage bound on `[2^s, X]` with `A ≥ 3` improves to `A − 3` on `[2^{s'}, X]`. -/
theorem stage_advance {X s D A K L : PTm n} (hs0 : Γ ⊢[PRAAx] le one s) (hA3 : Γ ⊢[PRAAx] le (num 3) A)
    (hA4 : Γ ⊢[PRAAx] le A (two * (two * D))) (hD1 : Γ ⊢[PRAAx] le one D)
    (hAP : Γ ⊢[PRAAx] le (num 576 * D * Pq D A) (A * A)) (hZ : Γ ⊢[PRAAx] le (num 1600 * D) (pw two s))
    (hK : Γ ⊢[PRAAx] le one K) (hX1 : Γ ⊢[PRAAx] le one X) (hX4 : Γ ⊢[PRAAx] le (Q4 X) K)
    (hL4 : Γ ⊢[PRAAx] le (K * Q4 X) L) (hP : Γ ⊢[PRAAx] le (K * pw two (two * (two * X))) L)
    (hKx : Γ ⊢[PRAAx] le (K * X) L) (hxL : Γ ⊢[PRAAx] le X L) (hxK : Γ ⊢[PRAAx] le X K)
    (hNN : Γ ⊢[PRAAx] le (K * pw X X) L) (hF : Γ ⊢[PRAAx] le (two * X) (fact L))
    (h2K : Γ ⊢[PRAAx] le (two * (K * X)) (fact L)) (hF4 : Γ ⊢[PRAAx] le (num 4 * K + two) (fact L))
    (hst : Γ ⊢[PRAAx] Stage X (pw two s) D A K L) :
    Γ ⊢[PRAAx] Stage X (pw two (sN D A s)) D (monus A (num 3)) K L := by
  have hA1 : Γ ⊢[PRAAx] le one A := le_trans (by ipra_le 2) hA3
  have sizes : StageSizeBounds Γ X K L := ⟨hK, hX1, hX4, hL4, hP, hKx, hxL, hxK, hNN, hF, h2K, hF4⟩
  have b := sizes.shift
  have t19 : (Γ.map Fm.shift) ⊢[PRAAx] Stage (Syn.shift X) (pw two (Syn.shift s)) (Syn.shift D) (Syn.shift A)
      (Syn.shift K) (Syn.shift L) := by
    have a := hst.shift
    simp only [Stage, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_le, subst_lt, subst_ap2, PTm.subst_mul,
      PTm.subst_add, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Syn.up_zero, subst_up_shift_pal, subst_pairT] at a
    exact a
  refine .allI (.impI (.impI ?_))
  let Θ : List (Fm PTm (n + 1)) := le (Syn.shift (pw two (sN D A s))) (var 0) ::
    lt (var 0) (Syn.shift (succ X)) :: Γ.map Fm.shift
  have hmX : Θ ⊢[PRAAx] le (var 0) (Syn.shift X) := stage_index_le X
  have hm : Θ ⊢[PRAAx] le (pw two (sN (Syn.shift D) (Syn.shift A) (Syn.shift s))) (var 0) := by
    have e : Syn.shift (pw two (sN D A s)) = pw two (sN (Syn.shift D) (Syn.shift A) (Syn.shift s)) :=
      by simp [Syn.shift, PTm.subst_num]
    rw [← e]
    exact Prf.hyp0
  have r := stage_point (Γ := Θ) (shift_one_le hs0).wk.wk (shift_one_le hA1).wk.wk
    (by simpa [Syn.shift] using (Order.shift_le hA4).wk.wk) (shift_one_le hD1).wk.wk
    (by simpa [Syn.shift] using (Order.shift_le hAP).wk.wk)
    (by simpa [Syn.shift] using (Order.shift_le hZ).wk.wk)
    b.mesh_pos.wk.wk b.ceiling_pos.wk.wk b.fourth_power_le_mesh.wk.wk b.mesh_fourth_power.wk.wk
    b.mesh_exp.wk.wk b.mesh_ceiling.wk.wk b.ceiling_le_denominator.wk.wk b.ceiling_le_mesh.wk.wk
    b.mesh_self_power.wk.wk b.twice_ceiling.wk.wk b.twice_mesh_ceiling.wk.wk b.denominator_bound.wk.wk t19.wk.wk hm hmX
  have hA3' : Θ ⊢[PRAAx] le (num 3) (Syn.shift A) := by
    simpa [Syn.shift] using (Order.shift_le hA3).wk.wk
  have e := natEq (eq_add_of_le hA3')
  rw [show Syn.shift (pairT K (fact L)) = pairT (Syn.shift K) (fact (Syn.shift L)) by simp [Syn.shift],
    show Syn.shift (fact L) = fact (Syn.shift L) by simp [Syn.shift],
    show Syn.shift (monus A (num 3)) = monus (Syn.shift A) (num 3) by simp [Syn.shift, PTm.subst_num]]
  ipra_le sl r with 𝔞 (fact (Syn.shift L)) * 𝔞 (var 0) * e

end LeanProofs.IPRA.AnalyticNumberTheory.StageAdvance
