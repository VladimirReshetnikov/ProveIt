import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.ResidueMod
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.MonoConv
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.PacketDivides
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue
import IPRADerivations.DiophantineNumberTheory.Coprime

/-!
# GRH in iPRA, step 37: one step of the bounded inverse search

Fix a prime `p` and two monic words `H = Dh + X^e` (`e ≥ 1`) and `G = Dg + X^g`, at a working
width `N ≥ e + (e + 1) + (g + 1)`. For a multiplier word `n < p^e` the residue
`A(n) = (n · G) rem H` (`resA`) lies below `p^e`. The report's least-degree argument
(formal chapter, `frm:bezout-supplier`) is carried out as a descent on `A(n)`:

* `nrm_full`: a nonzero residue `α` of degree `s` becomes monic after scaling by the inverse
  `c` of its leading coefficient (`PowerResidue.inv`, with `gcd` from primality); the scaled
  word is `fullWord p s Dd`, and `resA (c · n) = c · α` (`res_scale`);
* dividing `H` by this monic leaves `S` with `S < p^s`, and `S` is again a residue,
  `S = A(n')` for an explicit `n' < p^e` (`res_next`); the proof uses only the residue laws of
  `GRH/Arithmetic/Residue/ResidueMod` and the unit law `pmul_one_left`;
* if `s ≥ 1`, `S ≠ 0` (`next_ne_zero`): otherwise the monic of degree `s < e` divides `H`,
  which the packet's irreducibility bit of `H` excludes (`no_proper_factor`, from
  `GRH/Arithmetic/Residue/PacketDivides.divides_of_word` and `irred_no_div`);
* if `s = 0`, the scaled multiplier already has residue `1` (`res_unit`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## The unit word -/

theorem coef_one_zero {p : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) :
    Γ ⊢[PRAAx] coef p (succ zero) zero ≐ succ zero :=
  coef_const_zero (le_trans le_one_two hp2) hp2

theorem coef_one_high {p t : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ht : Γ ⊢[PRAAx] le (succ zero) t) :
    Γ ⊢[PRAAx] coef p (succ zero) t ≐ zero :=
  coef_high_zero (le_trans le_one_two hp2) (lt_congr (.eqRefl _) (Common.pw_one p).eqSymm hp2) ht

/-- `1 · a = a`. -/
theorem pmul_one_left (p N a : PTm k) (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a (pw p N)) :
    Γ ⊢[PRAAx] pmul p N (succ zero) a ≐ a := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  refine word_ext hp (pmul_lt _ _ _ _ hp) ha ?_
  simp only [shf_pmul, shift_succ'', shf_zero]
  let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hp2s : Δ ⊢[PRAAx] le (num 2) (Syn.shift p) := (shift_two_le hp2).wk
  have hps := le_trans le_one_two hp2s
  exact (pmul_coef _ _ _ _ hps Prf.hyp0).eqTrans
    ((congrAp2 remF ((conv_const_left hps hp2s).eqTrans (one_mul _)) (.eqRefl _)).eqTrans
      (rem_rem' _ (Common.pos_of_one_le hps)))

/-! ## Monic words -/

theorem full_lt {p e D : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p e)) :
    Γ ⊢[PRAAx] lt (fullWord p e D) (pw p (succ e)) :=
  Foundations.RuntimeWordAppend.append_bound p e D (succ zero) hD (hp2 : Γ ⊢[PRAAx] lt (succ zero) p)

/-- A monic word fits a wider coefficient window. -/
theorem full_lt_width {p d D N : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hN : Γ ⊢[PRAAx] lt d N) :
    Γ ⊢[PRAAx] lt (fullWord p d D) (pw p N) :=
  lt_of_lt_of_le (full_lt hp2 hD) (pw_le_pw_exp (le_trans le_one_two hp2) hN)

/-- The lower word of a monic: `fullWord p d D rem p^{d'} = D` for `d = d'`, `D < p^d`. -/
theorem low_of_full {p d d' D : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hD : Γ ⊢[PRAAx] lt D (pw p d))
    (hdd : Γ ⊢[PRAAx] d ≐ d') : Γ ⊢[PRAAx] rem (fullWord p d D) (pw p d') ≐ D := by
  have hP := Common.pos_of_one_le (pw_one_le hp d')
  have hw : Γ ⊢[PRAAx] pw p d ≐ pw p d' := congrAp2 powF hdd (.eqRefl p)
  have e : Γ ⊢[PRAAx] fullWord p d D ≐ D + pw p d' * succ zero :=
    show Γ ⊢[PRAAx] D + succ zero * pw p d ≐ D + pw p d' * succ zero from
      congrAdd (.eqRefl _) ((mul_comm _ _).eqTrans (congrMul hw (.eqRefl _)))
  exact (congrAp2 remF e (.eqRefl _)).eqTrans ((rem_add_mul' hP).eqTrans
    (Prf.andE₂ (Division.div_mod_of_lt hP (lt_congr (.eqRefl _) hw hD))))

/-- A monic word reconstructed at degree zero is the unit word. -/
theorem fullWord_rem_at_zero_degree {p d Y : PTm k} (hd : Γ ⊢[PRAAx] d ≐ zero) :
    Γ ⊢[PRAAx] fullWord p d (rem Y (pw p d)) ≐ succ zero := by
  have hp0 := (congrAp2 powF hd (.eqRefl p)).eqTrans (pw_zero p)
  exact (congrAdd ((congrAp2 remF (.eqRefl Y) hp0).eqTrans (rem_one _))
    ((one_mul _).eqTrans hp0)).eqTrans (zero_add _)

/-- A nonzero word has a nonzero coefficient below its length. -/
theorem ne_zero_gap {p X w : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hX : Γ ⊢[PRAAx] lt X (pw p w))
    (hne : Γ ⊢[PRAAx] neg (X ≐ zero)) : Γ ⊢[PRAAx] lt (topGap p X w) w :=
  .orE (lt_or_le (topGap p X w) w) Prf.hyp0 (.botE _ (.impE hne.wk (word_zero_of_gap hp.wk hX.wk Prf.hyp0)))

/-- A word below `p^{s+1}` with top coefficient `1` at `s` is the monic `fullWord p s (X rem p^s)`. -/
theorem monic_of_top {p X s : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hX : Γ ⊢[PRAAx] lt X (pw p (succ s)))
    (ht : Γ ⊢[PRAAx] coef p X s ≐ succ zero) : Γ ⊢[PRAAx] X ≐ fullWord p s (rem X (pw p s)) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hPs := Common.pos_of_one_le (pw_one_le hp s)
  have d := Prf.andE₁ (div_mod_at (x := X) hPs)
  have hq : Γ ⊢[PRAAx] lt (quo X (pw p s)) p :=
    Division.quo_lt_of_lt_mul hPs (lt_congr (.eqRefl _) (pw_succ p s) hX)
  have hq1 : Γ ⊢[PRAAx] quo X (pw p s) ≐ succ zero :=
    (Prf.andE₂ (Division.div_mod_of_lt (Common.pos_of_one_le hp) hq)).eqSymm.eqTrans ht
  show Γ ⊢[PRAAx] X ≐ rem X (pw p s) + succ zero * pw p s
  ipra_lc natEq d + 𝔞 (pw p s) * natEq hq1

theorem rem_pw_lt {p X s : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) : Γ ⊢[PRAAx] lt (rem X (pw p s)) (pw p s) :=
  Prf.andE₂ (div_mod_at (x := X) (Common.pos_of_one_le (pw_one_le hp s)))

/-! ## The inverse of a leading coefficient -/

theorem inv_unit {p c : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hpr : Γ ⊢[PRAAx] Primes.prime p)
    (hc0 : Γ ⊢[PRAAx] neg (c ≐ zero)) (hcp : Γ ⊢[PRAAx] lt c p) :
    Γ ⊢[PRAAx] rem (c * PowerResidue.inv c p) p ≐ succ zero := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hP := Common.pos_of_one_le hp
  have hcs : Γ ⊢[PRAAx] c ≐ succ (pred c) :=
    .orE (zero_or_succ c) (.botE _ (.impE hc0.wk Prf.hyp0)) Prf.hyp0
  have hna : Γ ⊢[PRAAx] neg (dvd p c) :=
    .impI (le_lt_absurd _ (le_congr hP.wk.eqSymm (.eqRefl _) (dvd_le (dvd_congr_left hP.wk Prf.hyp0) hcs.wk)) hcp.wk)
  have hg : Γ ⊢[PRAAx] gcd c p ≐ one :=
    DiophantineNumberTheory.Coprime.gcd_comm_one hcs (gcd_prime hpr hna)
  have h1p : Γ ⊢[PRAAx] lt (succ zero) p := hp2
  exact (PowerResidue.inv_spec hp2 hg).eqTrans (Prf.andE₂ (Division.div_mod_of_lt hP h1p))

/-! ## Normalizing a nonzero residue -/

/-- The degree of `α`, read below `p^e`. -/
abbrev sdeg (p e α : PTm k) : PTm k := wdeg p α e
/-- The inverse of the leading coefficient of `α`. -/
abbrev scl (p e α : PTm k) : PTm k := PowerResidue.inv (coef p α (sdeg p e α)) p
/-- `α` scaled to leading coefficient `1`. -/
abbrev nrm (p N e α : PTm k) : PTm k := psmul p N (scl p e α) α

section
variable {p N e α : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hpr : Γ ⊢[PRAAx] Primes.prime p)
  (heN : Γ ⊢[PRAAx] le e N) (hα : Γ ⊢[PRAAx] lt α (pw p e)) (hne : Γ ⊢[PRAAx] neg (α ≐ zero))
include hp2 hpr heN hα hne

theorem sdeg_lt : Γ ⊢[PRAAx] lt (sdeg p e α) e :=
  deg_lt (ne_zero_gap (le_trans le_one_two hp2) hα hne)

theorem nrm_top : Γ ⊢[PRAAx] coef p (nrm p N e α) (sdeg p e α) ≐ succ zero := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hg := ne_zero_gap hp hα hne
  have hsN : Γ ⊢[PRAAx] lt (sdeg p e α) N := lt_of_lt_of_le (deg_lt hg) heN
  have hu := inv_unit hp2 hpr (deg_top hg) (rem_lt _ p hp)
  exact (psmul_coef _ _ _ _ hp hsN).eqTrans ((congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans hu)

theorem nrm_lt : Γ ⊢[PRAAx] lt (nrm p N e α) (pw p (succ (sdeg p e α))) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hg := ne_zero_gap hp hα hne
  have hs := deg_lt hg
  refine psmul_low hp (lt_of_high hp hα hs ?_) (le_trans hs heN)
  let Δ : List (Fm PTm (k + 1)) :=
    le (Syn.shift (succ (sdeg p e α))) (var 0) :: lt (var 0) (Syn.shift e) :: Γ.map Fm.shift
  have hgs := Order.shift_lt hg
  rw [shf_topGap] at hgs
  have hj : Δ ⊢[PRAAx] le (Syn.shift (succ (sdeg p e α))) (var 0) := Prf.hyp0
  rw [shift_succ'', shf_wdeg p α e] at hj
  exact deg_above_wdeg hgs.wk.wk hj Prf.hyp1

/-- The scaled residue is the monic `fullWord p s Dd`. -/
theorem nrm_full :
    Γ ⊢[PRAAx] nrm p N e α ≐ fullWord p (sdeg p e α) (rem (nrm p N e α) (pw p (sdeg p e α))) :=
  monic_of_top hp2 (nrm_lt hp2 hpr heN hα hne) (nrm_top hp2 hpr heN hα hne)

end

/-! ## The residues of multipliers -/

/-- `A(n) = (n · G) rem H` at width `N`. -/
abbrev resA (p N e Dh g Dg n : PTm k) : PTm k := rmod p N e Dh (pmul p N n (fullWord p g Dg))

/-- Scaling the multiplier scales the residue. -/
theorem res_scale {p N e Dh g Dg : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hDh : Γ ⊢[PRAAx] lt Dh (pw p e))
    (heN : Γ ⊢[PRAAx] le e N) (c n : PTm k) :
    Γ ⊢[PRAAx] resA p N e Dh g Dg (psmul p N c n) ≐ psmul p N c (resA p N e Dh g Dg n) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  refine (rmod_congr_arg (pmul_psmul_left _ _ hp _ _ _)).eqTrans ?_
  exact red_smul hp2 hDh heN c (pmul_lt _ _ _ _ hp)

/-- `rmod H = 0`: `H = 1 · H`. -/
theorem red_self {p N e Dh : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hDh : Γ ⊢[PRAAx] lt Dh (pw p e))
    (he1N : Γ ⊢[PRAAx] lt e N) : Γ ⊢[PRAAx] rmod p N e Dh (fullWord p e Dh) ≐ zero := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have heN : Γ ⊢[PRAAx] le e N := le_of_lt he1N
  have hHN := full_lt_width hp2 hDh he1N
  have h1 : Γ ⊢[PRAAx] lt (succ zero) (pw p (monus N e)) :=
    lt_of_lt_of_le (hp2 : Γ ⊢[PRAAx] lt (succ zero) p) (le_base_pw (Common.one_le_monus_of_lt e N he1N))
  exact (rmod_congr_arg (pmul_one_left p N _ hp2 hHN).eqSymm).eqTrans (red_mul_zero hp2 hDh heN h1)

/-- The search width holds both the intermediate product and the second factor. -/
theorem inverse_width_bounds {e g N : PTm k} (hN : Γ ⊢[PRAAx] le (e + succ e + succ g) N) :
    (Γ ⊢[PRAAx] le (e + succ e) N) ∧ (Γ ⊢[PRAAx] le (e + succ g) N) :=
  ⟨le_trans (le_add_right _ _) hN,
    le_trans (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (e + succ g) (succ e))) hN⟩

/-! ## One descent step -/

section
variable {p N e Dh g Dg n : PTm k}

/-- The scaled multiplier `m = c · n`. -/
abbrev mulM (p N e Dh g Dg n : PTm k) : PTm k := psmul p N (scl p e (resA p N e Dh g Dg n)) n
/-- The monic `D = c · A(n)`, its degree and its lower word. -/
abbrev monD (p N e Dh g Dg n : PTm k) : PTm k := nrm p N e (resA p N e Dh g Dg n)
abbrev degD (p N e Dh g Dg n : PTm k) : PTm k := sdeg p e (resA p N e Dh g Dg n)
abbrev lowD (p N e Dh g Dg n : PTm k) : PTm k :=
  rem (monD p N e Dh g Dg n) (pw p (degD p N e Dh g Dg n))
/-- The remainder `S` and quotient `Q'` of `H` by `D`. -/
abbrev remS (p N e Dh g Dg n : PTm k) : PTm k :=
  rmod p N (degD p N e Dh g Dg n) (lowD p N e Dh g Dg n) (fullWord p e Dh)
abbrev quoS (p N e Dh g Dg n : PTm k) : PTm k :=
  qmod p N (degD p N e Dh g Dg n) (lowD p N e Dh g Dg n) (fullWord p e Dh)
/-- The next multiplier `n' = (−Q' · m) rem H`. -/
abbrev nextN (p N e Dh g Dg n : PTm k) : PTm k :=
  rmod p N e Dh (pneg p N (pmul p N (quoS p N e Dh g Dg n) (mulM p N e Dh g Dg n)))

variable (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hpr : Γ ⊢[PRAAx] Primes.prime p)
  (hDh : Γ ⊢[PRAAx] lt Dh (pw p e)) (hDg : Γ ⊢[PRAAx] lt Dg (pw p g))
  (hN : Γ ⊢[PRAAx] le (e + succ e + succ g) N)
  (hn : Γ ⊢[PRAAx] lt n (pw p e)) (hne : Γ ⊢[PRAAx] neg (resA p N e Dh g Dg n ≐ zero))
include hp2 hpr hDh hDg hN hn hne

theorem step_bounds :
    (Γ ⊢[PRAAx] le e N) ∧ (Γ ⊢[PRAAx] lt e N) ∧ (Γ ⊢[PRAAx] le (succ zero) p) ∧
      (Γ ⊢[PRAAx] lt (resA p N e Dh g Dg n) (pw p e)) ∧ (Γ ⊢[PRAAx] lt (degD p N e Dh g Dg n) e) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hN1 := (inverse_width_bounds hN).1
  have heN : Γ ⊢[PRAAx] le e N := le_trans (le_add_right _ _) hN1
  have he1N : Γ ⊢[PRAAx] lt e N := le_trans (le_add_left (succ e) e) hN1
  have hα := rmod_lt hp2 hDh heN _ (pmul_lt p N n (fullWord p g Dg) hp)
  exact ⟨heN, he1N, hp, hα, sdeg_lt hp2 hpr heN hα hne⟩

/-- `A(c · n) = D`. -/
theorem res_mulM : Γ ⊢[PRAAx] resA p N e Dh g Dg (mulM p N e Dh g Dg n) ≐ monD p N e Dh g Dg n :=
  res_scale hp2 hDh (step_bounds hp2 hpr hDh hDg hN hn hne).1 _ n

theorem mulM_lt : Γ ⊢[PRAAx] lt (mulM p N e Dh g Dg n) (pw p e) := by
  obtain ⟨heN, _, hp, _, _⟩ := step_bounds hp2 hpr hDh hDg hN hn hne
  exact psmul_low hp hn heN

theorem monD_full : Γ ⊢[PRAAx] monD p N e Dh g Dg n ≐
    fullWord p (degD p N e Dh g Dg n) (lowD p N e Dh g Dg n) := by
  obtain ⟨heN, _, _, hα, _⟩ := step_bounds hp2 hpr hDh hDg hN hn hne
  exact nrm_full hp2 hpr heN hα hne

theorem lowD_lt : Γ ⊢[PRAAx] lt (lowD p N e Dh g Dg n) (pw p (degD p N e Dh g Dg n)) :=
  rem_pw_lt (step_bounds hp2 hpr hDh hDg hN hn hne).2.2.1

/-- `H = S + Q' · D` at width `N`. -/
theorem split_H : Γ ⊢[PRAAx] padd p N (remS p N e Dh g Dg n)
    (pmul p N (quoS p N e Dh g Dg n) (monD p N e Dh g Dg n)) ≐ fullWord p e Dh := by
  obtain ⟨heN, he1N, _, _, hs⟩ := step_bounds hp2 hpr hDh hDg hN hn hne
  have hHN := full_lt_width hp2 hDh he1N
  have hsN : Γ ⊢[PRAAx] le (degD p N e Dh g Dg n) N := le_trans (le_of_lt hs) heN
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (four_congr mulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (monD_full hp2 hpr hDh hDg hN hn hne))).eqTrans ?_
  exact msplit hp2 (lowD_lt hp2 hpr hDh hDg hN hn hne) hsN _ hHN

theorem remS_lt : Γ ⊢[PRAAx] lt (remS p N e Dh g Dg n) (pw p (degD p N e Dh g Dg n)) := by
  obtain ⟨heN, he1N, _, _, hs⟩ := step_bounds hp2 hpr hDh hDg hN hn hne
  have hHN := full_lt_width hp2 hDh he1N
  exact rmod_lt hp2 (lowD_lt hp2 hpr hDh hDg hN hn hne) (le_trans (le_of_lt hs) heN) _ hHN

/-- `Q' < p^{e+1}`. -/
theorem quoS_lt : Γ ⊢[PRAAx] lt (quoS p N e Dh g Dg n) (pw p (succ e)) := by
  obtain ⟨heN, _, _, _, hs⟩ := step_bounds hp2 hpr hDh hDg hN hn hne
  have hN1 := (inverse_width_bounds hN).1
  have hsv : Γ ⊢[PRAAx] le (degD p N e Dh g Dg n + succ e) N :=
    le_trans (add_le_add_right (succ e) (le_of_lt hs)) hN1
  have hH := full_lt_width hp2 hDh (le_add_left (succ e) (degD p N e Dh g Dg n))
  exact qmod_small hp2 (lowD_lt hp2 hpr hDh hDg hN hn hne) (le_trans (le_of_lt hs) heN) hsv hH

theorem nextN_lt : Γ ⊢[PRAAx] lt (nextN p N e Dh g Dg n) (pw p e) := by
  obtain ⟨heN, _, hp, _, _⟩ := step_bounds hp2 hpr hDh hDg hN hn hne
  exact rmod_lt hp2 hDh heN _ (pneg_lt _ _ hp _)

/-- `S = −((Q' · D) rem H)`. -/
theorem remS_eq : Γ ⊢[PRAAx] remS p N e Dh g Dg n ≐
    pneg p N (rmod p N e Dh (pmul p N (quoS p N e Dh g Dg n) (monD p N e Dh g Dg n))) := by
  obtain ⟨heN, he1N, hp, _, hs⟩ := step_bounds hp2 hpr hDh hDg hN hn hne
  have hSs := remS_lt hp2 hpr hDh hDg hN hn hne
  have hSe : Γ ⊢[PRAAx] lt (remS p N e Dh g Dg n) (pw p e) := lt_of_lt_of_le hSs (pw_le_pw_exp hp (le_of_lt hs))
  have hSN : Γ ⊢[PRAAx] lt (remS p N e Dh g Dg n) (pw p N) := lt_of_lt_of_le hSe (pw_le_pw_exp hp heN)
  have hHN := full_lt_width hp2 hDh he1N
  -- `S = H − Q' D`.
  have hS : Γ ⊢[PRAAx] remS p N e Dh g Dg n ≐
      padd p N (fullWord p e Dh) (pneg p N (pmul p N (quoS p N e Dh g Dg n) (monD p N e Dh g Dg n))) :=
    sub_of_add hp hSN ((padd_comm _ _ hp _ _).eqTrans (split_H hp2 hpr hDh hDg hN hn hne))
  refine (rmod_low hp2 hDh heN hSe).eqSymm.eqTrans ?_
  refine (rmod_congr_arg hS).eqTrans ?_
  refine (red_add hp2 hDh heN hHN (pneg_lt _ _ hp _)).eqTrans ?_
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (red_self hp2 hDh he1N)
    (red_smul hp2 hDh heN _ (pmul_lt _ _ _ _ hp))).eqTrans ?_
  exact (padd_comm _ _ hp _ _).eqTrans (padd_zero_right _ _ hp (pneg_lt _ _ hp _))

/-- The next multiplier has residue `S`. -/
theorem res_next : Γ ⊢[PRAAx] resA p N e Dh g Dg (nextN p N e Dh g Dg n) ≐ remS p N e Dh g Dg n := by
  obtain ⟨heN, _, hp, _, _⟩ := step_bounds hp2 hpr hDh hDg hN hn hne
  have hm := mulM_lt hp2 hpr hDh hDg hN hn hne
  have hQ := quoS_lt hp2 hpr hDh hDg hN hn hne
  have hG := full_lt hp2 hDg
  have hN1 := (inverse_width_bounds hN).1
  -- `Q' · m < p^{e + (e+1)}`, and so is `W = −Q' · m`.
  have hQm : Γ ⊢[PRAAx] lt (pmul p N (quoS p N e Dh g Dg n) (mulM p N e Dh g Dg n)) (pw p (e + succ e)) :=
    lt_congr (.eqRefl _) (congrAp2 powF (add_comm _ _) (.eqRefl p))
      (pmul_low hp hQ hm (le_congr (add_comm _ _) (.eqRefl _) hN1))
  have hW := pneg_low (N := N) hp hQm hN1
  -- `m · G < p^{e + (g+1)}`.
  have hmGN := (inverse_width_bounds hN).2
  have hmG := pmul_low (N := N) hp hm hG hmGN
  have hN' : Γ ⊢[PRAAx] le (e + succ g + succ e) N := le_congr (by ipra_ring) (.eqRefl _) hN
  have hα := res_mulM hp2 hpr hDh hDg hN hn hne
  -- `A(n') = (W G) rem H = −((Q' (m G)) rem H) = −((Q' D) rem H)`.
  refine (red_mul hp2 hDh heN hW hG hN).eqSymm.eqTrans ?_
  refine (rmod_congr_arg ((pmul_psmul_left _ _ hp _ _ _).eqTrans
    (four_congr smulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (pmul_assoc _ _ _ _ _ hp)))).eqTrans ?_
  refine (red_smul hp2 hDh heN _ (pmul_lt _ _ _ _ hp)).eqTrans ?_
  refine .eqTrans ?_ (remS_eq hp2 hpr hDh hDg hN hn hne).eqSymm
  refine four_congr smulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
  refine (rmod_congr_arg (pmul_comm _ _ _ _ hp)).eqTrans ?_
  refine (red_mul hp2 hDh heN hmG hQ hN').eqTrans ?_
  exact rmod_congr_arg ((four_congr mulProg (.eqRefl _) (.eqRefl _) hα (.eqRefl _)).eqTrans
    (pmul_comm _ _ _ _ hp))

/-- At degree `0` the scaled multiplier has residue `1`. -/
theorem res_unit (hs0 : Γ ⊢[PRAAx] degD p N e Dh g Dg n ≐ zero) :
    Γ ⊢[PRAAx] resA p N e Dh g Dg (mulM p N e Dh g Dg n) ≐ succ zero := by
  exact (res_mulM hp2 hpr hDh hDg hN hn hne).eqTrans
    ((monD_full hp2 hpr hDh hDg hN hn hne).eqTrans (fullWord_rem_at_zero_degree hs0))

end

/-! ## Irreducibility excludes proper monic factors -/

theorem five_congr₁ (f : PR 5) {p e e' a d w : PTm k} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] app f (five p e a d w) ≐ app f (five p e' a d w) := by
  refine congrApp _ (fun i => ?_)
  rcases casesFive i with hi | hi | hi | hi | hi <;> subst i
  · exact .eqRefl _
  · exact h
  · exact .eqRefl _
  · exact .eqRefl _
  · exact .eqRefl _

/-- A monic product `Y · (Dd + X^e) = Wd + X^d` with `Y < p^w` and `w + e ≤ N` forces `e ≤ d`. -/
theorem deg_le_of_mul {p N e Dd Y w d Wd : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hDd : Γ ⊢[PRAAx] lt Dd (pw p e)) (hY : Γ ⊢[PRAAx] lt Y (pw p w)) (hwN : Γ ⊢[PRAAx] le (w + e) N)
    (hWd : Γ ⊢[PRAAx] lt Wd (pw p d))
    (hYF : Γ ⊢[PRAAx] pmul p N Y (fullWord p e Dd) ≐ fullWord p d Wd) :
    Γ ⊢[PRAAx] le e d := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  refine .orE (lt_or_le d e) ?_ Prf.hyp0
  refine .botE _ ?_
  let Δ : List (Fm PTm k) := lt d e :: Γ
  have hlt : Δ ⊢[PRAAx] lt (pmul p N Y (fullWord p e Dd)) (pw p e) :=
    lt_congr hYF.wk.eqSymm (.eqRefl _)
      (lt_of_lt_of_le (full_lt hp2.wk hWd.wk) (pw_le_pw_exp hp.wk Prf.hyp0))
  -- Then `Y = 0`, so `W̃ = 0`, against its top coefficient `1`.
  have hY0 := zero_of_mul_monic_lt hp2.wk hDd.wk hY.wk hwN.wk hlt
  have hW0 : Δ ⊢[PRAAx] fullWord p d Wd ≐ zero :=
    hYF.wk.eqSymm.eqTrans ((four_congr mulProg (.eqRefl _) (.eqRefl _) hY0 (.eqRefl _)).eqTrans
      (pmul_zero_left _ _ _ hp.wk))
  exact succ_ne_zero' _ ((full_top hp2.wk hWd.wk).eqSymm.eqTrans
    ((coef_congr (.eqRefl _) hW0 (.eqRefl _)).eqTrans (coef_zero_word hp.wk _)))

/-- A product `Y · F = W̃` with `F` monic of degree `s ≤ d`, `W̃ = fullWord p d W`, and `Y` short
enough: `Y` is the monic of degree `d − s`. -/
theorem cofactor_full {p N s Dd d W Y w : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hDd : Γ ⊢[PRAAx] lt Dd (pw p s)) (hW : Γ ⊢[PRAAx] lt W (pw p d)) (hsd : Γ ⊢[PRAAx] le s d)
    (hdN : Γ ⊢[PRAAx] lt d N) (hY : Γ ⊢[PRAAx] lt Y (pw p w)) (hwN : Γ ⊢[PRAAx] le (w + s) N)
    (hvw : Γ ⊢[PRAAx] le (succ (monus d s)) w)
    (hYF : Γ ⊢[PRAAx] pmul p N Y (fullWord p s Dd) ≐ fullWord p d W) :
    Γ ⊢[PRAAx] Y ≐ fullWord p (monus d s) (rem Y (pw p (monus d s))) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have e₁ := eq_add_of_le hsd
  have hds := (congrSucc e₁).eqTrans (add_succ _ _).eqSymm
  have hds' := (e₁.eqTrans (add_comm _ _)).eqSymm
  -- `Y < p^{(d − s) + 1}`.
  have hYs : Γ ⊢[PRAAx] lt Y (pw p (succ (monus d s))) := by
    refine lt_of_mul_monic hp2 hDd hY hvw hwN ?_
    exact lt_congr hYF.eqSymm (congrAp2 powF hds (.eqRefl p)) (full_lt hp2 hW)
  -- Its coefficient at `d − s` is the top coefficient of `W̃`.
  have hsN : Γ ⊢[PRAAx] lt (monus d s + s) N := lt_congr hds'.eqSymm (.eqRefl _) hdN
  have hz : Γ ⊢[PRAAx] Fm.all (lt (Syn.shift (monus d s)) (var 0) ⟶
      (lt (var 0) (Syn.shift N) ⟶ (coef (Syn.shift p) (Syn.shift Y) (var 0) ≐ zero))) := by
    have hYss := Order.shift_lt hYs
    rw [shf_pw, shift_succ''] at hYss
    have hps := Order.shift_one_le hp
    exact .allI (.impI (.impI (coef_high_zero hps.wk.wk hYss.wk.wk Prf.hyp1)))
  have htop : Γ ⊢[PRAAx] coef p Y (monus d s) ≐ succ zero := by
    have h₁ := pmul_monic_top hp2 hDd hsN hz
    have h₂ : Γ ⊢[PRAAx] coef p (pmul p N Y (fullWord p s Dd)) (monus d s + s) ≐ succ zero :=
      (coef_congr (.eqRefl _) hYF hds').eqTrans (full_top hp2 hW)
    exact h₁.eqSymm.eqTrans h₂
  exact monic_of_top hp2 hYs htop

/-- An accepted irreducible label `(d, W)` has no monic factor of degree `1 ≤ s < d`. -/
theorem no_proper_factor {p N s Dd d W b : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hirr : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p d W)))
    (hDd : Γ ⊢[PRAAx] lt Dd (pw p s)) (hb : Γ ⊢[PRAAx] lt b (pw p (monus d s)))
    (hW : Γ ⊢[PRAAx] lt W (pw p d)) (hs1 : Γ ⊢[PRAAx] le (succ zero) s) (hsd : Γ ⊢[PRAAx] lt s d)
    (hdN : Γ ⊢[PRAAx] lt d N)
    (hprod : Γ ⊢[PRAAx] pmul p N (fullWord p s Dd) (fullWord p (monus d s) b) ≐ fullWord p d W) :
    Γ ⊢[PRAAx] Fm.bot := by
  have h1 := divides_of_word hp2 hDd hb hW (le_of_lt hsd) hdN hprod
  have hs : Γ ⊢[PRAAx] s ≐ pred s + num 1 :=
    (Common.pos_of_one_le hs1).eqTrans (succ_eq_add_one' (.eqRefl _))
  -- `pred s < d − 1`.
  have hm : Γ ⊢[PRAAx] monus d (num 1) ≐ s + monus d (succ s) :=
    Common.monus_of_eq ((reverse_index_split hsd).eqTrans ((succ_eq_add_one _).eqTrans (add_comm _ _)))
  have ht : Γ ⊢[PRAAx] lt (pred s) (monus d (num 1)) :=
    le_congr (.eqRefl _) hm.eqSymm (le_trans (le_congr (Common.pos_of_one_le hs1) (.eqRefl _) (le_refl s))
      (le_add_right s _))
  have hb' : Γ ⊢[PRAAx] lt Dd (pw p (pred s + num 1)) := lt_congr (.eqRefl _) (congrAp2 powF hs (.eqRefl p)) hDd
  have h0 := irred_no_div hirr ht hb'
  exact succ_ne_zero' _ (h1.eqSymm.eqTrans ((five_congr₁ _ hs).eqTrans h0))

private theorem monic_factor_eq_at_width {p N s Dd d W Y w : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hirr : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p d W)))
    (hDd : Γ ⊢[PRAAx] lt Dd (pw p s)) (hW : Γ ⊢[PRAAx] lt W (pw p d))
    (hs1 : Γ ⊢[PRAAx] le (succ zero) s) (hdN : Γ ⊢[PRAAx] lt d N)
    (hY : Γ ⊢[PRAAx] lt Y (pw p w)) (hwN : Γ ⊢[PRAAx] le (w + s) N)
    (hroom : (Γ ⊢[PRAAx] le s d) → (Γ ⊢[PRAAx] lt (monus d s) w))
    (hprod : Γ ⊢[PRAAx] pmul p N Y (fullWord p s Dd) ≐ fullWord p d W) :
    Γ ⊢[PRAAx] (s ≐ d) ⋏ (Dd ≐ W) := by
  have hp := le_trans le_one_two hp2
  have hsd := deg_le_of_mul hp2 hDd hY hwN hW hprod
  have hQ := cofactor_full hp2 hDd hW hsd hdN hY hwN
    (hroom hsd) hprod
  refine .orE (lt_or_eq_of_le hsd) ?_ ?_
  · have hlt : (lt s d :: Γ) ⊢[PRAAx] lt s d := Prf.hyp0
    have hF := (four_congr mulProg (.eqRefl p) (.eqRefl N) (.eqRefl (fullWord p s Dd))
      (hQ.wk (ψ := lt s d)).eqSymm).eqTrans ((pmul_comm p N (fullWord p s Dd) Y hp.wk).eqTrans hprod.wk)
    exact .botE _ (no_proper_factor hp2.wk hirr.wk hDd.wk (rem_pw_lt hp.wk) hW.wk hs1.wk hlt hdN.wk hF)
  · have he : ((s ≐ d) :: Γ) ⊢[PRAAx] s ≐ d := Prf.hyp0
    have h1 := hQ.wk.eqTrans (fullWord_rem_at_zero_degree (monus_eq_zero_of_eq he))
    have hF := full_lt_width hp2.wk hDd.wk (lt_congr he.eqSymm (.eqRefl _) hdN.wk)
    have hw := hprod.wk.eqSymm.eqTrans ((four_congr mulProg (.eqRefl _) (.eqRefl _) h1 (.eqRefl _)).eqTrans
      (pmul_one_left _ _ _ hp2.wk hF))
    exact .andI he ((low_of_full hp.wk hDd.wk (.eqRefl s)).eqSymm.eqTrans
      ((congrAp2 remF hw.eqSymm (.eqRefl _)).eqTrans (low_of_full hp.wk hW.wk he.eqSymm)))

/-- A positive-degree monic factor of an accepted irreducible word is that word. -/
theorem monic_factor_eq_of_irred {p N s Dd d W Y : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hirr : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p d W)))
    (hDd : Γ ⊢[PRAAx] lt Dd (pw p s)) (hW : Γ ⊢[PRAAx] lt W (pw p d))
    (hs1 : Γ ⊢[PRAAx] le (succ zero) s) (hdN : Γ ⊢[PRAAx] lt d N)
    (hY : Γ ⊢[PRAAx] lt Y (pw p (succ d))) (hwN : Γ ⊢[PRAAx] le (succ d + s) N)
    (hprod : Γ ⊢[PRAAx] pmul p N Y (fullWord p s Dd) ≐ fullWord p d W) :
    Γ ⊢[PRAAx] (s ≐ d) ⋏ (Dd ≐ W) :=
  monic_factor_eq_at_width hp2 hirr hDd hW hs1 hdN hY hwN
    (fun _ => Order.succ_le_succ (Common.monus_le_self _ _)) hprod

/-- Read the product from a division identity with zero remainder. -/
theorem eq_of_padd_left_zero {p N R X Y : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (hx : Γ ⊢[PRAAx] lt X (pw p N)) (hz : Γ ⊢[PRAAx] R ≐ zero)
    (h : Γ ⊢[PRAAx] padd p N R X ≐ Y) : Γ ⊢[PRAAx] X ≐ Y :=
  (padd_zero_right _ _ hp hx).eqSymm.eqTrans ((padd_comm _ _ hp _ _).eqTrans
    ((four_congr addProg (.eqRefl _) (.eqRefl _) hz.eqSymm (.eqRefl _)).eqTrans h))

/-- At zero remainder, multiplying the quotient by the monic divisor recovers the dividend. -/
theorem qmod_mul_of_rmod_zero {p N d D A : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hdN : Γ ⊢[PRAAx] le d N) (hA : Γ ⊢[PRAAx] lt A (pw p N))
    (hr : Γ ⊢[PRAAx] rmod p N d D A ≐ zero) :
    Γ ⊢[PRAAx] pmul p N (qmod p N d D A) (fullWord p d D) ≐ A := by
  have hp := le_trans le_one_two hp2
  exact eq_of_padd_left_zero hp (pmul_lt _ _ _ _ hp) hr (msplit hp2 hD hdN A hA)

/-- Zero remainder modulo a positive-degree monic word forces it to be the irreducible dividend. -/
theorem monic_factor_eq_of_rmod_zero {p N s D d W : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hirr : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p d W)))
    (hD : Γ ⊢[PRAAx] lt D (pw p s)) (hW : Γ ⊢[PRAAx] lt W (pw p d))
    (hs1 : Γ ⊢[PRAAx] le (succ zero) s) (hsN : Γ ⊢[PRAAx] le s N) (hdN : Γ ⊢[PRAAx] lt d N)
    (hr : Γ ⊢[PRAAx] rmod p N s D (fullWord p d W) ≐ zero) : Γ ⊢[PRAAx] (s ≐ d) ⋏ (D ≐ W) := by
  have hwN := le_congr ((width_eq hsN).eqSymm.eqTrans (add_comm _ _)) (.eqRefl _) (le_refl N)
  exact monic_factor_eq_at_width hp2 hirr hD hW hs1 hdN (qmod_lt hp2 hD hsN _) hwN
    (fun hsd => cofactor_room hsd hdN) (qmod_mul_of_rmod_zero hp2 hD hsN (full_lt_width hp2 hW hdN) hr)

/-- A monic dividend with zero remainder factors as the monic quotient times the divisor. -/
theorem monic_quotient_mul_of_rmod_zero {p N s D d W : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hD : Γ ⊢[PRAAx] lt D (pw p s)) (hW : Γ ⊢[PRAAx] lt W (pw p d)) (hsd : Γ ⊢[PRAAx] le s d)
    (hdN : Γ ⊢[PRAAx] lt d N) (hr : Γ ⊢[PRAAx] rmod p N s D (fullWord p d W) ≐ zero) :
    Γ ⊢[PRAAx] pmul p N
      (fullWord p (monus d s) (rem (qmod p N s D (fullWord p d W)) (pw p (monus d s))))
      (fullWord p s D) ≐ fullWord p d W := by
  have hsN := le_trans hsd (le_of_lt hdN)
  have hQF := qmod_mul_of_rmod_zero hp2 hD hsN (full_lt_width hp2 hW hdN) hr
  have hwN := le_congr ((width_eq hsN).eqSymm.eqTrans (add_comm _ _)) (.eqRefl _) (le_refl N)
  have hQ := cofactor_full hp2 hD hW hsd hdN (qmod_lt hp2 hD hsN _) hwN (cofactor_room hsd hdN) hQF
  exact (four_congr mulProg (.eqRefl _) (.eqRefl _) hQ.eqSymm (.eqRefl _)).eqTrans hQF

section
variable {p N e Dh g Dg n : PTm k}
  (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hpr : Γ ⊢[PRAAx] Primes.prime p)
  (hDh : Γ ⊢[PRAAx] lt Dh (pw p e)) (hDg : Γ ⊢[PRAAx] lt Dg (pw p g))
  (hN : Γ ⊢[PRAAx] le (e + succ e + succ g) N)
  (hn : Γ ⊢[PRAAx] lt n (pw p e)) (hne : Γ ⊢[PRAAx] neg (resA p N e Dh g Dg n ≐ zero))
  (hirr : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p e Dh)))
include hp2 hpr hDh hDg hN hn hne hirr

/-- At degree `s ≥ 1` the remainder `S` is nonzero. -/
theorem next_ne_zero (hs1 : Γ ⊢[PRAAx] le (succ zero) (degD p N e Dh g Dg n)) :
    Γ ⊢[PRAAx] neg (remS p N e Dh g Dg n ≐ zero) := by
  refine .impI ?_
  obtain ⟨heN, he1N, _, _, hs⟩ := step_bounds hp2 hpr hDh hDg hN hn hne
  have hsN := le_trans (le_of_lt hs) heN
  have e := monic_factor_eq_of_rmod_zero hp2.wk hirr.wk (lowD_lt hp2 hpr hDh hDg hN hn hne).wk
    hDh.wk hs1.wk hsN.wk he1N.wk Prf.hyp0
  exact lt_irrefl _ _ (lt_congr (.eqRefl _) e.andE₁.eqSymm hs.wk)

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
