import IPRADerivations.AnalyticNumberTheory.GRH.ScanTransfer

/-!
# GRH in iPRA, step 44: residues modulo X + a, as evaluation at −a

For a prime `p` and `a < p` the monic linear word `X + a` (`linW`) has the residue map
`resL p N a F = F rem (X + a)` at the working width `N` (`GRH/ResidueMod.rmod` with `d = 1`).
Its values are constants below `p` (`res_lt`), and it is evaluation at the root `−a`
(`rootOf p a = (p − a) rem p`):

* `res_const`: constants are their own residues;
* `res_x`: `X = rootOf + 1 · (X + a)`, so `X` has residue `rootOf` (`rmod_eq_of_split`);
* `res_mul`: the residue is multiplicative, `res(X · Y) = (res X · res Y) rem p`, from
  `red_mul`, `red_smul` and two facts about constant words: a constant times a word is the
  scalar multiple (`pmul_const`, by `GRH/MonoConv.mono_conv` at `s = 0`), and constant words
  multiply and add as residues (`psmul_low_word`, `padd_low_word`);
* `xw_succ`, `res_pow`: `X · X^n = X^{n+1}` (`xw p n` is the word of `X^n`), and by
  quantifier-free induction `res(X^n) = rootOf^n rem p`;
* `res_cyclo`: `res(X^m − 1) = (rootOf^m + p − 1) rem p`, with the word of `X^m − 1` written as
  the sum `X^m + (p − 1)` without carry (`cyc_word`);
* the linear factor test (`res_of_divides`, `divides_of_res`): the packet's
  `divides(p, 1, a, d, w)` is `1` exactly when the monic `(d, w)` has residue `0` modulo `X + a`.
  The forward direction moves the packet's factorization to width `N`
  (`GRH/ScanTransfer.pmul_shrink`) and kills it (`red_mul_zero`); the converse reads the
  quotient off `msplit`, makes it monic of degree `d − 1` (`GRH/InverseStep.cofactor_full`) and
  applies `GRH/PacketDivides.divides_of_word`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## The words -/

/-- The word of `X^n`. -/
abbrev xw (p n : PTm k) : PTm k := fullWord p n zero
/-- The monic `X + a`, for `a < p`. -/
abbrev linW (p a : PTm k) : PTm k := fullWord p (succ zero) a
/-- The residue of `F` modulo `X + a`, at width `N`. -/
abbrev resL (p N a F : PTm k) : PTm k := rmod p N (succ zero) a F
/-- The residue class of `−a`, the root of `X + a`. -/
abbrev rootOf (p a : PTm k) : PTm k := rem (monus p a) p

section
variable {m : Nat} (σ : Fin k → PTm m)

theorem subst_xw (p n : PTm k) : Syn.subst σ (xw p n) = xw (Syn.subst σ p) (Syn.subst σ n) := by
  simp only [xw, subst_fullWord, ConciseIPRA.PTm.subst_zero]

theorem subst_linW (p a : PTm k) : Syn.subst σ (linW p a) = linW (Syn.subst σ p) (Syn.subst σ a) := by
  simp only [linW, subst_fullWord, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem subst_rootOf (p a : PTm k) :
    Syn.subst σ (rootOf p a) = rootOf (Syn.subst σ p) (Syn.subst σ a) := by
  simp only [rootOf, rem, subst_ap2, PTm.subst_monus]

theorem subst_resL (p N a F : PTm k) :
    Syn.subst σ (resL p N a F) = resL (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ a) (Syn.subst σ F) := by
  simp only [resL, subst_rmod, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

end

theorem shf_xw (p n : PTm k) : Syn.shift (xw p n) = xw (Syn.shift p) (Syn.shift n) := subst_xw _ p n
theorem shf_linW (p a : PTm k) : Syn.shift (linW p a) = linW (Syn.shift p) (Syn.shift a) := subst_linW _ p a
theorem shf_rootOf (p a : PTm k) : Syn.shift (rootOf p a) = rootOf (Syn.shift p) (Syn.shift a) :=
  subst_rootOf _ p a

/-! ## Constants -/

theorem pw_one_eq (p : PTm k) : Γ ⊢[PRAAx] pw p (succ zero) ≐ p := pw_one p

theorem lin_lt {p a : PTm k} (ha : Γ ⊢[PRAAx] lt a p) : Γ ⊢[PRAAx] lt a (pw p (succ zero)) :=
  lt_congr (.eqRefl _) (pw_one_eq p).eqSymm ha

/-- Residues modulo `X + a` are constants below `p`. -/
theorem res_lt {p N a F : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a p)
    (hN : Γ ⊢[PRAAx] le (succ zero) N) (hF : Γ ⊢[PRAAx] lt F (pw p N)) :
    Γ ⊢[PRAAx] lt (resL p N a F) p :=
  lt_congr (.eqRefl _) (pw_one_eq p) (rmod_lt hp2 (lin_lt ha) hN F hF)

/-- A constant has no coefficient from `1` on. -/
theorem coef_const {p y j : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hy : Γ ⊢[PRAAx] lt y p)
    (hj : Γ ⊢[PRAAx] le (succ zero) j) : Γ ⊢[PRAAx] coef p y j ≐ zero :=
  coef_high_zero hp (lin_lt hy) hj

/-- The coefficient `0` of a constant `y < p` is `y`. -/
theorem coef_const_zero {p y : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hy : Γ ⊢[PRAAx] lt y p) :
    Γ ⊢[PRAAx] coef p y zero ≐ y :=
  (coef_congr (.eqRefl _) ((Common.mul_one_right y).eqSymm.eqTrans (congrMul (.eqRefl y) (pw_zero p).eqSymm))
    (.eqRefl _)).eqTrans (mono_coef_at hp hy)

theorem rem_one_p {p : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) : Γ ⊢[PRAAx] rem (succ zero) p ≐ succ zero :=
  Prf.andE₂ (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans le_one_two hp2))
    (hp2 : Γ ⊢[PRAAx] lt (succ zero) p))

/-- `p − 1 < p`. -/
theorem pred_word_lt {p : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) : Γ ⊢[PRAAx] lt (monus p (succ zero)) p := by
  have e := eq_add_of_le hp
  have e' : Γ ⊢[PRAAx] p ≐ succ (monus p (succ zero)) := by ipra_lc natEq e
  exact le_congr (.eqRefl _) e'.eqSymm (le_refl _)

/-- A constant `c < p` times a word is the scalar multiple. -/
theorem pmul_const {p N c Y : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hc : Γ ⊢[PRAAx] lt c p) :
    Γ ⊢[PRAAx] pmul p N c Y ≐ psmul p N c Y := by
  have e : Γ ⊢[PRAAx] c ≐ c * pw p zero :=
    (Common.mul_one_right c).eqSymm.eqTrans (congrMul (.eqRefl c) (pw_zero p).eqSymm)
  have h2 : Γ ⊢[PRAAx] pmul p N (c * pw p zero) Y ≐ psmul p N c Y := by
    refine word_ext hp (pmul_lt _ _ _ _ hp) (psmul_lt _ _ _ _ hp) ?_
    have hsh : Syn.shift (c * pw p zero) = Syn.shift c * pw (Syn.shift p) (Syn.shift zero) := by
      simp only [Syn.shift, PTm.subst_mul, pw, subst_ap2]
    have e4 : Syn.shift (psmul p N c Y) = psmul (Syn.shift p) (Syn.shift N) (Syn.shift c) (Syn.shift Y) :=
      shift_four smulProg _ _ _ _
    rw [shf_pmul p N (c * pw p zero) Y, hsh, e4, shf_zero]
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have hps : Δ ⊢[PRAAx] le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk
    have hcs : Δ ⊢[PRAAx] lt (Syn.shift c) (Syn.shift p) := (Order.shift_lt hc).wk
    have hj : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
    have hm := mono_conv (D := Syn.shift Y) hps hcs (zero_le (var 0))
    exact (pmul_coef _ _ _ _ hps hj).eqTrans ((congrAp2 remF (hm.eqTrans (congrMul (.eqRefl _)
      (coef_congr (.eqRefl _) (.eqRefl _) (monus_zero _)))) (.eqRefl _)).eqTrans
      (psmul_coef _ _ _ _ hps hj).eqSymm)
  exact (four_congr mulProg (.eqRefl _) (.eqRefl _) e (.eqRefl _)).eqTrans h2

/-- Scalar multiples of a constant word `y < p` are constants. -/
theorem psmul_low_word {p N r y : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hy : Γ ⊢[PRAAx] lt y p)
    (hN : Γ ⊢[PRAAx] le (succ zero) N) : Γ ⊢[PRAAx] psmul p N r y ≐ rem (r * y) p := by
  refine word_ext hp (psmul_lt _ _ _ _ hp) (lt_of_lt_of_le (rem_lt _ p hp) (le_base_pw hN)) ?_
  have e4 : Syn.shift (psmul p N r y) = psmul (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift y) :=
    shift_four smulProg _ _ _ _
  have e2 : Syn.shift (r * y) = Syn.shift r * Syn.shift y := by simp only [Syn.shift, PTm.subst_mul]
  rw [e4, shf_rem (r * y) p, e2]
  let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hps : Δ ⊢[PRAAx] le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk
  have hys : Δ ⊢[PRAAx] lt (Syn.shift y) (Syn.shift p) := (Order.shift_lt hy).wk
  have hRs : Δ ⊢[PRAAx] lt (rem (Syn.shift r * Syn.shift y) (Syn.shift p)) (Syn.shift p) := rem_lt _ _ hps
  have hj : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  refine (psmul_coef _ _ _ _ hps hj).eqTrans ?_
  refine .orE (lt_or_le zero (var 0)) ?_ ?_
  · have hj1 : (lt zero (var 0) :: Δ) ⊢[PRAAx] le (succ zero) (var 0) := Prf.hyp0
    exact (congrAp2 remF ((congrMul (.eqRefl _) (coef_const hps.wk hys.wk hj1)).eqTrans (mul_zero _))
      (.eqRefl _)).eqTrans ((rem_zero_left hps.wk).eqTrans (coef_const hps.wk hRs.wk hj1).eqSymm)
  · have h0 : (le (var 0) zero :: Δ) ⊢[PRAAx] var 0 ≐ zero := le_antisymm Prf.hyp0 (zero_le _)
    exact (congrAp2 remF (congrMul (.eqRefl _) ((coef_congr (.eqRefl _) (.eqRefl _) h0).eqTrans
      (coef_const_zero hps.wk hys.wk))) (.eqRefl _)).eqTrans
      ((coef_const_zero hps.wk hRs.wk).eqSymm.eqTrans (coef_congr (.eqRefl _) (.eqRefl _) h0.eqSymm))

/-- Constant words `x, y < p` add as residues. -/
theorem padd_low_word {p N x y : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hx : Γ ⊢[PRAAx] lt x p)
    (hy : Γ ⊢[PRAAx] lt y p) (hN : Γ ⊢[PRAAx] le (succ zero) N) :
    Γ ⊢[PRAAx] padd p N x y ≐ rem (x + y) p := by
  refine word_ext hp (padd_lt _ _ _ _ hp) (lt_of_lt_of_le (rem_lt _ p hp) (le_base_pw hN)) ?_
  rw [shf_padd p N x y, shf_rem (x + y) p, shf_add x y]
  let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hps : Δ ⊢[PRAAx] le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk
  have hxs : Δ ⊢[PRAAx] lt (Syn.shift x) (Syn.shift p) := (Order.shift_lt hx).wk
  have hys : Δ ⊢[PRAAx] lt (Syn.shift y) (Syn.shift p) := (Order.shift_lt hy).wk
  have hRs : Δ ⊢[PRAAx] lt (rem (Syn.shift x + Syn.shift y) (Syn.shift p)) (Syn.shift p) := rem_lt _ _ hps
  have hj : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  refine (padd_coef _ _ _ _ hps hj).eqTrans ?_
  refine .orE (lt_or_le zero (var 0)) ?_ ?_
  · have hj1 : (lt zero (var 0) :: Δ) ⊢[PRAAx] le (succ zero) (var 0) := Prf.hyp0
    exact (congrAp2 remF ((congrAdd (coef_const hps.wk hxs.wk hj1) (coef_const hps.wk hys.wk hj1)).eqTrans
      (add_zero _)) (.eqRefl _)).eqTrans ((rem_zero_left hps.wk).eqTrans (coef_const hps.wk hRs.wk hj1).eqSymm)
  · have h0 : (le (var 0) zero :: Δ) ⊢[PRAAx] var 0 ≐ zero := le_antisymm Prf.hyp0 (zero_le _)
    exact (congrAp2 remF (congrAdd ((coef_congr (.eqRefl _) (.eqRefl _) h0).eqTrans (coef_const_zero hps.wk hxs.wk))
      ((coef_congr (.eqRefl _) (.eqRefl _) h0).eqTrans (coef_const_zero hps.wk hys.wk))) (.eqRefl _)).eqTrans
      ((coef_const_zero hps.wk hRs.wk).eqSymm.eqTrans (coef_congr (.eqRefl _) (.eqRefl _) h0.eqSymm))

/-! ## The residue map modulo `X + a` -/

/-- Constants are their own residues. -/
theorem res_const {p N a c : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a p)
    (hN : Γ ⊢[PRAAx] le (succ zero) N) (hc : Γ ⊢[PRAAx] lt c p) : Γ ⊢[PRAAx] resL p N a c ≐ c :=
  rmod_low hp2 (lin_lt ha) hN (lin_lt hc)

/-- The residue is multiplicative: `X < p^{1+u}`, `Y < p^v`, `1 + u + v ≤ N`. -/
theorem res_mul {p N a X Y u v : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a p)
    (hX : Γ ⊢[PRAAx] lt X (pw p (succ zero + u))) (hY : Γ ⊢[PRAAx] lt Y (pw p v))
    (huv : Γ ⊢[PRAAx] le (succ zero + u + v) N) :
    Γ ⊢[PRAAx] resL p N a (pmul p N X Y) ≐ rem (resL p N a X * resL p N a Y) p := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have ha1 := lin_lt ha
  have hdN : Γ ⊢[PRAAx] le (succ zero) N :=
    le_trans (le_trans (le_add_right (succ zero) u) (le_add_right (succ zero + u) v)) huv
  have hXN : Γ ⊢[PRAAx] lt X (pw p N) :=
    lt_of_lt_of_le hX (pw_le_pw_exp hp (le_trans (le_add_right (succ zero + u) v) huv))
  have hYN : Γ ⊢[PRAAx] lt Y (pw p N) :=
    lt_of_lt_of_le hY (pw_le_pw_exp hp (le_trans (le_add_left v (succ zero + u)) huv))
  -- `res(X Y) = res(res X · Y) = res(res X ⋅ Y) = res X ⋅ res Y`.
  refine (red_mul hp2 ha1 hdN hX hY huv).eqTrans ?_
  refine (remAt_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (pmul_const hp (res_lt hp2 ha hdN hXN)) (.eqRefl _)).eqTrans ?_
  refine (red_smul hp2 ha1 hdN _ hYN).eqTrans ?_
  exact psmul_low_word hp (res_lt hp2 ha hdN hYN) hdN

/-! ## The residue of `X` -/

/-- `(−a) + a ≡ 0`. -/
theorem root_add {p a : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (ha : Γ ⊢[PRAAx] lt a p) :
    Γ ⊢[PRAAx] rem (rootOf p a + a) p ≐ zero := by
  have hM := Common.pos_of_one_le hp
  have e₁ := eq_add_of_le (le_of_lt ha)
  have e : Γ ⊢[PRAAx] zero + p * succ zero ≐ monus p a + a := by ipra_lc natEq e₁
  exact (rem_add_congr hM (rem_rem' _ hM) (.eqRefl _)).eqTrans
    ((congrAp2 remF e.eqSymm (.eqRefl _)).eqTrans ((rem_add_mul' hM).eqTrans (rem_zero_left hp)))

/-- Coefficientwise, `rootOf + (X + a) = X`. -/
theorem root_lin_coef {p a j : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a p) :
    Γ ⊢[PRAAx] rem (coef p (rootOf p a) j + coef p (linW p a) j) p ≐ coef p (xw p (succ zero)) j := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hr : Γ ⊢[PRAAx] lt (rootOf p a) p := rem_lt _ p hp
  have ha1 : Γ ⊢[PRAAx] lt a (pw p (succ zero)) := lin_lt ha
  have hz1 : Γ ⊢[PRAAx] lt zero (pw p (succ zero)) := zero_lt_pw hp _
  refine .orE (lt_or_le zero j) ?_ ?_
  · -- `j ≥ 1`: the constant `rootOf` has no coefficient there.
    have hj1 : (lt zero j :: Γ) ⊢[PRAAx] le (succ zero) j := Prf.hyp0
    have hr0 : (lt zero j :: Γ) ⊢[PRAAx] coef p (rootOf p a) j ≐ zero := coef_const hp.wk hr.wk hj1
    refine .orE (lt_or_le (succ zero) j) ?_ ?_
    · -- `j ≥ 2`: all three coefficients vanish.
      have hj2 : (lt (succ zero) j :: lt zero j :: Γ) ⊢[PRAAx] lt (succ zero) j := Prf.hyp0
      have hl : (lt (succ zero) j :: lt zero j :: Γ) ⊢[PRAAx] coef p (linW p a) j ≐ zero :=
        full_above hp2.wk.wk ha1.wk.wk hj2
      have hx : (lt (succ zero) j :: lt zero j :: Γ) ⊢[PRAAx] coef p (xw p (succ zero)) j ≐ zero :=
        full_above hp2.wk.wk hz1.wk.wk hj2
      exact (congrAp2 remF ((congrAdd hr0.wk hl).eqTrans (add_zero _)) (.eqRefl _)).eqTrans
        ((rem_zero_left hp.wk.wk).eqTrans hx.eqSymm)
    · -- `j = 1`: the top coefficients `1`.
      have he : (le j (succ zero) :: lt zero j :: Γ) ⊢[PRAAx] j ≐ succ zero := le_antisymm Prf.hyp0 hj1.wk
      have hl : (le j (succ zero) :: lt zero j :: Γ) ⊢[PRAAx] coef p (linW p a) j ≐ succ zero :=
        (coef_congr (.eqRefl _) (.eqRefl _) he).eqTrans (full_top hp2.wk.wk ha1.wk.wk)
      have hx : (le j (succ zero) :: lt zero j :: Γ) ⊢[PRAAx] coef p (xw p (succ zero)) j ≐ succ zero :=
        (coef_congr (.eqRefl _) (.eqRefl _) he).eqTrans (full_top hp2.wk.wk hz1.wk.wk)
      exact (congrAp2 remF ((congrAdd hr0.wk hl).eqTrans (zero_add _)) (.eqRefl _)).eqTrans
        ((rem_one_p hp2.wk.wk).eqTrans hx.eqSymm)
  · -- `j = 0`: `rootOf + a ≡ 0`.
    have he : (le j zero :: Γ) ⊢[PRAAx] j ≐ zero := le_antisymm Prf.hyp0 (zero_le _)
    have h01 : (le j zero :: Γ) ⊢[PRAAx] lt zero (succ zero) := le_refl _
    have hr0 : (le j zero :: Γ) ⊢[PRAAx] coef p (rootOf p a) j ≐ rootOf p a :=
      (coef_congr (.eqRefl _) (.eqRefl _) he).eqTrans (coef_const_zero hp.wk hr.wk)
    have hl : (le j zero :: Γ) ⊢[PRAAx] coef p (linW p a) j ≐ a :=
      (coef_congr (.eqRefl _) (.eqRefl _) he).eqTrans ((full_coef_below hp.wk h01).eqTrans
        ((monic_coef hp.wk h01).eqTrans (coef_const_zero hp.wk ha.wk)))
    have hx : (le j zero :: Γ) ⊢[PRAAx] coef p (xw p (succ zero)) j ≐ zero :=
      (coef_congr (.eqRefl _) (.eqRefl _) he).eqTrans ((full_coef_below hp.wk h01).eqTrans
        ((monic_coef hp.wk h01).eqTrans (coef_zero_word hp.wk zero)))
    exact (congrAp2 remF (congrAdd hr0 hl) (.eqRefl _)).eqTrans ((root_add hp.wk ha.wk).eqTrans hx.eqSymm)

/-- `X` has residue `rootOf p a` modulo `X + a`. -/
theorem res_x {p N a : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a p)
    (hN : Γ ⊢[PRAAx] le (num 2) N) : Γ ⊢[PRAAx] resL p N a (xw p (succ zero)) ≐ rootOf p a := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hN1 : Γ ⊢[PRAAx] le (succ zero) N := le_trans le_one_two hN
  have ha1 := lin_lt ha
  have hXN : Γ ⊢[PRAAx] lt (xw p (succ zero)) (pw p N) :=
    lt_of_lt_of_le (full_lt hp2 (zero_lt_pw hp _)) (pw_le_pw_exp hp hN)
  have hLN : Γ ⊢[PRAAx] lt (linW p a) (pw p N) := lt_of_lt_of_le (full_lt hp2 ha1) (pw_le_pw_exp hp hN)
  have h1 : Γ ⊢[PRAAx] lt (succ zero) (pw p (monus N (succ zero))) :=
    lt_of_lt_of_le (hp2 : Γ ⊢[PRAAx] lt (succ zero) p) (le_base_pw (Common.one_le_monus_of_lt (succ zero) N hN))
  have hR : Γ ⊢[PRAAx] lt (rootOf p a) (pw p (succ zero)) := lin_lt (rem_lt _ p hp)
  -- `rootOf + (X + a) = X`, coefficientwise.
  have hsplit : Γ ⊢[PRAAx] padd p N (rootOf p a) (linW p a) ≐ xw p (succ zero) := by
    refine word_ext hp (padd_lt _ _ _ _ hp) hXN ?_
    simp only [shf_padd, shf_rootOf, shf_linW, shf_xw, shf_fullWord, shift_succ'', shf_zero]
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have hps : Δ ⊢[PRAAx] le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk
    have hp2s : Δ ⊢[PRAAx] le (num 2) (Syn.shift p) := (shift_two_le hp2).wk
    have has : Δ ⊢[PRAAx] lt (Syn.shift a) (Syn.shift p) := (Order.shift_lt ha).wk
    have hj : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
    exact (padd_coef _ _ _ _ hps hj).eqTrans (root_lin_coef (j := var 0) hp2s has)
  refine rmod_eq_of_split hp2 ha1 hN1 hXN h1 hR ?_
  exact (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (pmul_one_left p N _ hp2 hLN)).eqTrans hsplit

/-! ## Powers of `X` -/

/-- Below `s` the convolution with `c · p^s` vanishes. -/
theorem mono_conv_below {p c s D j : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] conv p (c * pw p s) D j ≐ zero := by
  refine sum_zero_of_bounded convB (pack4 p (c * pw p s) D j) (succ j) (.allI ?_)
  have hsh : Syn.shift (c * pw p s) = Syn.shift c * pw (Syn.shift p) (Syn.shift s) := by
    simp only [Syn.shift, PTm.subst_mul, pw, subst_ap2]
  simp only [pack4, shift_pairT, shift_succ'']
  rw [hsh]
  refine .impI ((conv_term _ _ _ _ _).eqTrans ?_)
  let Δ : List (Fm PTm (k + 1)) := lt (var 0) (succ (Syn.shift j)) :: Γ.map Fm.shift
  have hps : Δ ⊢[PRAAx] le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk
  have hi0 : Δ ⊢[PRAAx] lt (var 0) (succ (Syn.shift j)) := Prf.hyp0
  have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift s) :=
    lt_of_le_of_lt (Order.le_of_lt_succ hi0) (Order.shift_lt hj).wk
  exact (congrMul (mono_coef_below hps hi) (.eqRefl _)).eqTrans (zero_mul _)

theorem xw_coef_below {p n i : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] coef p (xw p n) i ≐ zero :=
  (full_coef_below hp hi).eqTrans ((monic_coef hp hi).eqTrans (coef_zero_word hp i))

/-- Coefficient `i` of `X^n` is coefficient `i + 1` of `X^{n+1}`. -/
theorem xw_coef_shift {p n i : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) :
    Γ ⊢[PRAAx] coef p (xw p n) i ≐ coef p (xw p (succ n)) (succ i) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hz : Γ ⊢[PRAAx] lt zero (pw p n) := zero_lt_pw hp n
  have hz' : Γ ⊢[PRAAx] lt zero (pw p (succ n)) := zero_lt_pw hp (succ n)
  refine .orE (lt_or_le i n) ?_ ?_
  · have hi : (lt i n :: Γ) ⊢[PRAAx] lt i n := Prf.hyp0
    have hi' : (lt i n :: Γ) ⊢[PRAAx] lt (succ i) (succ n) := Order.succ_le_succ hi
    exact (xw_coef_below hp.wk hi).eqTrans (xw_coef_below hp.wk hi').eqSymm
  · refine .orE (lt_or_le n i) ?_ ?_
    · have hi : (lt n i :: le n i :: Γ) ⊢[PRAAx] lt n i := Prf.hyp0
      have hi' : (lt n i :: le n i :: Γ) ⊢[PRAAx] lt (succ n) (succ i) := Order.succ_le_succ hi
      exact (full_above hp2.wk.wk hz.wk.wk hi).eqTrans (full_above hp2.wk.wk hz'.wk.wk hi').eqSymm
    · have he : (le i n :: le n i :: Γ) ⊢[PRAAx] i ≐ n := le_antisymm Prf.hyp0 Prf.hyp1
      exact ((coef_congr (.eqRefl _) (.eqRefl _) he).eqTrans (full_top hp2.wk.wk hz.wk.wk)).eqTrans
        ((coef_congr (.eqRefl _) (.eqRefl _) (congrSucc he)).eqTrans (full_top hp2.wk.wk hz'.wk.wk)).eqSymm

/-- Coefficientwise, `X · X^n = X^{n+1}`. -/
theorem xw_succ_coef {p N n j : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] coef p (pmul p N (xw p (succ zero)) (xw p n)) j ≐ coef p (xw p (succ n)) j := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hM := Common.pos_of_one_le hp
  have h1p : Γ ⊢[PRAAx] lt (succ zero) p := hp2
  have hx1 : Γ ⊢[PRAAx] xw p (succ zero) ≐ succ zero * pw p (succ zero) := zero_add _
  refine (coef_congr (.eqRefl _) (four_congr mulProg (.eqRefl _) (.eqRefl _) hx1 (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  refine (pmul_coef _ _ _ _ hp hj).eqTrans ?_
  refine .orE (lt_or_le zero j) ?_ ?_
  · -- `j ≥ 1`: the product shifts the coefficients of `X^n` up by one.
    let Δ : List (Fm PTm k) := lt zero j :: Γ
    have hj1 : Δ ⊢[PRAAx] le (succ zero) j := Prf.hyp0
    have e₁ := eq_add_of_le hj1
    have hjm : Δ ⊢[PRAAx] j ≐ succ (monus j (succ zero)) := by ipra_lc natEq e₁
    have hc := mono_conv (D := xw p n) hp.wk h1p.wk hj1
    have hs : Δ ⊢[PRAAx] coef p (xw p n) (monus j (succ zero)) ≐ coef p (xw p (succ n)) j :=
      (xw_coef_shift hp2.wk).eqTrans (coef_congr (.eqRefl _) (.eqRefl _) hjm.eqSymm)
    exact (congrAp2 remF (hc.eqTrans ((one_mul _).eqTrans hs)) (.eqRefl _)).eqTrans (rem_rem' _ hM.wk)
  · -- `j = 0`: no term reaches index `0`.
    let Δ : List (Fm PTm k) := le j zero :: Γ
    have hj0' : Δ ⊢[PRAAx] le j zero := Prf.hyp0
    have he : Δ ⊢[PRAAx] j ≐ zero := le_antisymm hj0' (zero_le _)
    have hj0 : Δ ⊢[PRAAx] lt j (succ zero) := Order.succ_le_succ hj0'
    have h0n : Δ ⊢[PRAAx] lt zero (succ n) := Order.succ_le_succ (zero_le n)
    exact (congrAp2 remF (mono_conv_below (c := succ zero) (D := xw p n) hp.wk hj0) (.eqRefl _)).eqTrans
      ((rem_zero_left hp.wk).eqTrans ((coef_congr (.eqRefl _) (.eqRefl _) he).eqTrans
        (xw_coef_below hp.wk h0n)).eqSymm)

/-- `X · X^n = X^{n+1}` at width `N ≥ n + 2`. -/
theorem xw_succ {p N n : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hN : Γ ⊢[PRAAx] le (succ (succ n)) N) :
    Γ ⊢[PRAAx] pmul p N (xw p (succ zero)) (xw p n) ≐ xw p (succ n) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  refine word_ext hp (pmul_lt _ _ _ _ hp)
    (lt_of_lt_of_le (full_lt hp2 (zero_lt_pw hp (succ n))) (pw_le_pw_exp hp hN)) ?_
  simp only [shf_pmul, shf_xw, shf_fullWord, shift_succ'', shf_zero]
  have hj : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  exact xw_succ_coef (shift_two_le hp2).wk hj

/-- One step of the induction for `res_pow`. -/
theorem res_pow_step {p N a t : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a p)
    (hN : Γ ⊢[PRAAx] le (succ (succ (succ t))) N)
    (ih : Γ ⊢[PRAAx] resL p N a (xw p t) ≐ rem (pw (rootOf p a) t) p) :
    Γ ⊢[PRAAx] resL p N a (xw p (succ t)) ≐ rem (pw (rootOf p a) (succ t)) p := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hM := Common.pos_of_one_le hp
  have hN2 : Γ ⊢[PRAAx] le (succ (succ zero)) N := by ipra_le sl hN + 𝔞 t + 1
  have hN2' : Γ ⊢[PRAAx] le (succ (succ t)) N := le_trans (le_succ_self _) hN
  have huv : Γ ⊢[PRAAx] le (succ zero + succ zero + succ t) N := by ipra_le sl hN
  have h2 : Γ ⊢[PRAAx] succ zero + succ zero ≐ succ (succ zero) := (add_succ _ _).eqTrans (congrSucc (add_zero _))
  have hX : Γ ⊢[PRAAx] lt (xw p (succ zero)) (pw p (succ zero + succ zero)) :=
    lt_congr (.eqRefl _) (congrAp2 powF h2 (.eqRefl p)).eqSymm (full_lt hp2 (zero_lt_pw hp (succ zero)))
  have hY : Γ ⊢[PRAAx] lt (xw p t) (pw p (succ t)) := full_lt hp2 (zero_lt_pw hp t)
  refine (remAt_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) (xw_succ hp2 hN2').eqSymm
    (.eqRefl _)).eqTrans ?_
  refine (res_mul hp2 ha hX hY huv).eqTrans ?_
  refine (congrAp2 remF (congrMul (res_x hp2 ha hN2) ih) (.eqRefl _)).eqTrans ?_
  refine (rem_mul_congr hM (.eqRefl _) (rem_rem' _ hM)).eqTrans ?_
  exact congrAp2 remF ((mul_comm _ _).eqTrans (pw_succ _ _).eqSymm) (.eqRefl _)

/-- `X^n` has residue `rootOf^n rem p`, at width `N ≥ n + 2`. -/
theorem res_pow {p N a n : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a p)
    (hN : Γ ⊢[PRAAx] le (succ (succ n)) N) :
    Γ ⊢[PRAAx] resL p N a (xw p n) ≐ rem (pw (rootOf p a) n) p := by
  have hN1 : Γ ⊢[PRAAx] le (succ zero) N := by ipra_le sl hN + 𝔞 n + 1
  let P : Fm PTm (k + 1) :=
    resL (Syn.shift p) (Syn.shift N) (Syn.shift a) (xw (Syn.shift p) (var 0)) ≐
      rem (pw (rootOf (Syn.shift p) (Syn.shift a)) (var 0)) (Syn.shift p)
  -- At `0`: `X^0 = 1`.
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, Fm.subst_eq, subst_resL, subst_xw, subst_rootOf, rem, pw, subst_ap2, PTm.subst_monus, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift]
    have hx0 : Γ ⊢[PRAAx] xw p zero ≐ succ zero :=
      (zero_add _).eqTrans ((congrMul (.eqRefl _) (pw_zero p)).eqTrans (Common.mul_one_right _))
    have h1p : Γ ⊢[PRAAx] lt (succ zero) p := hp2
    have hr : Γ ⊢[PRAAx] resL p N a (xw p zero) ≐ rem (pw (rootOf p a) zero) p :=
      (remAt_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) hx0 (.eqRefl _)).eqTrans
        ((res_const hp2 ha hN1 h1p).eqTrans ((rem_one_p hp2).eqSymm.eqTrans
          (congrAp2 remF (pw_zero _).eqSymm (.eqRefl _))))
    exact hr
  -- Each step multiplies by `X`.
  have step : P :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift n) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, Fm.subst_eq, subst_resL, subst_xw, subst_rootOf, rem, pw, subst_ap2, PTm.subst_monus,
      ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift n) :: P :: Γ.map Fm.shift
    have hp2s : Δ ⊢[PRAAx] le (num 2) (Syn.shift p) := (shift_two_le hp2).wk.wk
    have has : Δ ⊢[PRAAx] lt (Syn.shift a) (Syn.shift p) := (Order.shift_lt ha).wk.wk
    have hNs : Δ ⊢[PRAAx] le (succ (succ (succ (var 0)))) (Syn.shift N) := by
      have h := Order.shift_le hN
      simp only [shift_succ''] at h
      have hv : Δ ⊢[PRAAx] lt (var 0) (Syn.shift n) := Prf.hyp0
      have hNΔ : Δ ⊢[PRAAx] le (succ (succ (Syn.shift n))) (Syn.shift N) := h.wk.wk
      ipra_le sl hv + sl hNΔ
    have ih : Δ ⊢[PRAAx] P := Prf.hyp1
    exact res_pow_step hp2s has hNs ih
  have h := qfIndAtMost (P := P) (le_refl n) trivial base step
  simp only [P, Fm.subst_eq, subst_resL, subst_xw, subst_rootOf, rem, pw, subst_ap2, PTm.subst_monus, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h

/-! ## The residue of `X^m − 1` -/

/-- Coefficientwise, `D + X^m = X^m + D` without carry, for a constant `D < p` and `m ≥ 1`. -/
theorem cyc_coef {p m D j : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hm : Γ ⊢[PRAAx] le (succ zero) m)
    (hD : Γ ⊢[PRAAx] lt D p) :
    Γ ⊢[PRAAx] coef p (fullWord p m D) j ≐ rem (coef p (xw p m) j + coef p D j) p := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hM := Common.pos_of_one_le hp
  have hDm : Γ ⊢[PRAAx] lt D (pw p m) := lt_of_lt_of_le hD (le_base_pw hm)
  have hz : Γ ⊢[PRAAx] lt zero (pw p m) := zero_lt_pw hp m
  refine .orE (lt_or_le zero j) ?_ ?_
  · -- `j ≥ 1`: `D` contributes nothing, and the two monic words agree.
    let Δ : List (Fm PTm k) := lt zero j :: Γ
    have hj1 : Δ ⊢[PRAAx] le (succ zero) j := Prf.hyp0
    have hD0 : Δ ⊢[PRAAx] coef p D j ≐ zero := coef_const hp.wk hD.wk hj1
    have hR : Δ ⊢[PRAAx] rem (coef p (xw p m) j + coef p D j) p ≐ coef p (xw p m) j :=
      (congrAp2 remF ((congrAdd (.eqRefl _) hD0).eqTrans (add_zero _)) (.eqRefl _)).eqTrans (rem_rem' _ hM.wk)
    refine .eqTrans ?_ hR.eqSymm
    refine .orE (lt_or_le j m) ?_ ?_
    · have hjm : (lt j m :: Δ) ⊢[PRAAx] lt j m := Prf.hyp0
      exact ((full_coef_below hp.wk.wk hjm).eqTrans ((monic_coef hp.wk.wk hjm).eqTrans hD0.wk)).eqTrans
        (xw_coef_below hp.wk.wk hjm).eqSymm
    · refine .orE (lt_or_le m j) ?_ ?_
      · have hmj : (lt m j :: le m j :: Δ) ⊢[PRAAx] lt m j := Prf.hyp0
        exact (full_above hp2.wk.wk.wk hDm.wk.wk.wk hmj).eqTrans (full_above hp2.wk.wk.wk hz.wk.wk.wk hmj).eqSymm
      · have he : (le j m :: le m j :: Δ) ⊢[PRAAx] j ≐ m := le_antisymm Prf.hyp0 Prf.hyp1
        exact ((coef_congr (.eqRefl _) (.eqRefl _) he).eqTrans (full_top hp2.wk.wk.wk hDm.wk.wk.wk)).eqTrans
          ((coef_congr (.eqRefl _) (.eqRefl _) he).eqTrans (full_top hp2.wk.wk.wk hz.wk.wk.wk)).eqSymm
  · -- `j = 0`: both sides are `D`.
    let Δ : List (Fm PTm k) := le j zero :: Γ
    have he : Δ ⊢[PRAAx] j ≐ zero := le_antisymm Prf.hyp0 (zero_le _)
    have hm0 : Δ ⊢[PRAAx] lt zero m := hm.wk
    have hL : Δ ⊢[PRAAx] coef p (fullWord p m D) j ≐ D :=
      (coef_congr (.eqRefl _) (.eqRefl _) he).eqTrans ((full_coef_below hp.wk hm0).eqTrans
        ((monic_coef hp.wk hm0).eqTrans (coef_const_zero hp.wk hD.wk)))
    have hX0 : Δ ⊢[PRAAx] coef p (xw p m) j ≐ zero :=
      (coef_congr (.eqRefl _) (.eqRefl _) he).eqTrans (xw_coef_below hp.wk hm0)
    have hDj : Δ ⊢[PRAAx] coef p D j ≐ D := (coef_congr (.eqRefl _) (.eqRefl _) he).eqTrans (coef_const_zero hp.wk hD.wk)
    exact hL.eqTrans ((Prf.andE₂ (Division.div_mod_of_lt hM.wk hD.wk)).eqSymm.eqTrans
      (congrAp2 remF ((zero_add _).eqSymm.eqTrans (congrAdd hX0.eqSymm hDj.eqSymm)) (.eqRefl _)))

/-- The word of `X^m − 1` is `X^m + (p − 1)`, for `m ≥ 1` and `m + 1 ≤ N`. -/
theorem cyc_word {p N m : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hm : Γ ⊢[PRAAx] le (succ zero) m)
    (hN : Γ ⊢[PRAAx] le (succ m) N) :
    Γ ⊢[PRAAx] fullWord p m (monus p (succ zero)) ≐ padd p N (xw p m) (monus p (succ zero)) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hc := pred_word_lt hp
  refine word_ext hp (lt_of_lt_of_le (full_lt hp2 (lt_of_lt_of_le hc (le_base_pw hm))) (pw_le_pw_exp hp hN))
    (padd_lt _ _ _ _ hp) ?_
  simp only [shf_fullWord, shf_padd, shf_xw, sh_monus, shift_succ'', shf_zero]
  let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hps : Δ ⊢[PRAAx] le (succ zero) (Syn.shift p) := (Order.shift_one_le hp).wk
  have hp2s : Δ ⊢[PRAAx] le (num 2) (Syn.shift p) := (shift_two_le hp2).wk
  have hms : Δ ⊢[PRAAx] le (succ zero) (Syn.shift m) := (Order.shift_one_le hm).wk
  have hj : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  exact (cyc_coef (j := var 0) hp2s hms (pred_word_lt hps)).eqTrans (padd_coef _ _ _ _ hps hj).eqSymm

/-- `X^m − 1` has residue `(rootOf^m + p − 1) rem p`, for `m ≥ 1` and `m + 2 ≤ N`. -/
theorem res_cyclo {p N a m : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a p)
    (hm : Γ ⊢[PRAAx] le (succ zero) m) (hN : Γ ⊢[PRAAx] le (succ (succ m)) N) :
    Γ ⊢[PRAAx] resL p N a (fullWord p m (monus p (succ zero))) ≐
      rem (pw (rootOf p a) m + monus p (succ zero)) p := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hM := Common.pos_of_one_le hp
  have ha1 := lin_lt ha
  have hSN : Γ ⊢[PRAAx] le (succ m) N := le_trans (le_succ_self _) hN
  have hN1 : Γ ⊢[PRAAx] le (succ zero) N := le_trans (Order.succ_le_succ (zero_le m)) hSN
  have hc := pred_word_lt hp
  have hXN : Γ ⊢[PRAAx] lt (xw p m) (pw p N) :=
    lt_of_lt_of_le (full_lt hp2 (zero_lt_pw hp m)) (pw_le_pw_exp hp hSN)
  have hcN : Γ ⊢[PRAAx] lt (monus p (succ zero)) (pw p N) := lt_of_lt_of_le hc (le_base_pw hN1)
  refine (remAt_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) (cyc_word hp2 hm hSN) (.eqRefl _)).eqTrans ?_
  refine (red_add hp2 ha1 hN1 hXN hcN).eqTrans ?_
  refine (four_congr addProg (.eqRefl _) (.eqRefl _) (res_pow hp2 ha hN) (res_const hp2 ha hN1 hc)).eqTrans ?_
  refine (padd_low_word hp (rem_lt _ p hp) hc hN1).eqTrans ?_
  exact rem_add_congr hM (rem_rem' _ hM) (.eqRefl _)

/-! ## The linear factor test -/

/-- `d + 1 ≤ (N − 1)` room for the cofactor of `X + a`. -/
theorem deg_room {d N : PTm k} (hd : Γ ⊢[PRAAx] le (succ zero) d) (hN : Γ ⊢[PRAAx] le (succ (succ d)) N) :
    Γ ⊢[PRAAx] le (succ (monus d (succ zero))) (monus N (succ zero)) := by
  have e₁ := eq_add_of_le hd
  have e₂ := eq_add_of_le hN
  have hm : Γ ⊢[PRAAx] monus N (succ zero) ≐ succ (monus d (succ zero)) + succ (monus N (succ (succ d))) :=
    Common.monus_of_eq (by ipra_lc natEq e₁ + natEq e₂)
  exact le_congr (.eqRefl _) hm.eqSymm (le_add_right _ _)

/-- `divides(p, 1, a, d, w) = 1` gives residue `0` modulo `X + a`. -/
theorem res_of_divides {p N a d w : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a p)
    (hw : Γ ⊢[PRAAx] lt w (pw p d)) (hN : Γ ⊢[PRAAx] le (succ (succ d)) N)
    (hdiv : Γ ⊢[PRAAx] app PacketPolynomial.divides (five p (succ zero) a d w) ≐ succ zero) :
    Γ ⊢[PRAAx] resL p N a (fullWord p d w) ≐ zero := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have ha1 := lin_lt ha
  have wL := word_of_divides hp2 ha1 hw hdiv
  have hd1 : Γ ⊢[PRAAx] le (succ zero) d := Prf.andE₁ wL
  have hQ : Γ ⊢[PRAAx] lt (quotWord (five p (succ zero) a d w)) (pw p (monus d (succ zero))) :=
    Prf.andE₁ (Prf.andE₂ wL)
  have hfac := Prf.andE₂ (Prf.andE₂ wL)
  have hdN : Γ ⊢[PRAAx] lt d N := le_trans (le_succ_self _) hN
  have hN1 : Γ ⊢[PRAAx] le (succ zero) N := le_trans hd1 (le_of_lt hdN)
  have hd : Γ ⊢[PRAAx] le (succ zero + monus d (succ zero)) d :=
    le_congr (.eqRefl _) (eq_add_of_le hd1).eqSymm (le_refl _)
  -- The factorization `(X + a) · Q = W̃`, moved to width `N`.
  have hLW : Γ ⊢[PRAAx] pmul p N (linW p a)
      (fullWord p (monus d (succ zero)) (quotWord (five p (succ zero) a d w))) ≐ fullWord p d w :=
    (pmul_shrink hp hdN (pmul_full_low hp2 ha1 hQ hd hdN)).eqTrans hfac
  have hZ : Γ ⊢[PRAAx] lt (fullWord p (monus d (succ zero)) (quotWord (five p (succ zero) a d w)))
      (pw p (monus N (succ zero))) :=
    lt_of_lt_of_le (full_lt hp2 hQ) (pw_le_pw_exp hp (deg_room hd1 hN))
  refine (remAt_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    ((pmul_comm _ _ _ _ hp).eqTrans hLW).eqSymm (.eqRefl _)).eqTrans ?_
  exact red_mul_zero hp2 ha1 hN1 hZ

/-- Residue `0` modulo `X + a` gives `divides(p, 1, a, d, w) = 1`, for `d ≥ 1`. -/
theorem divides_of_res {p N a d w : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a p)
    (hd1 : Γ ⊢[PRAAx] le (succ zero) d) (hw : Γ ⊢[PRAAx] lt w (pw p d))
    (hN : Γ ⊢[PRAAx] le (succ (succ d)) N)
    (hres : Γ ⊢[PRAAx] resL p N a (fullWord p d w) ≐ zero) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p (succ zero) a d w) ≐ succ zero := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have ha1 := lin_lt ha
  have hdN : Γ ⊢[PRAAx] lt d N := le_trans (le_succ_self _) hN
  have hN1 : Γ ⊢[PRAAx] le (succ zero) N := le_trans hd1 (le_of_lt hdN)
  have hA : Γ ⊢[PRAAx] lt (fullWord p d w) (pw p N) := lt_of_lt_of_le (full_lt hp2 hw) (pw_le_pw_exp hp hdN)
  -- `qmod · (X + a) = W̃`.
  have hQL : Γ ⊢[PRAAx] pmul p N (qmod p N (succ zero) a (fullWord p d w)) (linW p a) ≐ fullWord p d w :=
    (padd_zero_right _ _ hp (pmul_lt _ _ _ _ hp)).eqSymm.eqTrans ((padd_comm _ _ hp _ _).eqTrans
      ((four_congr addProg (.eqRefl _) (.eqRefl _) hres.eqSymm (.eqRefl _)).eqTrans (msplit hp2 ha1 hN1 _ hA)))
  -- The quotient is monic of degree `d − 1`.
  have hwN : Γ ⊢[PRAAx] le (monus N (succ zero) + succ zero) N :=
    le_congr (.eqRefl _) ((add_comm _ _).eqTrans (eq_add_of_le hN1).eqSymm) (le_refl _)
  have hQfull := cofactor_full hp2 ha1 hw hd1 hdN (qmod_lt hp2 ha1 hN1 (fullWord p d w)) hwN
    (deg_room hd1 hN) hQL
  exact divides_of_word hp2 ha1 (rem_pw_lt hp) hw hd1 hdN
    ((four_congr mulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) hQfull.eqSymm).eqTrans
      ((pmul_comm _ _ _ _ hp).eqTrans hQL))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
