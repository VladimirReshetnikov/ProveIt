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

theorem shf_rmod (p N d D A : PTm k) :
    Syn.shift (rmod p N d D A) =
      rmod (Syn.shift p) (Syn.shift N) (Syn.shift d) (Syn.shift D) (Syn.shift A) :=
  subst_rmod _ p N d D A

/-- `X^0 = 1`. -/
theorem xw_zero_eq (p : PTm k) : Γ ⊢[PRAAx] xw p zero ≐ succ zero :=
  (zero_add _).eqTrans ((congrMul (.eqRefl _) (pw_zero p)).eqTrans (Common.mul_one_right _))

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

theorem rem_one_p {p : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) : Γ ⊢[PRAAx] rem (succ zero) p ≐ succ zero :=
  Prf.andE₂ (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans le_one_two hp2))
    (hp2 : Γ ⊢[PRAAx] lt (succ zero) p))

/-- `p − 1 < p`. -/
theorem pred_word_lt {p : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) : Γ ⊢[PRAAx] lt (monus p (succ zero)) p :=
  Common.monus_succ_lt p zero hp

/-- Scalar multiples of a constant word `y < p` are constants. -/
theorem psmul_low_word {p N r y : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hy : Γ ⊢[PRAAx] lt y p)
    (hN : Γ ⊢[PRAAx] le (succ zero) N) : Γ ⊢[PRAAx] psmul p N r y ≐ rem (r * y) p := by
  have hY := lt_congr (.eqRefl _) (pw_one_eq p) (psmul_low (c := r) hp (lin_lt hy) hN)
  exact (coef_const_zero hp hY).eqSymm.eqTrans
    ((psmul_coef p N r y hp hN).eqTrans
      (congrAp2 remF (congrMul (.eqRefl _) (coef_const_zero hp hy)) (.eqRefl _)))

/-- Constant words `x, y < p` add as residues. -/
theorem padd_low_word {p N x y : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hx : Γ ⊢[PRAAx] lt x p)
    (hy : Γ ⊢[PRAAx] lt y p) (hN : Γ ⊢[PRAAx] le (succ zero) N) :
    Γ ⊢[PRAAx] padd p N x y ≐ rem (x + y) p := by
  have hXY := lt_congr (.eqRefl _) (pw_one_eq p) (padd_low hp (lin_lt hx) (lin_lt hy) hN)
  exact (coef_const_zero hp hXY).eqSymm.eqTrans
    ((padd_coef p N x y hp hN).eqTrans
      (congrAp2 remF (congrAdd (coef_const_zero hp hx) (coef_const_zero hp hy)) (.eqRefl _)))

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
  refine (rmod_congr_arg (pmul_const hp (res_lt hp2 ha hdN hXN))).eqTrans ?_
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

private theorem full_constant_zero {p m c : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (hm : Γ ⊢[PRAAx] le (succ zero) m) (hc : Γ ⊢[PRAAx] lt c p) :
    Γ ⊢[PRAAx] coef p (fullWord p m c) zero ≐ c :=
  (full_coef_below hp hm).eqTrans ((monic_coef hp hm).eqTrans (coef_const_zero hp hc))

private theorem full_constant_positive {p m c j : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hm : Γ ⊢[PRAAx] le (succ zero) m) (hc : Γ ⊢[PRAAx] lt c p) (hj : Γ ⊢[PRAAx] le (succ zero) j) :
    Γ ⊢[PRAAx] coef p (fullWord p m c) j ≐ coef p (xw p m) j := by
  have hp := le_trans le_one_two hp2
  have hcm := lt_of_lt_of_le hc (le_base_pw hm)
  have hz := zero_lt_pw hp m
  refine .orE (lt_or_le j m) ?_ ?_
  · have h : (lt j m :: Γ) ⊢[PRAAx] lt j m := Prf.hyp0
    exact ((full_coef_below hp.wk h).eqTrans ((monic_coef hp.wk h).eqTrans (coef_const hp.wk hc.wk hj.wk))).eqTrans
      ((full_coef_below hp.wk h).eqTrans ((monic_coef hp.wk h).eqTrans (coef_zero_word hp.wk j))).eqSymm
  · refine .orE (lt_or_eq_of_le (Prf.hyp0 : (le m j :: Γ) ⊢[PRAAx] le m j)) ?_ ?_
    · exact (full_above hp2.wk.wk hcm.wk.wk Prf.hyp0).eqTrans (full_above hp2.wk.wk hz.wk.wk Prf.hyp0).eqSymm
    · have h : ((m ≐ j) :: le m j :: Γ) ⊢[PRAAx] j ≐ m := Prf.hyp0.eqSymm
      exact ((coef_congr (.eqRefl _) (.eqRefl _) h).eqTrans (full_top hp2.wk.wk hcm.wk.wk)).eqTrans
        ((coef_congr (.eqRefl _) (.eqRefl _) h).eqTrans (full_top hp2.wk.wk hz.wk.wk)).eqSymm

private theorem full_add_constant_coef {p m a b j : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hm : Γ ⊢[PRAAx] le (succ zero) m) (ha : Γ ⊢[PRAAx] lt a p) (hb : Γ ⊢[PRAAx] lt b p) :
    Γ ⊢[PRAAx] coef p (fullWord p m (rem (b + a) p)) j ≐ rem (coef p b j + coef p (fullWord p m a) j) p := by
  have hp := le_trans le_one_two hp2
  have hr := rem_lt (b + a) p hp
  refine .orE (zero_or_succ j) ?_ ?_
  · have h : ((j ≐ zero) :: Γ) ⊢[PRAAx] j ≐ zero := Prf.hyp0
    have read := coef_congr (.eqRefl p) (.eqRefl b) h
    have left := (coef_congr (.eqRefl p) (.eqRefl (fullWord p m (rem (b + a) p))) h).eqTrans
      (full_constant_zero hp.wk hm.wk hr.wk)
    have right := (coef_congr (.eqRefl p) (.eqRefl (fullWord p m a)) h).eqTrans (full_constant_zero hp.wk hm.wk ha.wk)
    exact left.eqTrans (congrAp2 remF (congrAdd (read.eqTrans (coef_const_zero hp.wk hb.wk)) right) (.eqRefl p)).eqSymm
  · have hj : ((j ≐ succ (pred j)) :: Γ) ⊢[PRAAx] le (succ zero) j := Order.zero_lt_of_eq_succ Prf.hyp0
    have left := full_constant_positive hp2.wk hm.wk hr.wk hj
    have right := full_constant_positive hp2.wk hm.wk ha.wk hj
    have sum := (congrAdd (coef_const hp.wk hb.wk hj) right).eqTrans (zero_add _)
    exact left.eqTrans ((congrAp2 remF sum (.eqRefl _)).eqTrans (rem_rem' _ (Common.pos_of_one_le hp.wk))).eqSymm

/-- Coefficientwise, `rootOf + (X + a) = X`. -/
theorem root_lin_coef {p a j : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a p) :
    Γ ⊢[PRAAx] rem (coef p (rootOf p a) j + coef p (linW p a) j) p ≐ coef p (xw p (succ zero)) j := by
  have hp := le_trans le_one_two hp2
  refine (full_add_constant_coef hp2 (le_refl (succ zero)) ha (rem_lt _ p hp)).eqSymm.eqTrans ?_
  exact coef_congr (.eqRefl _) (congrAdd (root_add hp ha) (.eqRefl _)) (.eqRefl _)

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

theorem xw_coef_below {p n i : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] coef p (xw p n) i ≐ zero :=
  (full_coef_below hp hi).eqTrans ((monic_coef hp hi).eqTrans (coef_zero_word hp i))

private theorem xw_coef_eqb {p n i : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) :
    Γ ⊢[PRAAx] coef p (xw p n) i ≐ eqb i n :=
  (coef_congr (.eqRefl _) (zero_add _) (.eqRefl _)).eqTrans
    ((mono_coef_eqb (le_trans le_one_two hp2) hp2).eqTrans
      ((Common.mul_one_right _).eqTrans (congrMonus (.eqRefl _) (add_comm _ _))))

/-- Coefficient `i` of `X^n` is coefficient `i + 1` of `X^{n+1}`. -/
theorem xw_coef_shift {p n i : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) :
    Γ ⊢[PRAAx] coef p (xw p n) i ≐ coef p (xw p (succ n)) (succ i) := by
  have e : Γ ⊢[PRAAx] eqb (succ i) (succ n) ≐ eqb i n :=
    congrMonus (.eqRefl _) (congrAdd (succ_monus_succ _ _) (succ_monus_succ _ _))
  exact (xw_coef_eqb hp2).eqTrans (e.eqSymm.eqTrans (xw_coef_eqb hp2).eqSymm)

/-- Multiplication of monomials adds their exponents at every in-range coefficient. -/
theorem xw_mul_coef {p N s n j : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] coef p (pmul p N (xw p s) (xw p n)) j ≐ coef p (xw p (s + n)) j := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hM := Common.pos_of_one_le hp
  have X : Γ ⊢[PRAAx] xw p s ≐ succ zero * pw p s := zero_add _
  refine (coef_congr (.eqRefl _) (four_congr mulProg (.eqRefl _) (.eqRefl _) X (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  refine (pmul_coef _ _ _ _ hp hj).eqTrans (.orE (lt_or_le j s) ?_ ?_)
  · have hn : (lt j s :: Γ) ⊢[PRAAx] lt j (s + n) := lt_of_lt_of_le Prf.hyp0 (le_add_right s n)
    exact (congrAp2 remF (mono_conv_below hp.wk Prf.hyp0) (.eqRefl _)).eqTrans
      ((rem_zero_left hp.wk).eqTrans (xw_coef_below hp.wk hn).eqSymm)
  · let Δ : List (Fm PTm k) := le s j :: Γ
    have hs : Δ ⊢[PRAAx] le s j := Prf.hyp0
    have he : Δ ⊢[PRAAx] eqb (monus j s) n ≐ eqb j (s + n) :=
      AnalyticNumberTheory.GcdFiber.eqb_iff
        (.impI ((eq_add_of_le hs).wk.eqTrans (congrAdd (.eqRefl _) Prf.hyp0)))
        (.impI ((congrMonus Prf.hyp0 (.eqRefl _)).eqTrans (add_monus' n s)))
    have hc : Δ ⊢[PRAAx] coef p (xw p n) (monus j s) ≐ coef p (xw p (s + n)) j :=
      (xw_coef_eqb hp2.wk).eqTrans (he.eqTrans (xw_coef_eqb hp2.wk).eqSymm)
    have hconv := mono_conv (D := xw p n) hp.wk (hp2.wk : Δ ⊢[PRAAx] lt (succ zero) p) hs
    exact (congrAp2 remF (hconv.eqTrans ((one_mul _).eqTrans hc)) (.eqRefl _)).eqTrans (rem_rem' _ hM.wk)

private theorem xw_degree_congr {p a b : PTm k} (e : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] xw p a ≐ xw p b :=
  congrAdd (.eqRefl _) (congrMul (.eqRefl _) (congrAp2 powF e (.eqRefl _)))

/-- The word product of monomials at a width that fits the resulting degree. -/
theorem xw_mul_word {p N s n : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hN : Γ ⊢[PRAAx] le (succ (s + n)) N) :
    Γ ⊢[PRAAx] pmul p N (xw p s) (xw p n) ≐ xw p (s + n) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  refine word_ext hp (pmul_lt _ _ _ _ hp)
    (lt_of_lt_of_le (full_lt hp2 (zero_lt_pw hp (s + n))) (pw_le_pw_exp hp hN)) ?_
  simp only [shf_pmul, shf_xw, shf_add]
  exact xw_mul_coef (shift_two_le hp2).wk Prf.hyp0

/-- Coefficientwise, `X · X^n = X^{n+1}`. -/
theorem xw_succ_coef {p N n j : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] coef p (pmul p N (xw p (succ zero)) (xw p n)) j ≐ coef p (xw p (succ n)) j := by
  have e : Γ ⊢[PRAAx] succ zero + n ≐ succ n := by ipra_ring
  exact (xw_mul_coef hp2 hj).eqTrans (coef_congr (.eqRefl _) (xw_degree_congr e) (.eqRefl _))

/-- `X · X^n = X^{n+1}` at width `N ≥ n + 2`. -/
theorem xw_succ {p N n : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hN : Γ ⊢[PRAAx] le (succ (succ n)) N) :
    Γ ⊢[PRAAx] pmul p N (xw p (succ zero)) (xw p n) ≐ xw p (succ n) := by
  have e : Γ ⊢[PRAAx] succ zero + n ≐ succ n := by ipra_ring
  exact (xw_mul_word hp2 (le_congr (congrSucc e).eqSymm (.eqRefl _) hN)).eqTrans (xw_degree_congr e)

/-- When two monomials have constant residues, their product reduces to the scalar product. -/
theorem rmod_xw_add_const {p N d D g n c r : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hD : Γ ⊢[PRAAx] lt D (pw p d)) (hdN : Γ ⊢[PRAAx] le d N)
    (hdg : Γ ⊢[PRAAx] le d (succ g)) (hN : Γ ⊢[PRAAx] le (succ (succ (g + n))) N)
    (hc : Γ ⊢[PRAAx] lt c p) (hr : Γ ⊢[PRAAx] lt r p)
    (hg : Γ ⊢[PRAAx] rmod p N d D (xw p g) ≐ c)
    (hn : Γ ⊢[PRAAx] rmod p N d D (xw p n) ≐ r) :
    Γ ⊢[PRAAx] rmod p N d D (xw p (g + n)) ≐ rem (c * r) p := by
  have hp := le_trans le_one_two hp2
  have ed := eq_add_of_le hdg
  have hX := lt_congr (.eqRefl _) (congrAp2 powF ed (.eqRefl p)) (full_lt hp2 (zero_lt_pw hp g))
  have hY := full_lt hp2 (zero_lt_pw hp n)
  have e : Γ ⊢[PRAAx] succ (succ (g + n)) ≐ succ g + succ n := by ipra_ring
  have huv := le_congr (e.eqTrans (congrAdd ed (.eqRefl _))) (.eqRefl _) hN
  have hYN := lt_of_lt_of_le hY (pw_le_pw_exp hp (le_trans (le_add_left _ _) huv))
  refine (rmod_congr_arg (xw_mul_word hp2 (le_trans (le_succ_self _) hN)).eqSymm).eqTrans ?_
  refine (red_mul hp2 hD hdN hX hY huv).eqTrans ?_
  refine (rmod_congr_arg ((four_congr mulProg (.eqRefl _) (.eqRefl _) hg (.eqRefl _)).eqTrans
    (pmul_const hp hc))).eqTrans ((red_smul hp2 hD hdN c hYN).eqTrans ?_)
  exact (four_congr smulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) hn).eqTrans
    (psmul_low_word hp hr (le_trans (Common.one_le_succ _) hN))

private theorem rem_mul_pow_succ {p c t : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] rem (c * rem (pw c t) p) p ≐ rem (pw c (succ t)) p := by
  have hp' := Common.pos_of_one_le hp
  exact (rem_mul_congr hp' (.eqRefl _) (rem_rem' _ hp')).eqTrans
    (congrAp2 remF ((mul_comm _ _).eqTrans (pw_succ _ _).eqSymm) (.eqRefl _))

/-- If `X^g` reduces to a constant `c < p`, then `X^{g t}` reduces to `c^t rem p`. -/
theorem rmod_xw_pow {p N d D g t c : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hd1 : Γ ⊢[PRAAx] le (succ zero) d) (hD : Γ ⊢[PRAAx] lt D (pw p d))
    (hdN : Γ ⊢[PRAAx] le d N) (hdg : Γ ⊢[PRAAx] le d (succ g))
    (hN : Γ ⊢[PRAAx] le (succ (succ (g * t))) N) (hc : Γ ⊢[PRAAx] lt c p)
    (hg : Γ ⊢[PRAAx] rmod p N d D (xw p g) ≐ c) :
    Γ ⊢[PRAAx] rmod p N d D (xw p (g * t)) ≐ rem (pw c t) p := by
  let P : Fm PTm (k + 1) :=
    rmod (Syn.shift p) (Syn.shift N) (Syn.shift d) (Syn.shift D) (xw (Syn.shift p) (Syn.shift g * var 0)) ≐
      rem (pw (Syn.shift c) (var 0)) (Syn.shift p)
  suffices h : Γ ⊢[PRAAx] P.subst (Syn.inst t) by
    simpa only [P, Fm.subst_eq, subst_rmod, subst_xw, PTm.subst_mul, rem, pw, subst_ap2,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h
  refine qfIndUpTo (P := P) t trivial ?_ ?_
  · simp only [P, Fm.subst_eq, subst_rmod, subst_xw, PTm.subst_mul, rem, pw, subst_ap2,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have h1 := lt_of_lt_of_le (hp2 : Γ ⊢[PRAAx] lt (succ zero) p) (le_base_pw hd1)
    exact (rmod_congr_arg ((xw_degree_congr (mul_zero g)).eqTrans (xw_zero_eq p))).eqTrans
      ((rmod_low hp2 hD hdN h1).eqTrans ((rem_one_p hp2).eqSymm.eqTrans
        (congrAp2 remF (pw_zero c).eqSymm (.eqRefl p))))
  · simp only [P, Fm.subst_eq, subst_rmod, subst_xw, PTm.subst_mul, rem, pw, subst_ap2,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift t) :: P :: Γ.map Fm.shift
    have hv : Δ ⊢[PRAAx] lt (var 0) (Syn.shift t) := Prf.hyp0
    have hNs : Δ ⊢[PRAAx] le (succ (succ (Syn.shift g * Syn.shift t))) (Syn.shift N) := by
      simpa only [Syn.shift, ConciseIPRA.PTm.subst_succ, PTm.subst_mul] using (Order.shift_le hN).wk.wk
    have hw : Δ ⊢[PRAAx] le (succ (succ (Syn.shift g + Syn.shift g * var 0))) (Syn.shift N) := by
      ipra_le sl hNs + 𝔞 (Syn.shift g) * sl hv
    have hgD : Δ ⊢[PRAAx] le (Syn.shift d) (succ (Syn.shift g)) := by
      simpa only [shift_succ''] using (Order.shift_le hdg).wk.wk
    have hgs := Order.shift_eq hg
    rw [shf_rmod, shf_xw] at hgs
    have hp2s : Δ ⊢[PRAAx] le (num 2) (Syn.shift p) := (shift_two_le hp2).wk.wk
    have hps := le_trans le_one_two hp2s
    refine (rmod_congr_arg (xw_degree_congr ((mul_succ _ _).eqTrans (add_comm _ _)))).eqTrans ?_
    exact (rmod_xw_add_const hp2s (shift_lt_pw hD).wk.wk (Order.shift_le hdN).wk.wk hgD hw
      (Order.shift_lt hc).wk.wk (rem_lt _ _ hps) hgs.wk.wk (Prf.hyp1 (φ := P))).eqTrans
      (rem_mul_pow_succ hps)

/-- One step of the induction for `res_pow`. -/
theorem res_pow_step {p N a t : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a p)
    (hN : Γ ⊢[PRAAx] le (succ (succ (succ t))) N)
    (ih : Γ ⊢[PRAAx] resL p N a (xw p t) ≐ rem (pw (rootOf p a) t) p) :
    Γ ⊢[PRAAx] resL p N a (xw p (succ t)) ≐ rem (pw (rootOf p a) (succ t)) p := by
  have hp := le_trans le_one_two hp2
  have htwo : Γ ⊢[PRAAx] le (num 2) N := by ipra_le sl hN + 𝔞 t + 1
  have et : Γ ⊢[PRAAx] succ zero + t ≐ succ t := by ipra_ring
  have hw := le_congr (congrSucc (congrSucc et)).eqSymm (.eqRefl _) hN
  exact (rmod_congr_arg (xw_degree_congr et).eqSymm).eqTrans
    ((rmod_xw_add_const hp2 (lin_lt ha) (le_trans le_one_two htwo) (le_succ_self _) hw
      (rem_lt _ _ hp) (rem_lt _ _ hp) (res_x hp2 ha htwo) ih).eqTrans (rem_mul_pow_succ hp))

/-- `X^n` has residue `rootOf^n rem p`, at width `N ≥ n + 2`. -/
theorem res_pow {p N a n : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a p)
    (hN : Γ ⊢[PRAAx] le (succ (succ n)) N) :
    Γ ⊢[PRAAx] resL p N a (xw p n) ≐ rem (pw (rootOf p a) n) p := by
  have hp := le_trans le_one_two hp2
  have htwo : Γ ⊢[PRAAx] le (num 2) N := by ipra_le sl hN + 𝔞 n
  have w := le_congr (congrSucc (congrSucc (one_mul n))).eqSymm (.eqRefl _) hN
  exact (rmod_congr_arg (xw_degree_congr (one_mul n)).eqSymm).eqTrans
    (rmod_xw_pow hp2 (le_refl _) (lin_lt ha) (le_trans le_one_two htwo) (le_succ_self _) w
      (rem_lt _ _ hp) (res_x hp2 ha htwo))

/-! ## The residue of `X^m − 1` -/

/-- Coefficientwise, `D + X^m = X^m + D` without carry, for a constant `D < p` and `m ≥ 1`. -/
theorem cyc_coef {p m D j : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hm : Γ ⊢[PRAAx] le (succ zero) m)
    (hD : Γ ⊢[PRAAx] lt D p) :
    Γ ⊢[PRAAx] coef p (fullWord p m D) j ≐ rem (coef p (xw p m) j + coef p D j) p := by
  have hp := le_trans le_one_two hp2
  have hr : Γ ⊢[PRAAx] rem (D + zero) p ≐ D :=
    (congrAp2 remF (add_zero _) (.eqRefl _)).eqTrans (Prf.andE₂ (Division.div_mod_of_lt (Common.pos_of_one_le hp) hD))
  exact (coef_congr (.eqRefl _) (congrAdd hr.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
    ((full_add_constant_coef hp2 hm hp hD).eqTrans (congrAp2 remF (add_comm _ _) (.eqRefl _)))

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
  refine (rmod_congr_arg (cyc_word hp2 hm hSN)).eqTrans ?_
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
  refine (rmod_congr_arg ((pmul_comm _ _ _ _ hp).eqTrans hLW).eqSymm).eqTrans ?_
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
