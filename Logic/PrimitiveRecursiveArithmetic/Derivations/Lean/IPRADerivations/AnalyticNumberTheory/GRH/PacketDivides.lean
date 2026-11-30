import IPRADerivations.AnalyticNumberTheory.GRH.DivUnique
import IPRADerivations.AnalyticNumberTheory.GRH.PrimeReading

/-!
# GRH in iPRA, step 34: the packet's `divides` and `irred` as word statements

The packet's polynomial tests compare monic polynomials `(e, a)` (degree `e`, lower word `a`)
coefficient by coefficient. With the full words `D + p^e` of `GRH/PolyMonomial` they become word
statements in the ring of `GRH/PolyOps`:

* `agg_eq_sum`: a packet sum (`aggAt .total`) equals a library sum (`sumF`) with the same terms;
* `convTm_eq`: the packet's convolution of two monic polynomials is the library convolution
  `conv` of their full words;
* `divides_of_word` (E1): a factorization `(e, a) · (d − e, b) = (d, w)` of full words gives
  `divides(p, e, a, d, w) = 1`; `word_of_divides` is the converse with the packet's quotient word;
* `irred_no_div` (E2): `irred(p, e, a) ≥ 1` gives `divides(p, t + 1, b, e, a) = 0` for every
  monic candidate of degree `1 ≤ t + 1 < e`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append_bound)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## From packet sums to library sums -/

theorem shift_cases {m : Nat} (j : PTm k) (e : Fin m → PTm k) :
    (fun l : Fin (m + 1) => Syn.shift (Fin.cases (motive := fun _ => PTm k) j e l)) =
      Fin.cases (motive := fun _ => PTm (k + 1)) (Syn.shift j) (fun l => Syn.shift (e l)) := by
  funext l
  refine Fin.cases ?_ (fun i => ?_) l <;> rfl

theorem shf_app {m : Nat} (f : PR m) (v : Fin m → PTm k) :
    Syn.shift (app f v) = app f (fun l => Syn.shift (v l)) := by
  show Syn.subst _ (app f v) = _
  rw [ConciseIPRA.PTm.subst_app]
  rfl

/-- A packet sum and a library sum with the same terms below the bound are equal. -/
theorem agg_eq_sum {name : String} (body : E (name :: ctx)) (g : PTm 2) (w : Fin ctx.length → PTm k)
    (x J : PTm k)
    (hf : (lt (var 0) (Syn.shift J) :: Γ.map Fm.shift) ⊢[PRAAx]
      bodyAt body (var 0) (fun l => Syn.shift (w l)) ≐ inst2 g (var 0) (Syn.shift x)) :
    Γ ⊢[PRAAx] aggAt .total body J w ≐ ap2 (sumF g) J x := by
  let ws : Fin ctx.length → PTm (k + 1) := fun l => Syn.shift (w l)
  let P : Fm PTm (k + 1) := aggAt .total body (var 0) ws ≐ ap2 (sumF g) (var 0) (Syn.shift x)
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, ws, aggAt, Fm.subst_eq, subst_cases_app, subst_ap2, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift]
    exact (agg_zero_total body w).eqTrans (sum_zero g x).eqSymm
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift J) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, ws, aggAt, Fm.subst_eq, subst_cases_app, subst_ap2, ConciseIPRA.PTm.subst_succ,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    have ih : (lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        aggAt .total body (var 0) ws ≐ ap2 (sumF g) (var 0) (Syn.shift x) := Prf.hyp1
    have hb : (lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        bodyAt body (var 0) ws ≐ inst2 g (var 0) (Syn.shift x) :=
      hf.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))
    exact (agg_sum_succ body (var 0) ws).eqTrans ((congrAdd ih hb).eqTrans (sum_succ' g (var 0) _).eqSymm)
  have h := qfIndAtMost (P := P) (le_refl J) trivial base step
  simp only [P, ws, aggAt, Fm.subst_eq, subst_cases_app, subst_ap2, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at h
  exact h

/-- The packet's convolution of `(e, a)` and `(h, b)` is the convolution of their full words. -/
theorem convTm_eq (e6 : Fin 6 → PTm k) (hp2 : Γ ⊢[PRAAx] le (num 2) (e6 0))
    (ha : Γ ⊢[PRAAx] lt (e6 2) (pw (e6 0) (e6 1))) (hb : Γ ⊢[PRAAx] lt (e6 4) (pw (e6 0) (e6 3))) (j : PTm k) :
    Γ ⊢[PRAAx] convTm j e6 ≐ conv (e6 0) (fullWord (e6 0) (e6 1) (e6 2)) (fullWord (e6 0) (e6 3) (e6 4)) j := by
  have hp2s := shift_two_le hp2
  have has := shift_lt_pw ha
  have hbs := shift_lt_pw hb
  have hj1 : Γ ⊢[PRAAx] j + num 1 ≐ succ j := (add_succ j zero).eqTrans (congrSucc (add_zero j))
  refine (agg_eq_sum convBody convB (Fin.cases j e6)
    (pack4 (e6 0) (fullWord (e6 0) (e6 1) (e6 2)) (fullWord (e6 0) (e6 3) (e6 4)) j) (j + num 1) ?_).eqTrans
      (congrAp2 (sumF convB) hj1 (.eqRefl _))
  have key : bodyAt convBody (var 0) (fun l => Syn.shift (Fin.cases j e6 l)) =
      bodyAt convBody (var 0) (Fin.cases (Syn.shift j) (fun l => Syn.shift (e6 l))) := by
    congr 1
    funext l
    refine Fin.cases ?_ (fun i => ?_) l <;> rfl
  rw [key]
  simp only [pack4, shift_pairT, shf_fullWord]
  refine (readConv _ _ _).eqTrans (.eqTrans ?_ (conv_term _ _ _ _ _).eqSymm)
  exact congrMul (full_coef hp2s.wk has.wk _).eqSymm (full_coef hp2s.wk hbs.wk _).eqSymm

/-! ## `divides` -/

/-- `x = y` gives `y + 1 = x + 1` with the packet's numeral `1`. -/
theorem succ_eq_add_one' {x y : PTm k} (h : Γ ⊢[PRAAx] x ≐ y) : Γ ⊢[PRAAx] succ y ≐ x + num 1 :=
  ((congrSucc h.eqSymm).eqTrans (congrSucc (add_zero _).eqSymm)).eqTrans (add_succ _ _).eqSymm

/-- Coefficient `j < N` of a product equation of full words, as the packet's product test reads it. -/
theorem pe_coef (e6 : Fin 6 → PTm k) {N d j : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) (e6 0))
    (ha : Γ ⊢[PRAAx] lt (e6 2) (pw (e6 0) (e6 1))) (hb : Γ ⊢[PRAAx] lt (e6 4) (pw (e6 0) (e6 3)))
    (hw : Γ ⊢[PRAAx] lt (e6 5) (pw (e6 0) d)) (hd : Γ ⊢[PRAAx] e6 1 + e6 3 ≐ d) (hj : Γ ⊢[PRAAx] lt j N)
    (hprod : Γ ⊢[PRAAx] pmul (e6 0) N (fullWord (e6 0) (e6 1) (e6 2)) (fullWord (e6 0) (e6 3) (e6 4)) ≐
      fullWord (e6 0) d (e6 5)) :
    Γ ⊢[PRAAx] pmod (convTm j e6) (e6 0) ≐ app PacketPolynomial.monicAt (four (e6 0) (e6 1 + e6 3) (e6 5) j) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) (e6 0) := le_trans le_one_two hp2
  refine (pmod_eq_rem _ _ hp).eqTrans ((congrAp2 remF (convTm_eq e6 hp2 ha hb j) (.eqRefl _)).eqTrans ?_)
  refine (pmul_coef _ _ _ _ hp hj).eqSymm.eqTrans ((coef_congr (.eqRefl _) hprod (.eqRefl _)).eqTrans ?_)
  exact (full_coef hp2 hw j).eqTrans (four_congr _ (.eqRefl _) hd.eqSymm (.eqRefl _) (.eqRefl _))

/-- E1: a factorization of full words gives `divides = 1`. -/
theorem divides_of_word {p e a d w b N : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (ha : Γ ⊢[PRAAx] lt a (pw p e)) (hb : Γ ⊢[PRAAx] lt b (pw p (monus d e))) (hw : Γ ⊢[PRAAx] lt w (pw p d))
    (hed : Γ ⊢[PRAAx] le e d) (hdN : Γ ⊢[PRAAx] lt d N)
    (hprod : Γ ⊢[PRAAx] pmul p N (fullWord p e a) (fullWord p (monus d e) b) ≐ fullWord p d w) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p e a d w) ≐ succ zero := by
  refine div_intro (five p e a d w) hed hb ?_
  refine pe_intro _ ?_
  have hd : Γ ⊢[PRAAx] e + monus d e ≐ d := (eq_add_of_le hed).eqSymm
  have hle : Γ ⊢[PRAAx] le (e + monus d e + num 1) N := le_congr (succ_eq_add_one' hd) (.eqRefl _) hdN
  have hds := Order.shift_eq hd
  rw [shf_add] at hds
  have hprods := Order.shift_eq hprod
  simp only [pmul, shift_four, shf_fullWord] at hprods
  have hj : (lt (var 0) (Syn.shift (e + monus d e + num 1)) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift N) :=
    lt_of_lt_of_le Prf.hyp0 (Order.shift_le hle).wk
  exact pe_coef (fun l => Syn.shift (six p e a (monus d e) b w l)) (shift_two_le hp2).wk (shift_lt_pw ha).wk
    (shift_lt_pw hb).wk (shift_lt_pw hw).wk hds.wk hj hprods.wk

/-- The converse of E1: `divides = 1` gives the packet's quotient word and the factorization of full
words (of length `d + 1`). -/
theorem word_of_divides {p e a d w : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (ha : Γ ⊢[PRAAx] lt a (pw p e)) (hw : Γ ⊢[PRAAx] lt w (pw p d))
    (hdiv : Γ ⊢[PRAAx] app PacketPolynomial.divides (five p e a d w) ≐ succ zero) :
    Γ ⊢[PRAAx] le e d ⋏ (lt (quotWord (five p e a d w)) (pw p (monus d e)) ⋏
      (pmul p (succ d) (fullWord p e a) (fullWord p (monus d e) (quotWord (five p e a d w))) ≐
        fullWord p d w)) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hel := div_elim (five p e a d w) hdiv
  have hed : Γ ⊢[PRAAx] le e d := Prf.andE₁ hel
  have hq : Γ ⊢[PRAAx] lt (quotWord (five p e a d w)) (pw p (monus d e)) := Prf.andE₁ (Prf.andE₂ hel)
  have hpe : Γ ⊢[PRAAx] app PacketPolynomial.productEquals
      (six p e a (monus d e) (quotWord (five p e a d w)) w) ≐ succ zero :=
    le_antisymm (le_congr (readProductEquals _).eqSymm (.eqRefl _) (every_le_one _ _ _)) (Prf.andE₂ (Prf.andE₂ hel))
  refine .andI hed (.andI hq ?_)
  have hF : Γ ⊢[PRAAx] lt (fullWord p d w) (pw p (succ d)) := append_bound p d w (succ zero) hw hp2
  refine word_ext hp (pmul_lt _ _ _ _ hp) hF ?_
  -- Coefficient `j ≤ d`: the product test at `j`.
  have hd : Γ ⊢[PRAAx] e + monus d e ≐ d := (eq_add_of_le hed).eqSymm
  have hds := Order.shift_eq hd
  rw [shf_add] at hds
  have hpes := Order.shift_eq hpe
  rw [shf_app, shift_succ'', shf_zero] at hpes
  simp only [pmul, shift_four, shf_fullWord, shift_succ'']
  have hps : (lt (var 0) (succ (Syn.shift d)) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
    (Order.shift_one_le hp).wk
  have hj : (lt (var 0) (succ (Syn.shift d)) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (succ (Syn.shift d)) :=
    Prf.hyp0
  have hj' : (lt (var 0) (succ (Syn.shift d)) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift e + Syn.shift (monus d e) + num 1) :=
    lt_congr (.eqRefl _) (succ_eq_add_one' hds.wk) hj
  have he := pe_elim (fun l => Syn.shift (six p e a (monus d e) (quotWord (five p e a d w)) w l)) hpes.wk hj'
  refine (pmul_coef _ _ _ _ hps hj).eqTrans ?_
  refine (congrAp2 remF (convTm_eq (fun l => Syn.shift (six p e a (monus d e) (quotWord (five p e a d w)) w l))
    (shift_two_le hp2).wk (shift_lt_pw ha).wk (shift_lt_pw hq).wk (var 0)).eqSymm (.eqRefl _)).eqTrans ?_
  refine (pmod_eq_rem _ _ hps).eqSymm.eqTrans (he.eqTrans ?_)
  exact (four_congr _ (.eqRefl _) hds.wk (.eqRefl _) (.eqRefl _)).eqTrans
    (full_coef (shift_two_le hp2).wk (shift_lt_pw hw).wk _).eqSymm

/-! ## `irred` -/

abbrev irrInner : E ["b", "t", "p", "e", "a"] :=
  eqB (call PacketPolynomial.divides [v "p", v "t" + 1, v "b", v "e", v "a"]) 0

abbrev irrOuter : E ["t", "p", "e", "a"] := allTo "b" (powE (v "p") (v "t" + 1)) irrInner

theorem readIrred (w3 : Fin 3 → PTm k) :
    Γ ⊢[PRAAx] app PacketPolynomial.irred w3 ≐
      leBit (num 1) (w3 1) * aggAt .everyBit irrOuter (monus (w3 1) (num 1)) w3 :=
  readMul (readLeB (readNum _ _) (readVar _ _)) (readAgg .everyBit "t" irrOuter (readSub (readVar _ _) (readNum _ _)))

theorem readIrrOuter (t : PTm k) (w3 : Fin 3 → PTm k) :
    Γ ⊢[PRAAx] bodyAt irrOuter t w3 ≐ aggAt .everyBit irrInner (pw (w3 0) (t + num 1)) (Fin.cases t w3) :=
  readAgg .everyBit "b" irrInner (readPow (readVar _ _) (readAdd (readVar _ _) (readNum _ _)))

theorem readIrrInner (b t : PTm k) (w3 : Fin 3 → PTm k) :
    Γ ⊢[PRAAx] bodyAt irrInner b (Fin.cases t w3) ≐
      zbit (app PacketPolynomial.divides (five (w3 0) (t + num 1) b (w3 1) (w3 2))) :=
  readEqB (readCall5 _ (readVar _ _) (readAdd (readVar _ _) (readNum _ _)) (readVar _ _) (readVar _ _)
    (readVar _ _)) (readNum _ _)

/-- E2: an irreducible `(e, a)` has no monic divisor of degree `1 ≤ t + 1 < e`. -/
theorem irred_no_div {p e a t b : PTm k}
    (hirr : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p e a)))
    (ht : Γ ⊢[PRAAx] lt t (monus e (num 1))) (hb : Γ ⊢[PRAAx] lt b (pw p (t + num 1))) :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p (t + num 1) b e a) ≐ num 0 := by
  have hprod := le_congr (.eqRefl _) (readIrred (three p e a)) hirr
  have hO : Γ ⊢[PRAAx] aggAt .everyBit irrOuter (monus e (num 1)) (three p e a) ≐ succ zero :=
    le_antisymm (every_le_one _ _ _) (one_le_right hprod)
  have hrow := all_elim irrOuter (three p e a) hO ht
  have hI : Γ ⊢[PRAAx] aggAt .everyBit irrInner (pw p (t + num 1)) (Fin.cases t (three p e a)) ≐ succ zero :=
    le_antisymm (every_le_one _ _ _) (le_congr (.eqRefl _) (readIrrOuter t _) hrow)
  have hcell := all_elim irrInner (Fin.cases t (three p e a)) hI hb
  exact eq_of_eqBit (le_congr (.eqRefl _) (readIrrInner b t _) hcell)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
