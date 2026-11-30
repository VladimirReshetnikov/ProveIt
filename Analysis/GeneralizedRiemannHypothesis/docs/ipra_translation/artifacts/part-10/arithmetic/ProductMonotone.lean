import SieveAssembly
import ProductBound

namespace GRHPort.ProductMonotone
open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial RiemannIPRA
open GRHPort.Scan GRHPort.StockFermat GRHPort.Compiler
open GRHPort.ProductBound (ctx jctx pctx cell primeRow ylog)
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
variable {n l : Nat} {Γ : List (Fm PTm n)}

private abbrev posRows (f : PR (l+1)) := ∀ {m : Nat} {Δ : List (Fm PTm m)} (v : Env (l+1) m), Δ ⊢[PRAAx] le one (app f v)
private abbrev shiftEnv (v : Env l n) : Env l (n+1) := fun i => Syn.shift (v i)
private theorem subPrefix {m : Nat} (σ : Fin n → PTm m) (f : PR (l+1)) (i : PTm n) (u : Env l n) :
    Syn.subst σ (prodPrefix f i u) = prodPrefix f (Syn.subst σ i) (fun j => Syn.subst σ (u j)) := by
  change app _ _ = app _ _; congr 1; funext j; exact Fin.cases rfl (fun _ => rfl) j
private theorem prefixIndex {f : PR (l+1)} {i j : PTm n} (u : Env l n) (eq : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] prodPrefix f i u ≐ prodPrefix f j u := by
  apply congrApp; intro k; exact Fin.cases eq (fun _ => .eqRefl _) k

private theorem prefixPositive {f : PR (l+1)} (hp : posRows f) (i : PTm n) (u : Env l n) :
    Γ ⊢[PRAAx] le one (prodPrefix f i u) := by
  let P : Fm PTm (n+1) := le one (prodPrefix f (var 0) (shiftEnv u))
  have h : Γ ⊢[PRAAx] Fm.all P := by
    refine PRA.qfInd P (le_QF _ _) ?_ ?_
    · simp only [P,shiftEnv,subst_le,subPrefix,one,PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact le_congr (.eqRefl _) (prodZero _ _).eqSymm (le_refl _)
    · simp only [P,shiftEnv,subst_le,subPrefix,one,PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      exact le_congr (.eqRefl _) (prodNext _ _ _).eqSymm (Common.one_le_mul _ _ (show P::Γ.map Fm.shift ⊢[PRAAx] P from Prf.hyp0) (hp _))
  simpa only [P,shiftEnv,subst_le,subPrefix,one,PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE i

private theorem prefixSame {f : PR (l+1)} (u v : Env l n) (i : PTm n)
    (rows : Γ.map Fm.shift ⊢[PRAAx] le (app f (push (var 0) (shiftEnv u))) (app f (push (var 0) (shiftEnv v)))) :
    Γ ⊢[PRAAx] le (prodPrefix f i u) (prodPrefix f i v) := by
  let P : Fm PTm (n+1) := le (prodPrefix f (var 0) (shiftEnv u)) (prodPrefix f (var 0) (shiftEnv v))
  have h : Γ ⊢[PRAAx] Fm.all P := by
    refine PRA.qfInd P (le_QF _ _) ?_ ?_
    · simp only [P,shiftEnv,subst_le,subPrefix,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact le_congr (prodZero _ _).eqSymm (prodZero _ _).eqSymm (le_refl _)
    · simp only [P,shiftEnv,subst_le,subPrefix,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      exact le_congr (prodNext _ _ _).eqSymm (prodNext _ _ _).eqSymm
        (Common.mul_le_mul (show P::Γ.map Fm.shift ⊢[PRAAx] P from Prf.hyp0) rows.wk)
  simpa only [P,shiftEnv,subst_le,subPrefix,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE i

private theorem prefixGrow {f : PR (l+1)} (hp : posRows f) (v : Env l n) {i j : PTm n} (ij : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] le (prodPrefix f i v) (prodPrefix f j v) := by
  let P : Fm PTm (n+1) := le (prodPrefix f (Syn.shift i) (shiftEnv v)) (prodPrefix f (Syn.shift i+var 0) (shiftEnv v))
  have h : Γ ⊢[PRAAx] Fm.all P := by
    refine PRA.qfInd P (le_QF _ _) ?_ ?_
    · simp only [P,shiftEnv,subst_le,subPrefix,PTm.subst_add,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact le_congr (.eqRefl _) (prefixIndex _ (add_zero _)).eqSymm (le_refl _)
    · simp only [P,shiftEnv,subst_le,subPrefix,PTm.subst_add,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      let q := Syn.shift i+var 0
      let z := prodPrefix f q (shiftEnv v)
      have step := mul_le_mul_left z (hp (Δ:=P::Γ.map Fm.shift) (push q (shiftEnv v)))
      have changeIndex := prefixIndex (Γ:=P::Γ.map Fm.shift) (f:=f) (shiftEnv v) (add_succ (Syn.shift i) (var 0))
      exact le_trans Prf.hyp0 (le_congr (by ipra_ring) (changeIndex.eqTrans (prodNext _ _ _)).eqSymm step)
  have k := h.allE (monus j i)
  simp only [P,shiftEnv,subst_le,subPrefix,PTm.subst_add,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at k
  exact le_congr (.eqRefl _) (prefixIndex v (eq_add_of_le ij).eqSymm) k

private abbrev root : E jctx := call rootDegree [v "d",v "H",v "u",v "v",v "p",v "j"+1]
private abbrev pf : E jctx := powE (v "p") root
private theorem rootZero (e : Env 6 n) (z : Γ ⊢[PRAAx] e 4 ≐ zero) : Γ ⊢[PRAAx] app rootDegree e ≐ zero := by
  apply iteZ _ (numRead 0 _); exact failLe (numRead 2 _) ((PRA.proj 4 _).eqTrans z) (monus_zero _)
private theorem factorPos (v : Env 7 n) : Γ ⊢[PRAAx] le one (terms pf v) := by
  have hp : reads (ctx := jctx) (Γ := Γ) (PacketLanguage.v "p") v (v 1) := PRA.proj 1 _
  refine .orE (zero_or_succ (v 1)) ?_ ?_
  · have rz : reads (ctx:=jctx) (Γ := (v 1 ≐ zero)::Γ) root v zero := by
      refine (PRA.comp rootDegree _ _).eqTrans (rootZero _ ?_); exact hp.wk.eqTrans Prf.hyp0
    exact le_congr (.eqRefl _) ((call2 powR hp.wk rz).eqTrans (powerZ _)).eqSymm (le_refl _)
  · have rd := (call2 (Γ:=(v 1 ≐ succ (pred (v 1)))::Γ) powR (hp.wk.eqTrans Prf.hyp0) (Prf.eqRefl (terms root v))).eqTrans (powersAgree _ _)
    exact le_congr (.eqRefl _) rd.eqSymm (pw_one_le (Common.succ_le_succ (zero_le _)) _)
private theorem cellPos : posRows (program _ cell) := by
  intro m Δ u
  refine .orE (zero_or_succ (terms GRHPort.ProductBound.guard u)) ?_ ?_
  · exact le_congr (.eqRefl _) (iteZ (b:=pf) Prf.hyp0 (numRead 1 _)).eqSymm (le_refl _)
  · exact le_congr (.eqRefl _) (iteS (c:=(1:E jctx)) Prf.hyp0 (Prf.eqRefl (terms pf u))).eqSymm (factorPos _)

private abbrev jEnv (j p d H a b x : PTm n) := push j (push p (five d H a b x))
private abbrev factor (j p d H a b : PTm n) := pw p (app rootDegree (six d H a b p (succ j)))
private theorem jIndex (j p d H a b x : PTm n) :
    reads (ctx:=jctx) (Γ:=Γ) (v "j"+1) (jEnv j p d H a b x) (succ j) :=
  (exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm
private theorem readFactor (j p d H a b x : PTm n) :
    reads (ctx:=jctx) (Γ:=Γ) pf (jEnv j p d H a b x) (factor j p d H a b) := by
  have rt : reads (ctx:=jctx) (Γ:=Γ) root (jEnv j p d H a b x) (app rootDegree (six d H a b p (succ j))) := by
    refine (PRA.comp rootDegree _ _).eqTrans (congrApp _ ?_)
    intro i; fin_cases i <;> first | exact jIndex _ _ _ _ _ _ _ | exact PRA.proj _ _
  exact (call2 powR (PRA.proj 1 _) rt).eqTrans (powersAgree _ _)
private theorem pPower (j p d H a b x : PTm n) : reads (ctx:=jctx) (Γ:=Γ) (powE (v "p") (v "j"+1))
    (jEnv j p d H a b x) (pw p (succ j)) :=
  (call2 powR (PRA.proj 1 _) (jIndex _ _ _ _ _ _ _)).eqTrans (powersAgree _ _)

private theorem cellMono (j p d H a b x X : PTm n) (xx : Γ ⊢[PRAAx] le x X) :
    Γ ⊢[PRAAx] le (terms cell (jEnv j p d H a b x)) (terms cell (jEnv j p d H a b X)) := by
  let v := pw p (succ j)
  refine .orE (zero_or_succ (monus v x)) ?_ ?_
  · let Δ := le v x::Γ
    have hit : Δ ⊢[PRAAx] le v x := Prf.hyp0
    have read {z : PTm n} (within : Δ ⊢[PRAAx] le v z) :
        Δ ⊢[PRAAx] terms cell (jEnv j p d H a b z) ≐ factor j p d H a b :=
      iteS (c:=(1:E jctx)) (u:=zero) (topLe (pPower _ _ _ _ _ _ _) (PRA.proj 6 _) within) (readFactor _ _ _ _ _ _ _)
    exact le_congr (read hit).eqSymm (read (le_trans hit xx.wk)).eqSymm (le_refl _)
  · have no : ((monus v x ≐ succ (pred (monus v x)))::Γ) ⊢[PRAAx] terms cell (jEnv j p d H a b x) ≐ one := iteZ (b:=pf) (c:=(1:E jctx)) (failLe (pPower j p d H a b x) (PRA.proj 6 _) Prf.hyp0) (numRead 1 (jEnv j p d H a b x))
    exact le_congr no.eqSymm (.eqRefl _) (cellPos _)

private theorem logMono {x X : PTm n} (xx : Γ ⊢[PRAAx] le x X) : Γ ⊢[PRAAx] le (ylog x) (ylog X) := by
  refine .orE (zero_or_succ x) ?_ ?_
  · have eq : (x ≐ zero)::Γ ⊢[PRAAx] ylog x ≐ ylog zero := congrApp logCode (fun _=>Prf.hyp0)
    have z := eq.eqTrans GRHPort.LogFloor.logFloorZero
    exact le_congr z.eqSymm (.eqRefl _) (zero_le _)
  · let Δ := (x ≐ succ (pred x))::Γ
    have hp : Δ ⊢[PRAAx] x ≐ succ (pred x) := Prf.hyp0
    have logeq : Δ ⊢[PRAAx] ylog x ≐ ylog (succ (pred x)) := congrApp logCode (fun _=>hp)
    have low := le_congr ((powersAgree (Γ:=Δ) two (ylog (succ (pred x)))).eqTrans
         (congrAp2 powF logeq.eqSymm (.eqRefl _))) hp.eqSymm (GRHPort.LogFloor.logFloorLower _)
    have high := lt_congr (.eqRefl _) (powersAgree (Γ:=Δ) two (succ (ylog X))) (GRHPort.LogFloor.logFloorUpper X)
    refine .orE (lt_or_le (ylog X) (ylog x)) ?_ Prf.hyp0
    have ex := pw_le_pw_exp (le_succ_self one) (show lt (ylog X) (ylog x)::Δ ⊢[PRAAx] lt (ylog X) (ylog x) from Prf.hyp0)
    exact not_succ_le_self X _ (le_trans high.wk (le_trans ex (le_trans low.wk xx.wk.wk)))

private abbrev inner : E pctx := prodTo "j" (call logCode [v "x"]) cell
private theorem innerRead (u : Env 6 n) : reads (Γ:=Γ) inner u (prodPrefix (program _ cell) (ylog (u 5)) u) :=
  prodRead _ _ _ _ _ (call1 logCode (PRA.proj 5 _))
private theorem innerMono (p d H a b x X : PTm n) (xx : Γ ⊢[PRAAx] le x X) :
    Γ ⊢[PRAAx] le (terms inner (push p (five d H a b x))) (terms inner (push p (five d H a b X))) := by
  let u := push p (five d H a b x)
  let v := push p (five d H a b X)
  have rows : Γ.map Fm.shift ⊢[PRAAx] le (app (program _ cell) (push (var 0) (shiftEnv u)))
      (app (program _ cell) (push (var 0) (shiftEnv v))) := by
    have hh := cellMono (var 0) (Syn.shift p) (Syn.shift d) (Syn.shift H) (Syn.shift a) (Syn.shift b)
      (Syn.shift x) (Syn.shift X) (Order.shift_le xx)
    apply le_congr _ _ hh <;> apply congrApp <;> intro i <;> fin_cases i <;> exact .eqRefl _
  exact le_congr (innerRead _).eqSymm (innerRead _).eqSymm
    (le_trans (prefixSame _ _ (ylog x) rows) (prefixGrow cellPos _ (logMono xx)))

private abbrev primeTest : E pctx := call primeCode [v "p"]
private theorem rowPos : posRows (program _ primeRow) := by
  intro m Δ u
  refine .orE (zero_or_succ (terms primeTest u)) ?_ ?_
  · exact le_congr (.eqRefl _) (iteZ (b:=inner) Prf.hyp0 (numRead 1 _)).eqSymm (le_refl _)
  · exact le_congr (.eqRefl _) (iteS (c:=(1:E pctx)) Prf.hyp0 (innerRead _)).eqSymm (prefixPositive cellPos _ _)

private theorem rowMono (p d H a b x X : PTm n) (xx : Γ ⊢[PRAAx] le x X) :
    Γ ⊢[PRAAx] le (terms primeRow (push p (five d H a b x))) (terms primeRow (push p (five d H a b X))) := by
  let bit := app primeCode (fun _ => p)
  let u := push p (five d H a b x)
  let v := push p (five d H a b X)
  have ru : reads (ctx:=pctx) (Γ:=Γ) primeTest u bit := call1 primeCode (PRA.proj 0 _)
  have rv : reads (ctx:=pctx) (Γ:=Γ) primeTest v bit := call1 primeCode (PRA.proj 0 _)
  refine .orE (zero_or_succ bit) ?_ ?_
  · exact le_congr (iteZ (b:=inner) (ru.wk.eqTrans Prf.hyp0) (numRead 1 _)).eqSymm
      (iteZ (b:=inner) (rv.wk.eqTrans Prf.hyp0) (numRead 1 _)).eqSymm (le_refl _)
  · exact le_congr (iteS (c:=(1:E pctx)) (ru.wk.eqTrans Prf.hyp0) (Prf.eqRefl (terms inner u))).eqSymm
      (iteS (c:=(1:E pctx)) (rv.wk.eqTrans Prf.hyp0) (Prf.eqRefl (terms inner v))).eqSymm (innerMono _ _ _ _ _ _ _ xx.wk)

private theorem readProduct (u : Env 5 n) : Γ ⊢[PRAAx] app primeProduct u ≐
    prodPrefix (program _ primeRow) (succ (u 4)) u :=
  prodRead _ _ _ _ _ ((exprAdd (PRA.proj 4 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm)

theorem primeProductMono (d H a b x X : PTm n) (xx : Γ ⊢[PRAAx] le x X) : Γ ⊢[PRAAx]
    le (app primeProduct (five d H a b x)) (app primeProduct (five d H a b X)) := by
  let u := five d H a b x
  let v := five d H a b X
  have rows : Γ.map Fm.shift ⊢[PRAAx] le (app (program _ primeRow) (push (var 0) (shiftEnv u)))
      (app (program _ primeRow) (push (var 0) (shiftEnv v))) := by
    have hh := rowMono (var 0) (Syn.shift d) (Syn.shift H) (Syn.shift a) (Syn.shift b)
      (Syn.shift x) (Syn.shift X) (Order.shift_le xx)
    apply le_congr _ _ hh <;> apply congrApp <;> intro i <;> fin_cases i <;> exact .eqRefl _
  exact le_congr (readProduct _).eqSymm (readProduct _).eqSymm
    (le_trans (prefixSame _ _ (succ x) rows) (prefixGrow rowPos _ (Common.succ_le_succ xx)))

private theorem readBits (u : Env 5 n) : Γ ⊢[PRAAx] app logProduct u ≐ ylog (app primeProduct u) := by
  apply call1 logCode
  refine (PRA.comp primeProduct _ _).eqTrans (congrApp primeProduct ?_)
  intro i; fin_cases i <;> exact PRA.proj _ _

theorem logProductMono (d H a b x X : PTm n) (xx : Γ ⊢[PRAAx] le x X) : Γ ⊢[PRAAx]
    le (app logProduct (five d H a b x)) (app logProduct (five d H a b X)) :=
  le_congr (readBits _).eqSymm (readBits _).eqSymm (logMono (primeProductMono _ _ _ _ _ _ xx))

theorem dyadicMonotone (d t : PTm n) : Γ ⊢[PRAAx] le (loTm d t) (hiTm d t) := by
  let y := cutoffTm t
  have yX : Γ ⊢[PRAAx] le y (two*y) := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right y (le_succ_self one))
  exact logProductMono _ _ _ _ _ _ yX

open GRHPort.SieveAssembly (bitCap test conductor)
abbrev sieveMatrix : Fm PTm 3 :=
  let d := var 0; let t := var 1; let τ := var 2; let m := degreeTm d; let y := cutoffTm t
  le (hiTm d t) (bitCap m y τ) ⟶ test m y τ ⟶ app excess (five d zero zero one t) ≐ zero

theorem sieveClosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3 sieveMatrix := by
  apply closeUniv; apply Prf.impI; apply Prf.impI
  exact GRHPort.SieveAssembly.sieveReceiver _ _ _ (dyadicMonotone _ _) Prf.hyp1 Prf.hyp0

abbrev tauMajorant (m : PTm n) := two*isqrt m
abbrev conductorMatrix : Fm PTm 2 :=
  let d := var 0; let t := var 1; let m := degreeTm d; let y := cutoffTm t
  le (hiTm d t) (bitCap m y (tauMajorant m)) ⟶ conductor m y (GRHPort.SieveAssembly.ell (two*y)) ⟶
    app excess (five d zero zero one t) ≐ zero

theorem conductorClosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2 conductorMatrix := by
  apply closeUniv; apply Prf.impI; apply Prf.impI
  let m := degreeTm (var 0 : PTm 2)
  apply GRHPort.SieveAssembly.sieveReceiver _ _ _ (dyadicMonotone _ _) Prf.hyp1
  apply GRHPort.SieveAssembly.conductorTest _ Prf.hyp0
  exact le_congr (by dsimp [tauMajorant]; ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) (isqrt_le m))

abbrev allPolynomial : Fm PTm 6 := le (var 4) (var 5) ⟶
  le (app primeProduct (five (var 0) (var 1) (var 2) (var 3) (var 4)))
     (app primeProduct (five (var 0) (var 1) (var 2) (var 3) (var 5)))

theorem monotoneClosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6 allPolynomial :=
  closeUniv 6 (.impI (primeProductMono _ _ _ _ _ _ Prf.hyp0))

#print axioms monotoneClosed
#print axioms logProductMono
#print axioms dyadicMonotone
#print axioms sieveClosed
#print axioms conductorClosed
end GRHPort.ProductMonotone
