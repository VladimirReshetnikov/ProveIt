import DegreeCut
namespace GRHPort.ProductBound
open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial RiemannIPRA
open GRHPort.Scan GRHPort.StockFermat
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
variable {n l : Nat} {Γ : List (Fm PTm n)}

abbrev ctx := ["d","H","u","v","x"]
abbrev jctx := "j"::"p"::ctx
abbrev pctx := "p"::ctx
abbrev guard : E jctx := leB (powE (v "p") (v "j"+1)) (v "x")
abbrev cell : E jctx := iteE guard (powE (v "p")
      (call rootDegree [v "d",v "H",v "u",v "v",v "p",v "j"+1])) 1
abbrev primeRow : E pctx := iteE (call primeCode [v "p"])
  (prodTo "j" (call logCode [v "x"]) cell) 1
abbrev ylog (x : PTm n) := app logCode (fun _ => x)
abbrev cap (x : PTm n) := pw x (two*x)
abbrev total (x : PTm n) := pw (pw (cap x) (ylog x)) (succ x)

private theorem general_mass (d H u b p j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (app rootDegree (six d H u b p (succ j)))
      (two*succ j*pw p (succ j)) := by
  let s := monus p two
  have eq : Γ ⊢[PRAAx] p ≐ succ (succ s) := (eq_add_of_le hp).eqTrans (by ipra_ring)
  have cg : Γ ⊢[PRAAx] app rootDegree (six d H u b p (succ j)) ≐
      app rootDegree (six d H u b (succ (succ s)) (succ j)) := by
    apply congrApp; intro i; fin_cases i <;> first | exact eq | exact .eqRefl _
  exact le_congr cg.eqSymm (congrMul (.eqRefl _) (congrAp2 _ (.eqRefl _) eq.eqSymm))
    (GRHPort.DegreeCut.literal_envelope _ _ _ _ s _)

private theorem cell_bound (j p : PTm n) (U : Env 5 n) (hx : Γ ⊢[PRAAx] le one (U 4)) :
    Γ ⊢[PRAAx] le (terms cell (push j (push p U))) (cap (U 4)) := by
  let X := U 4
  let env := push j (push p U)
  let k := succ j
  let c := app rootDegree (six (U 0) (U 1) (U 2) (U 3) p k)
  have kr : reads (ctx := jctx) (Γ := Γ) (v "j"+1) env k :=
    (exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm
  have cr : reads (ctx := jctx) (Γ := Γ)
      (call rootDegree [v "d",v "H",v "u",v "v",v "p",v "j"+1]) env c := by
    refine (PRA.comp rootDegree _ _).eqTrans (congrApp _ ?_)
    intro i; fin_cases i <;> first | exact kr | exact PRA.proj _ _
  have pk : reads (ctx := jctx) (Γ := Γ) (powE (v "p") (v "j"+1)) env (pw p k) :=
    (call2 powR (PRA.proj 1 _) kr).eqTrans (powersAgree _ _)
  have pc : reads (ctx := jctx) (Γ := Γ) (powE (v "p")
      (call rootDegree [v "d",v "H",v "u",v "v",v "p",v "j"+1])) env (pw p c) :=
    (call2 powR (PRA.proj 1 _) cr).eqTrans (powersAgree _ _)
  have xr : reads (ctx := jctx) (Γ := Γ) (v "x") env X := PRA.proj 6 _
  have pos := pw_one_le hx (two*X)
  refine .orE (zero_or_succ (monus (pw p k) X)) ?_ ?_
  · let C := le (pw p k) X :: Γ
    have hit : C ⊢[PRAAx] le (pw p k) X := Prf.hyp0
    have yes := iteS (c := (1 : E jctx)) (u := zero) (topLe pk.wk xr.wk hit) pc.wk
    refine le_congr yes.eqSymm (.eqRefl _) (.orE (lt_or_le one p) ?_ ?_)
    · let D := lt one p :: C
      have hp : D ⊢[PRAAx] le two p := Prf.hyp0
      have base := le_trans (le_succ_self one) hp
      have mass := general_mass (U 0) (U 1) (U 2) (U 3) p j hp
      have ex := pw_le_pw_exp base mass
      have reorder : D ⊢[PRAAx] pw p (two*k*pw p k) ≐ pw (pw p k) (two*pw p k) :=
        (congrAp2 _ (by ipra_ring) (.eqRefl _)).eqTrans (pw_pow _ _ _).eqSymm
      have e1 := pw_le_pw (Γ := D) (two*pw p k) hit.wk
      have e2 := pw_le_pw_exp (Γ := D) hx.wk.wk (mul_le_mul_left two hit.wk)
      exact le_trans (le_congr (.eqRefl _) reorder ex) (le_trans e1 e2)
    · exact le_trans (le_congr (.eqRefl _) (pw_base_one c) (pw_le_pw c Prf.hyp0)) pos.wk.wk
  · exact le_congr (iteZ (failLe pk.wk xr.wk Prf.hyp0) (numRead 1 _)).eqSymm (.eqRefl _) pos.wk

private theorem subProd {m : Nat} (σ : Fin n → PTm m) (f : PR (l+1)) (i : PTm n) (u : Env l n) :
    Syn.subst σ (prodPrefix f i u) = prodPrefix f (Syn.subst σ i) (fun j => Syn.subst σ (u j)) := by
  change app _ _ = app _ _; congr 1; funext j; exact Fin.cases rfl (fun _ => rfl) j

private theorem subPow {m : Nat} (σ : Fin n → PTm m) (x i : PTm n) :
    Syn.subst σ (pw x i) = pw (Syn.subst σ x) (Syn.subst σ i) := subst_ap2 _ _ _ _

private theorem prod_bound (f : PR (l+1)) (i M : PTm n) (u : Env l n)
    (hh : Γ ⊢[PRAAx] Fm.all (le (app f (push (var 0) (fun j => Syn.shift (u j)))) (Syn.shift M))) :
    Γ ⊢[PRAAx] le (prodPrefix f i u) (pw M i) := by
  let P : Fm PTm (n+1) := le (prodPrefix f (var 0) (fun j => Syn.shift (u j))) (pw (Syn.shift M) (var 0))
  have h : Γ ⊢[PRAAx] Fm.all P := by
    refine PRA.qfInd P (le_QF _ _) ?_ ?_
    · simp only [P,subst_le,subProd,subPow,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact le_congr (prodZero _ _).eqSymm (pw_zero _).eqSymm (le_refl _)
    · simp only [P,subst_le,subProd,subPow,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      exact le_congr (prodNext _ _ _).eqSymm (pw_succ _ _).eqSymm
        (Common.mul_le_mul (show P :: Γ.map Fm.shift ⊢[PRAAx] P from Prf.hyp0) hh.allOpen.wk)
  simpa only [P,subst_le,subProd,subPow,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE i

private theorem prime_bound (p : PTm n) (u : Env 5 n) (hx : Γ ⊢[PRAAx] le one (u 4)) :
    Γ ⊢[PRAAx] le (terms primeRow (push p u)) (pw (cap (u 4)) (ylog (u 4))) := by
  let x := u 4
  let test : E pctx := call primeCode [v "p"]
  let inner : E pctx := prodTo "j" (call logCode [v "x"]) cell
  let env := push p u
  have rd : reads (Γ := Γ) inner env (prodPrefix (program _ cell) (ylog x) env) :=
    prodRead _ _ _ _ _ (call1 logCode (PRA.proj 5 _))
  have hh : Γ ⊢[PRAAx] Fm.all (le (app (program _ cell) (push (var 0) (fun j => Syn.shift (env j))))
      (Syn.shift (cap x))) := by
    apply Prf.allI
    have eq : (fun j => Syn.shift (env j)) = push (Syn.shift p) (fun j => Syn.shift (u j)) := by
      funext j; exact Fin.cases rfl (fun _ => rfl) j
    have hx' : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift (u 4)) := by
      simpa [Syn.shift,one] using Order.shift_le hx
    have proof := cell_bound (var 0) (Syn.shift p) (fun j => Syn.shift (u j)) hx'
    have capShift : Syn.shift (cap x) = cap (Syn.shift x) := by
      simp [Syn.shift,cap,two,one]
    apply le_congr _ _ proof
    · apply congrApp
      intro j
      fin_cases j <;> exact Prf.eqRefl _
    · rw [capShift]
      exact Prf.eqRefl _
  refine .orE (zero_or_succ (terms test env)) ?_ ?_
  · exact le_congr (iteZ (b := inner) Prf.hyp0 (numRead 1 _)).eqSymm (.eqRefl _)
      (pw_one_le (pw_one_le hx.wk _) _)
  · exact le_congr (iteS (c := (1 : E pctx)) Prf.hyp0 rd.wk).eqSymm (.eqRefl _)
      (prod_bound _ _ _ _ hh.wk)

/-- Bound the original five-argument primeProduct without even reading primality. -/
theorem prime_product_cap (d H a b x : PTm n) (hx : Γ ⊢[PRAAx] le one x) : Γ ⊢[PRAAx]
    le (app primeProduct (five d H a b x)) (total x) := by
  let u := five d H a b x
  have rd : Γ ⊢[PRAAx] app primeProduct u ≐ prodPrefix (program _ primeRow) (succ x) u :=
    prodRead _ _ _ _ _ ((exprAdd (PRA.proj 4 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm)
  apply le_congr rd.eqSymm (.eqRefl _)
  apply prod_bound
  apply Prf.allI
  have hx' : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift x) := by simpa [Syn.shift,one] using Order.shift_le hx
  have proof := prime_bound (var 0) (fun j => Syn.shift (u j)) hx'
  have boundShift : Syn.shift (pw (cap x) (ylog x)) = pw (cap (Syn.shift x)) (ylog (Syn.shift x)) := by
    simp only [Syn.shift,subPow,cap,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero]
    rfl
  exact boundShift.symm ▸ proof

#print axioms prime_product_cap
end GRHPort.ProductBound
