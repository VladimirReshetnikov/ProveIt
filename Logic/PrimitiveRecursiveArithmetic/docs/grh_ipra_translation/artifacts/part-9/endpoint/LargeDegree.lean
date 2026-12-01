import ProductBound
import LogFloor

namespace GRHPort.LargeDegree
open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage RiemannIPRA
open GRHPort.Scan GRHPort.StockFermat GRHPort.ProductBound GRHPort.Compiler
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
variable {n : Nat} {Γ : List (Fm PTm n)}

private theorem one_two : Γ ⊢[PRAAx] le (one : PTm n) two := le_succ_self _
private theorem substPow {m : Nat} (σ : Fin n → PTm m) (x i : PTm n) :
    Syn.subst σ (pw x i) = pw (Syn.subst σ x) (Syn.subst σ i) := subst_ap2 _ _ _ _

theorem exp_ge (x : PTm n) : Γ ⊢[PRAAx] le (succ x) (pw two x) := by
  let G : Fm PTm (n+1) := le (succ (var 0)) (pw two (var 0))
  have all : Γ ⊢[PRAAx] Fm.all G := by
    refine PRA.qfInd G (le_QF _ _) ?_ ?_
    · simp only [G,subst_le,substPow,PTm.subst_succ,PTm.subst_zero,two,one,Syn.subst_var,Syn.inst_zero]
      exact le_congr (.eqRefl _) (pw_zero _).eqSymm (le_refl _)
    · simp only [G,subst_le,substPow,PTm.subst_succ,PTm.subst_zero,two,one,Syn.subst_var,Syn.repl_zero]
      let C := G :: Γ.map Fm.shift
      let i : PTm (n+1) := var 0
      have h := Common.add_le_add (show C ⊢[PRAAx] G from Prf.hyp0) (pw_one_le one_two i)
      exact le_congr (succ_eq_add_one (succ i)).eqSymm ((by ipra_ring : C ⊢[PRAAx] pw two i + pw two i ≐ pw two i*two).eqTrans
        (pw_succ _ _).eqSymm) h
  simpa only [G,subst_le,substPow,PTm.subst_succ,PTm.subst_zero,two,one,Syn.subst_var,Syn.inst_zero] using all.allE x

private theorem reflect_exp (a b : PTm n) (hab : Γ ⊢[PRAAx] le (pw two a) (pw two b)) :
    Γ ⊢[PRAAx] le a b := by
  refine .orE (lt_or_le b a) ?_ Prf.hyp0
  let C := lt b a :: Γ
  let v := pw two b
  have c := pw_le_pw_exp (Γ := C) one_two (show C ⊢[PRAAx] le (succ b) a from Prf.hyp0)
  have step : C ⊢[PRAAx] le (succ v) (pw two (succ b)) := by
    exact le_congr (succ_eq_add_one v).eqSymm ((by ipra_ring : C ⊢[PRAAx] v+v ≐ v*two).eqTrans
      (pw_succ _ _).eqSymm) (Common.add_le_add (le_refl v) (pw_one_le one_two b))
  exact not_succ_le_self v _ (le_trans (le_trans step c) hab.wk)

private theorem log_le (x : PTm n) : Γ ⊢[PRAAx] le (ylog x) x := by
  refine .orE (zero_or_succ x) ?_ ?_
  · let C := (x ≐ zero)::Γ
    have c : C ⊢[PRAAx] ylog x ≐ zero :=
      (congrApp logCode (fun _ => Prf.hyp0)).eqTrans GRHPort.LogFloor.logFloorZero
    exact le_congr c.eqSymm Prf.hyp0.eqSymm (le_refl _)
  · let C := (x ≐ succ (pred x))::Γ
    let t := pred x
    have cg : C ⊢[PRAAx] ylog x ≐ ylog (succ t) := congrApp logCode (fun _ => Prf.hyp0)
    have lo := le_congr (powersAgree (Γ := C) two (ylog (succ t))) (.eqRefl _) (GRHPort.LogFloor.logFloorLower t)
    have small := le_trans (le_succ_self (Γ := C) (ylog (succ t))) (exp_ge _)
    exact le_congr cg.eqSymm Prf.hyp0.eqSymm (le_trans small lo)

abbrev quart (x : PTm n) := x*x*x*x
abbrev B (T : PTm n) := two*quart T

/-- A common bit bound for either of the two literal products. -/
theorem absolute_bits (m x T : PTm n) (pos : Γ ⊢[PRAAx] le one x) (size : Γ ⊢[PRAAx] le (succ x) T) :
    Γ ⊢[PRAAx] le (bitsTm m x) (B T) := by
  have xm := le_trans (le_succ_self x) size
  have xm2 := le_trans xm (le_trans (le_succ_self T) (exp_ge T))
  let e := ((two*x)*ylog x)*(succ x)
  have flat : Γ ⊢[PRAAx] total x ≐ pw x e :=
    (pw_pow _ _ _).eqTrans ((pw_pow _ _ _).eqTrans
      (congrAp2 _ (by dsimp [e]; ipra_ring) (.eqRefl _)))
  have h := le_congr (.eqRefl _) flat (prime_product_cap m zero zero one x pos)
  have lo := le_congr (powersAgree (Γ := Γ) two (bitsTm m x)) (.eqRefl _)
    (GRHPort.LogFloor.primeProductFloors (five m zero zero one x)).andE₁
  have ee := Common.mul_le_mul (Common.mul_le_mul (mul_le_mul_left two xm)
    (le_trans (log_le x) xm)) size
  have ehi := le_congr (.eqRefl _) (by dsimp [B,quart]; ipra_ring : Γ ⊢[PRAAx] T*((two*T*T)*T) ≐ B T)
    (mul_le_mul_left T ee)
  have b1 := le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw e xm2)
  exact reflect_exp _ _ (le_trans lo (le_trans h (le_trans b1 (pw_le_pw_exp one_two ehi))))

private theorem fourth (v : PTm n) : Γ ⊢[PRAAx] pw v (num 4) ≐ quart v := by
  refine (pw_succ v (num 3)).eqTrans ((congrMul (pw_succ v (num 2)) (.eqRefl _)).eqTrans ?_)
  refine (congrMul (congrMul (pw_succ v one) (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  exact congrMul (congrMul (congrMul (pw_one v) (.eqRefl _)) (.eqRefl _)) (.eqRefl _)

/-- The literal allowance contains at least 1000(m+1)^4 at height parameter zero. -/
theorem allowance_floor (m y : PTm n) : Γ ⊢[PRAAx]
    le (num 1000 * quart (succ m)) (allowTm m y) := by
  let env := three m zero y
  let a : E ["d","H","n"] := 1+call logCode [2*v "n"]
  let A := terms a env
  have b0 : reads (ctx := ["d","H","n"]) (Γ := Γ) (powE (v "d"+1) 4) env (quart (succ m)) :=
    (call2 powR ((exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm)
      (numRead 4 _)).eqTrans ((powersAgree _ _).eqTrans (fourth _))
  have b1 : reads (ctx := ["d","H","n"]) (Γ := Γ) (powE (v "H"+2) 2) env (pw two two) :=
    (call2 powR ((exprAdd (PRA.proj 1 _) (numRead 2 _)).eqTrans (zero_add _))
      (numRead 2 _)).eqTrans (powersAgree _ _)
  have b2 : reads (ctx := ["d","H","n"]) (Γ := Γ) (powE a 2) env (pw A two) :=
    (call2 powR (Prf.eqRefl _) (numRead 2 _)).eqTrans (powersAgree _ _)
  have posA : Γ ⊢[PRAAx] le one A :=
    le_congr (.eqRefl _) (exprAdd (numRead 1 _) (Prf.eqRefl _)).eqSymm (le_add_right _ _)
  have rd : Γ ⊢[PRAAx] allowTm m y ≐ (num 1000 * quart (succ m))*(pw two two)*(pw A two) :=
    exprMul (exprMul (exprMul (numRead 1000 _) b0) b1) b2
  have step := Common.mul_le_mul (Common.mul_le_mul (le_refl (Γ := Γ) (num 1000*quart (succ m)))
    (pw_one_le one_two two)) (pw_one_le posA two)
  exact le_congr (by ipra_ring) rd.eqSymm step

/-- At the packet's actual coordinates y=t+100 and m=d+1, every m>=y
forces the literal five-argument excess to vanish. -/
theorem large_degree (d t : PTm n) (hyp : Γ ⊢[PRAAx] le (cutoffTm t) (degreeTm d)) :
    Γ ⊢[PRAAx] app excess (five d zero zero one t) ≐ zero := by
  let y := cutoffTm t
  let m := degreeTm d
  let T := two*(succ m)
  have p100 : Γ ⊢[PRAAx] le (one : PTm n) (num 100) := le_of_eq_add (d := num 99) (by ipra_ring)
  have py : Γ ⊢[PRAAx] le one y := le_trans p100 (le_add_left _ _)
  have mx : Γ ⊢[PRAAx] le (succ (two*y)) T := by
    have cp := Common.add_le_add (mul_le_mul_left two hyp) (le_refl one)
    exact le_trans (le_congr (succ_eq_add_one _).eqSymm (.eqRefl _) cp)
      (le_of_eq_add (d := one) (by dsimp [T,m,degreeTm]; ipra_ring))
  have ylo : Γ ⊢[PRAAx] le y (two*y) :=
    le_congr (one_mul y) (.eqRefl _) (mul_le_mul_right y one_two)
  have near := absolute_bits m y T py (le_trans (Order.lt_succ_of_le ylo) mx)
  have far := absolute_bits m (two*y) T (le_trans py ylo) mx
  let a := hiTm d t
  let b := loTm d t
  let D := gapTm a b
  have gap : Γ ⊢[PRAAx] le D (B T + (B T+B T)) :=
    Common.add_le_add (le_trans (Common.monus_le_self _ _) far)
      (le_trans (Common.monus_le_self _ _) (Common.add_le_add near near))
  have reserve : Γ ⊢[PRAAx] le (B T + (B T+B T)) (num 1000*quart (succ m)) :=
    le_of_eq_add (d := num 904*quart (succ m)) (by dsimp [B,quart,T]; ipra_ring)
  have bd := le_trans gap (le_trans reserve (allowance_floor m y))
  have ds := Common.mul_le_mul bd bd
  have rhs := mul_le_mul_right ((budgetTm d t)*(budgetTm d t)) py
  have sol := le_trans ds (le_congr (one_mul _) (.eqRefl _) rhs)
  exact (readExcess d t).eqTrans sol

abbrev slice_formula : Fm PTm 2 :=
  le (cutoffTm (var 0)) (degreeTm (var 1)) ⟶
    app excess (five (var 1) zero zero one (var 0)) ≐ zero

theorem large_degree_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2 slice_formula :=
  closeUniv 2 (Prf.impI (large_degree _ _ Prf.hyp0))

abbrev small_family : Fm PTm 0 := Fm.all (Fm.all
  (lt (degreeTm (var 1)) (cutoffTm (var 0)) ⟶
   RHHierarchy.atom excess (var 1) zero zero one (var 0)))

theorem bounded_degree_equiv : ([] : List (Fm PTm 0)) ⊢[PRAAx]
    (RiemannIPRA.GRH ⟶ small_family) ⋏ (small_family ⟶ RiemannIPRA.GRH) := by
  apply Prf.andI
  · apply Prf.impI
    apply Prf.allI
    apply Prf.allI
    apply Prf.impI
    exact (Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := RiemannIPRA.GRH)).allOpen.allOpen.wk
  · apply Prf.impI
    apply Prf.allI
    apply Prf.allI
    let m := degreeTm (var 1 : PTm 2)
    let y := cutoffTm (var 0 : PTm 2)
    refine .orE (lt_or_le m y) ?_ ?_
    · exact .impE ((Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := small_family)).allOpen.allOpen.wk) Prf.hyp0
    · exact large_degree (var 1) (var 0) Prf.hyp0

abbrev ell (X : PTm n) := succ (ylog X)
abbrev sq (v : PTm n) := v*v
abbrev cost (m : PTm n) := (num 1000*quart (succ m))*num 4

private theorem width (x X m : PTm n) (px : Γ ⊢[PRAAx] le one x) (h : Γ ⊢[PRAAx] le x X) :
    Γ ⊢[PRAAx] le (bitsTm m x) (two*X*(succ X)*sq (ell X)) := by
  let e := ((two*x)*ylog x)*(succ x)
  have flat : Γ ⊢[PRAAx] total x ≐ pw x e :=
    (pw_pow _ _ _).eqTrans ((pw_pow _ _ _).eqTrans (congrAp2 _ (by dsimp [e]; ipra_ring) (.eqRefl _)))
  have ub := le_congr (.eqRefl _) flat (prime_product_cap m zero zero one x px)
  have xupp := le_trans h (le_trans (le_succ_self X)
    (le_congr (.eqRefl _) (powersAgree two (ell X)) (GRHPort.LogFloor.logFloorUpper X)))
  have xv : Γ ⊢[PRAAx] x ≐ succ (monus x one) := (eq_add_of_le px).eqTrans (by ipra_ring)
  have la : Γ ⊢[PRAAx] ylog x ≐ ylog (succ (monus x one)) := congrApp _ (fun _ => xv)
  have xlow := le_congr ((powersAgree two (ylog (succ (monus x one)))).eqTrans
    (congrAp2 _ la.eqSymm (.eqRefl _))) xv.eqSymm (GRHPort.LogFloor.logFloorLower _)
  have wa := reflect_exp _ _ (le_trans xlow xupp)
  have ee := Common.mul_le_mul (Common.mul_le_mul (mul_le_mul_left two h) wa) (Order.lt_succ_of_le h)
  have ee' := le_congr (.eqRefl _) (by dsimp [sq]; ipra_ring :
    Γ ⊢[PRAAx] ell X*((two*X*ell X)*succ X) ≐ two*X*(succ X)*sq (ell X))
    (mul_le_mul_left (ell X) ee)
  have b1 := le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw e xupp)
  have lo := le_congr (powersAgree (Γ := Γ) two (bitsTm m x)) (.eqRefl _)
    (GRHPort.LogFloor.primeProductFloors (five m zero zero one x)).andE₁
  exact reflect_exp _ _ (le_trans lo (le_trans ub (le_trans b1 (pw_le_pw_exp one_two ee'))))

private theorem exact_allowance (m y : PTm n) : Γ ⊢[PRAAx]
    allowTm m y ≐ cost m * sq (ell (two*y)) := by
  let env := three m zero y
  have b0 : reads (ctx := ["d","H","n"]) (Γ := Γ) (powE (v "d"+1) 4) env (quart (succ m)) :=
    (call2 powR ((exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm)
      (numRead 4 _)).eqTrans ((powersAgree _ _).eqTrans (fourth _))
  have b1 : reads (ctx := ["d","H","n"]) (Γ := Γ) (powE (v "H"+2) 2) env (num 4) :=
    (call2 powR ((exprAdd (PRA.proj 1 _) (numRead 2 _)).eqTrans (zero_add _))
      (numRead 2 _)).eqTrans ((powersAgree _ _).eqTrans (pw_numeral 2 2))
  let v := ell (two*y)
  have arg : reads (ctx := ["d","H","n"]) (Γ := Γ) (1+call logCode [2*PacketLanguage.v "n"]) env v :=
    (exprAdd (numRead 1 _) (call1 logCode (exprMul (numRead 2 _) (PRA.proj 2 _)))).eqTrans (by change Γ ⊢[PRAAx] one + ylog (two*y) ≐ succ (ylog (two*y)); ipra_ring)
  have b2 : reads (ctx := ["d","H","n"]) (Γ := Γ) (powE (1+call logCode [2*PacketLanguage.v "n"]) 2)
      env (sq v) :=
    (call2 powR arg (numRead 2 _)).eqTrans ((powersAgree _ _).eqTrans ((pw_succ v one).eqTrans
      (congrMul (pw_one _) (.eqRefl _))))
  exact exprMul (exprMul (exprMul (numRead 1000 _) b0) b1) b2

abbrev cubic_test (m y : PTm n) := le ((num 36*num 36)*(y*y*y)) (sq (cost m))

theorem cubic (d t : PTm n) (hyp : Γ ⊢[PRAAx] cubic_test (degreeTm d) (cutoffTm t)) :
    Γ ⊢[PRAAx] app excess (five d zero zero one t) ≐ zero := by
  let y := cutoffTm t
  let m := degreeTm d
  let X := two*y
  let L := ell X
  let a := hiTm d t
  let b := loTm d t
  let D := gapTm a b
  have py : Γ ⊢[PRAAx] le one y := le_trans (le_of_eq_add (d := num 99) (by ipra_ring) :
    Γ ⊢[PRAAx] le (one : PTm n) (num 100)) (le_add_left _ _)
  have yX : Γ ⊢[PRAAx] le y X := le_congr (one_mul y) (.eqRefl _) (mul_le_mul_right y one_two)
  have f := width (Γ := Γ) X X m (le_trans py yX) (le_refl _)
  have g := width (Γ := Γ) y X m py yX
  have b0 := Common.add_le_add (le_trans (Common.monus_le_self a (b+b)) f)
      (le_trans (Common.monus_le_self (b+b) a) (Common.add_le_add g g))
  have Xcap : Γ ⊢[PRAAx] le (succ X) (num 3*y) :=
    le_congr (succ_eq_add_one X).eqSymm (by dsimp [X]; ipra_ring) (Common.add_le_add (le_refl X) py)
  have b1 := Common.mul_le_mul (Common.mul_le_mul (le_refl (two*X)) Xcap) (le_refl (sq L))
  have b2 : Γ ⊢[PRAAx] le D (num 36*y*y*sq L) := le_trans b0
    (le_congr (.eqRefl _) (by dsimp [X]; ipra_ring) (Common.add_le_add b1 (Common.add_le_add b1 b1)))
  have hyp' := mul_le_mul_right (y*sq (sq L)) hyp
  have reserve : Γ ⊢[PRAAx] le ((num 36*y*y*sq L)*(num 36*y*y*sq L))
      (y*(allowTm m y*allowTm m y)) := by
    have ah := exact_allowance (Γ := Γ) m y
    apply le_congr _ _ hyp'
    · dsimp only [sq, cubic_test, y, L, X]; ipra_ring
    · refine (by dsimp only [sq, m, y]; ipra_ring :
        Γ ⊢[PRAAx] sq (cost (degreeTm d))*(y*sq (sq L)) ≐ y*((cost m*sq L)*(cost m*sq L))).eqTrans ?_
      exact congrMul (.eqRefl _) (congrMul ah.eqSymm ah.eqSymm)
  exact (readExcess d t).eqTrans (le_trans (Common.mul_le_mul b2 b2) reserve)

abbrev cubic_matrix : Fm PTm 2 :=
  cubic_test (degreeTm (var 1)) (cutoffTm (var 0)) ⟶
    RHHierarchy.atom excess (var 1) zero zero one (var 0)

theorem cubic_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2 cubic_matrix :=
  closeUniv 2 (Prf.impI (cubic _ _ Prf.hyp0))

abbrev remaining : Fm PTm 0 := Fm.all (Fm.all (
  (lt (sq (cost (degreeTm (var 1)))) ((num 36*num 36)*(cutoffTm (var 0)*cutoffTm (var 0)*cutoffTm (var 0)))) ⟶
  RHHierarchy.atom excess (var 1) zero zero one (var 0)))

theorem remaining_equiv : ([] : List (Fm PTm 0)) ⊢[PRAAx]
    (RiemannIPRA.GRH ⟶ remaining) ⋏ (remaining ⟶ RiemannIPRA.GRH) := by
  apply Prf.andI
  · apply Prf.impI
    apply Prf.allI
    apply Prf.allI
    apply Prf.impI
    exact (Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := RiemannIPRA.GRH)).allOpen.allOpen.wk
  · apply Prf.impI
    apply Prf.allI
    apply Prf.allI
    let m := degreeTm (var 1 : PTm 2)
    let y := cutoffTm (var 0 : PTm 2)
    refine .orE (lt_or_le (sq (cost m)) ((num 36*num 36)*(y*y*y))) ?_ ?_
    · exact .impE ((Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := remaining)).allOpen.allOpen.wk) Prf.hyp0
    · exact cubic (var 1) (var 0) Prf.hyp0

#print axioms remaining_equiv
#print axioms cubic
#print axioms cubic_closed

#print axioms bounded_degree_equiv
#print axioms absolute_bits
#print axioms allowance_floor
#print axioms large_degree
#print axioms large_degree_closed
end GRHPort.LargeDegree
