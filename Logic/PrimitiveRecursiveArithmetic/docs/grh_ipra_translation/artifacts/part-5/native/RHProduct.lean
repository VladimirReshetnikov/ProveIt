import TraceLift
namespace GRHPort.RHProduct
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan GRHPort.Division GRHPort.VariableWord
open GRHPort.ExponentDescent GRHPort.OneDegree RiemannIPRA
open scoped Fm
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
variable {n k l : Nat} {Γ : List (Fm PTm n)}
private abbrev one : PTm n := num 1
private abbrev upEnv (x : Env k n) : Env k (n+1) := fun i => Syn.shift (x i)
private theorem subPrefix {m : Nat} (σ : Env n m) (f : PR (k+1)) (i : PTm n) (x : Env k n) :
    Syn.subst σ (prodPrefix f i x) = prodPrefix f (Syn.subst σ i) (fun j => Syn.subst σ (x j)) := by
  change app _ _ = app _ _; congr 1
  funext a; exact Fin.cases rfl (fun _ => rfl) a
private theorem replShift (t : PTm (n+1)) (x : PTm n) :
    Syn.subst (Syn.repl t) (Syn.shift x) = Syn.shift x := by
  simp [Syn.shift,Syn.subst_subst]

/-- Arbitrary formulas may occur in the undischarged context. The only
    induction formula is equality of the two prefix products. -/
theorem productCongr (f : PR (k+1)) (g : PR (l+1)) (X : Env k n) (Y : Env l n)
    (i : PTm n)
    (row : Prf PRAAx (Γ.map Fm.shift)
        (app f (push (Syn.var 0) (upEnv X)) ≐ app g (push (Syn.var 0) (upEnv Y)))) :
    Prf PRAAx Γ (prodPrefix f i X ≐ prodPrefix g i Y) := by
  let I : Fm PTm (n+1) := prodPrefix f (Syn.var 0) (upEnv X) ≐ prodPrefix g (Syn.var 0) (upEnv Y)
  have ind := PRA.qfInd (Γ := Γ) I (show I.QF from trivial)
  have h0 : Prf PRAAx Γ (I.subst (Syn.inst zero)) := by
    simp only [I,Fm.subst_eq,subPrefix,upEnv,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
    exact (prodZero _ _).eqTrans (prodZero _ _).eqSymm
  have hS : Prf PRAAx (I::Γ.map Fm.shift) (I.subst (Syn.repl (succ (Syn.var 0)))) := by
    simp only [I,Fm.subst_eq,subPrefix,upEnv,Syn.subst_var,Syn.repl_zero,replShift]
    exact (prodNext f _ _).eqTrans ((congrMul (show Prf PRAAx (I::Γ.map Fm.shift) I from Prf.hyp0)
      row.wk).eqTrans (prodNext g _ _).eqSymm)
  have h := (ind h0 hS).allE i
  simpa only [I,Fm.subst_eq,subPrefix,upEnv,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h

private abbrev ctx := ["d","H","u","v","x"]
private abbrev pc := "p"::ctx
private abbrev jc := "j"::pc
private abbrev degree : E jc := call rootDegree [v "d",v "H",v "u",v "v",v "p",v "j"+1]
private abbrev powerGuard : E jc := leB (powE (v "p") (v "j"+1)) (v "x")
private abbrev oldRow : E jc := iteE powerGuard (powE (v "p") degree) 1
private abbrev simpleRow : E jc := iteE powerGuard (v "p") 1
private abbrev oldPrime : E pc := iteE (call primeCode [v "p"]) (prodTo "j" (call logCode [v "x"]) oldRow) 1
private abbrev simplePrime : E pc := iteE (call primeCode [v "p"]) (prodTo "j" (call logCode [v "x"]) simpleRow) 1
private abbrev simple : E ctx := prodTo "p" (v "x"+1) simplePrime
/-- A unary prime-power product. The inner successful row returns p directly. -/
abbrev chebyshev : PR 1 := .comp (program ctx simple)
  (push (numeral 1) (push (numeral 0) (push (numeral 0) (push (numeral 1) (fun _ => .proj 0)))))

private theorem sameIte {c : List String} (q a b z : E c) (e : Env c.length n)
    (eq : Prf PRAAx Γ (terms a e ≐ terms b e)) :
    Prf PRAAx Γ (terms (iteE q a z) e ≐ terms (iteE q b z) e) := by
  let test := terms (call clipR [q]) e
  let other := terms (call isZeroR [q]*z) e
  have lhs (y : E c) : Prf PRAAx Γ (terms (iteE q y z) e ≐ test*terms y e+other) :=
    exprAdd (exprMul (.eqRefl _) (.eqRefl _)) (.eqRefl _)
  exact (lhs a).eqTrans ((congrAdd (congrMul (.eqRefl _) eq) (.eqRefl _)).eqTrans (lhs b).eqSymm)

private theorem innerRow (e : Env jc.length n) (s : PTm n)
    (ep : Prf PRAAx Γ (e 1 ≐ modulus s)) (ed : Prf PRAAx Γ (e 2 ≐ one))
    (eH : Prf PRAAx Γ (e 3 ≐ zero)) (eu : Prf PRAAx Γ (e 4 ≐ zero))
    (ev : Prf PRAAx Γ (e 5 ≐ one)) : Prf PRAAx Γ (terms oldRow e ≐ terms simpleRow e) := by
  let k := e 0 + one
  have deg : Prf PRAAx Γ (terms degree e ≐ one) := by
    refine (PRA.comp rootDegree _ _).eqTrans ((congrApp rootDegree (us := six one zero zero one (modulus s) k) ?_).eqTrans (allLayers s k))
    intro i
    rcases ((by decide : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5) i) with t|t|t|t|t|t <;> subst i <;>
      first | exact (PRA.proj _ _).eqTrans ed | exact (PRA.proj _ _).eqTrans eH | exact (PRA.proj _ _).eqTrans eu |
        exact (PRA.proj _ _).eqTrans ev | exact (PRA.proj _ _).eqTrans ep | exact exprAdd (PRA.proj _ _) (numRead 1 _)
  have p1 := (powNext (Γ := Γ) (e 1) zero).eqTrans ((congrMul (powerZ _) (.eqRefl _)).eqTrans (one_mul _))
  apply sameIte
  exact (call2 powR (PRA.proj 1 _) deg).eqTrans (p1.eqTrans (PRA.proj 1 _).eqSymm)

private theorem eqShift {a b : PTm n} (h : Prf PRAAx Γ (a ≐ b)) :
    Prf PRAAx (Γ.map Fm.shift) (Syn.shift a ≐ Syn.shift b) := h.shift
private theorem innerPrime (e : Env pc.length n) (s : PTm n)
    (ep : Prf PRAAx Γ (e 0 ≐ modulus s)) (ed : Prf PRAAx Γ (e 1 ≐ one))
    (eH : Prf PRAAx Γ (e 2 ≐ zero)) (eu : Prf PRAAx Γ (e 3 ≐ zero))
    (ev : Prf PRAAx Γ (e 4 ≐ one)) :
    Prf PRAAx Γ (terms oldPrime e ≐ terms simplePrime e) := by
  apply sameIte
  let bound : E pc := call logCode [v "x"]
  have prod (f : E jc) := prodRead (Γ := Γ) "j" bound f e (terms bound e) (Prf.eqRefl _)
  apply Prf.eqTrans (prod oldRow)
  apply Prf.eqTrans _ (prod simpleRow).eqSymm
  apply productCongr
  apply innerRow _ (Syn.shift s)
  · exact eqShift ep
  · change Prf _ _ (Syn.shift (e 1) ≐ one)
    simpa only [one,Syn.shift,PTm.subst_num] using eqShift ed
  · change Prf _ _ (Syn.shift (e 2) ≐ zero)
    simpa only [PTm.shift_zero] using eqShift eH
  · change Prf _ _ (Syn.shift (e 3) ≐ zero)
    simpa only [PTm.shift_zero] using eqShift eu
  · change Prf _ _ (Syn.shift (e 4) ≐ one)
    simpa only [one,Syn.shift,PTm.subst_num] using eqShift ev

private theorem primeLow (a : PTm n) (bad : Prf PRAAx Γ (monus (num 2) a ≐ succ (pred (monus (num 2) a)))) :
    Prf PRAAx Γ (app primeCode (fun _ => a) ≐ zero) := by
  let tail : E ["p"] := allTo "i" (v "p"-2) (eqB (eqB (modE (v "p") (v "i"+2)) 0) 0)
  have test : reads (Γ := Γ) (leB 2 (v "p") : E ["p"]) (fun _ => a) zero :=
    failLe (numRead 2 _) (PRA.proj 0 _) bad
  exact (exprMul test (Prf.eqRefl (terms tail (fun _ => a)))).eqTrans (zero_mul _)
private theorem trivialRow (e : Env pc.length n) (small : Prf PRAAx Γ (app primeCode (fun _ => e 0) ≐ zero)) :
    Prf PRAAx Γ (terms oldPrime e ≐ terms simplePrime e) := by
  have z : reads (Γ := Γ) (call primeCode [v "p"] : E pc) e zero := (call1 primeCode (PRA.proj 0 _)).eqTrans small
  exact (iteZ z (numRead 1 _)).eqTrans (iteZ z (numRead 1 _)).eqSymm

private theorem primeRow (e : Env pc.length n)
    (ed : Prf PRAAx Γ (e 1 ≐ one)) (eH : Prf PRAAx Γ (e 2 ≐ zero))
    (eu : Prf PRAAx Γ (e 3 ≐ zero)) (ev : Prf PRAAx Γ (e 4 ≐ one)) :
    Prf PRAAx Γ (terms oldPrime e ≐ terms simplePrime e) := by
  let a := e 0
  let diff := monus (num 2) a
  apply Prf.orE (zero_or_succ diff)
  · -- 2<=a gives a=2+(a-2).
    have hp := eq_add_of_le (show Prf PRAAx ((diff ≐ zero)::Γ) (le (num 2) a) from Prf.hyp0)
    let s := monus a (num 2)
    have twoAdd : Prf PRAAx ((diff ≐ zero)::Γ) (num 2+s ≐ modulus s) :=
      (succ_add _ _).eqTrans (congrSucc ((succ_add _ _).eqTrans (congrSucc (zero_add _))))
    exact innerPrime e s (hp.eqTrans twoAdd) ed.wk eH.wk eu.wk ev.wk
  · exact trivialRow e (primeLow a Prf.hyp0)

theorem primeProductDegreeOne (x : PTm n) :
    Prf PRAAx Γ (app primeProduct (five one zero zero one x) ≐ app chebyshev (fun _ => x)) := by
  let e := five one zero zero one x
  let bound : E ctx := v "x"+1
  have prod (f : E pc) := prodRead (Γ := Γ) "p" bound f e (terms bound e) (Prf.eqRefl _)
  have plain : Prf PRAAx Γ (app chebyshev (fun _ => x) ≐ terms simple e) := by
    refine (PRA.comp _ _ _).eqTrans (congrApp _ ?_); intro i
    rcases ((by decide : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) i) with t|t|t|t|t <;> subst i <;>
      first | exact numRead 1 _ | exact numRead 0 _ | exact PRA.proj 0 _
  apply Prf.eqTrans (prod oldPrime)
  apply Prf.eqTrans _ ((prod simplePrime).eqSymm.eqTrans plain.eqSymm)
  apply productCongr
  apply primeRow
  all_goals first | change Prf _ _ (Syn.shift (zero : PTm n) ≐ zero); rw [PTm.shift_zero]; exact .eqRefl _ |
    change Prf _ _ (Syn.shift (num 1 : PTm n) ≐ num 1); simp only [Syn.shift,PTm.subst_num]; exact .eqRefl _


open GRHPort.Compiler
abbrev chebBits (x : PTm n) := app logCode (fun _ => app chebyshev (fun _ => x))
private theorem bitsEq (x : PTm n) :
    Prf PRAAx Γ (bitsTm (degreeTm zero) x ≐ chebBits x) := by
  let e := GRHPort.Scan.five (degreeTm (zero : PTm n)) zero zero one x
  have orig : Prf PRAAx Γ (GRHPort.Compiler.bitsTm (degreeTm zero) x ≐ app logCode (fun _ => app primeProduct e)) := by
    refine (PRA.comp logCode _ e).eqTrans (congrApp logCode ?_)
    intro i; have hi : i=0 := (by decide : ∀ j : Fin 1, j=0) i
    subst i; refine (PRA.comp primeProduct _ e).eqTrans (congrApp primeProduct ?_)
    intro j; rcases ((by decide : ∀ j : Fin 5, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4) j) with t|t|t|t|t <;> subst j <;> exact PRA.proj _ _
  have deg : Prf PRAAx Γ (app primeProduct e ≐ app primeProduct (GRHPort.Scan.five one zero zero one x)) := by
    apply congrApp; intro j
    rcases ((by decide : ∀ j : Fin 5, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4) j) with t|t|t|t|t <;> subst j <;>
      first | exact zero_add _ | exact .eqRefl _
  exact orig.eqTrans (congrApp logCode (fun _ => deg.eqTrans (primeProductDegreeOne x)))

abbrev ordinaryExcess (t : PTm n) :=
  let N := cutoffTm t
  let g := gapTm (chebBits (num 2*N)) (chebBits N)
  let a := allowTm one N
  monus (g*g) (N*(a*a))

theorem excessRH (t : PTm n) : Prf PRAAx Γ
    (app excess (GRHPort.Scan.five zero zero zero one t) ≐ ordinaryExcess t) := by
  let N := cutoffTm t
  have h := bitsEq (Γ := Γ) (num 2*N)
  have l := bitsEq (Γ := Γ) N
  have gap := congrAdd (congrMonus h (congrAdd l l)) (congrMonus (congrAdd l l) h)
  have a : Prf PRAAx Γ (budgetTm zero t ≐ allowTm one N) := by
    apply congrApp; intro i
    rcases ((by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i) with q|q|q <;> subst i <;>
      first | exact zero_add _ | exact .eqRefl _
  exact (readExcess zero t).eqTrans (congrMonus (congrMul gap gap) (congrMul (.eqRefl N) (congrMul a a)))

abbrev plainRH : Fm PTm 0 := Fm.all (ordinaryExcess (Syn.var 0) ≐ zero)

/-- Both directions with the original literal RH sentence and its degree offset zero. -/
theorem rhEquivalence : Prf PRAAx [] (Fm.iff RiemannIPRA.RH plainRH) := by
  apply Prf.andI
  · apply Prf.impI; apply Prf.allI
    have raw := (show Prf PRAAx [RiemannIPRA.RH] RiemannIPRA.RH from Prf.hyp0).allOpen
    exact (excessRH (Syn.var 0)).eqSymm.eqTrans raw
  · apply Prf.impI; apply Prf.allI
    have clean := (show Prf PRAAx [plainRH] plainRH from Prf.hyp0).allOpen
    exact (excessRH (Syn.var 0)).eqTrans clean

#print axioms primeProductDegreeOne
#print axioms excessRH
#print axioms rhEquivalence
end GRHPort.RHProduct
