import PacketEdges
namespace GRHPort.OneDegree
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan GRHPort.Division GRHPort.FactorWitness
open GRHPort.ExponentDescent GRHPort.RootIndicator GRHPort.PacketIntersection GRHPort.PacketEdges
open scoped Fm
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev one : PTm n := num 1
private abbrev ctx := ["a","t","p","k","d","w"]
private theorem callFive {c : List String} {x : Env c.length n} (f : PR 5)
    {a b c' d e : E c} {A B C D E : PTm n}
    (ha : reads (Γ := Γ) a x A) (hb : reads (Γ := Γ) b x B) (hc : reads (Γ := Γ) c' x C)
    (hd : reads (Γ := Γ) d x D) (he : reads (Γ := Γ) e x E) :
    reads (Γ := Γ) (call f [a,b,c',d,e]) x (app f (five A B C D E)) := by
  refine (PRA.comp f _ _).eqTrans (congrApp f ?_); intro i
  rcases ((by decide : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) i) with t|t|t|t|t <;> subst i <;> assumption
private theorem countRow (x : Env 6 n) (ht : Prf PRAAx Γ (x 1 ≐ zero)) :
    Prf PRAAx Γ (terms fullBody x ≐ app divides (five (x 2) one (x 0) (x 4) (x 5))) := by
  have e : reads (ctx := ctx) (Γ := Γ) (v "t"+1) x one :=
    (exprAdd ((PRA.proj 1 _).eqTrans ht) (numRead 1 _)).eqTrans (zero_add _)
  have irr : reads (ctx := ctx) (Γ := Γ) (call irred [v "p",v "t"+1,v "a"]) x one := by
    refine (PRA.comp irred _ _).eqTrans ((congrApp irred (us := three (x 2) one (x 0)) ?_).eqTrans (irredOne _ _))
    intro i; rcases ((by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i) with t|t|t <;> subst i <;> first | exact e | exact PRA.proj _ _
  exact (exprMul irr (callFive divides (PRA.proj 2 _) e (PRA.proj 0 _) (PRA.proj 4 _) (PRA.proj 5 _))).eqTrans (one_mul _)
private abbrev inner (p k d w : PTm n) := push zero (env4 p k d w)
private theorem innerSame (p k d w j : PTm n) : Prf PRAAx Γ
    (sumPrefix (program _ fullBody) j (inner p k d w) ≐ sumPrefix (program _ fullBody) j (inner p one d w)) := by
  apply prefixCongr
  let X := push (Syn.var 0 : PTm (n+1)) (fun i => Syn.shift (inner p k d w i))
  let Y := push (Syn.var 0 : PTm (n+1)) (fun i => Syn.shift (inner p one d w i))
  have z : Syn.shift (zero : PTm n) = zero := PTm.shift_zero
  have ex : Prf PRAAx (Γ.map Fm.shift) (X 1 ≐ zero) := by change Prf _ _ (Syn.shift zero ≐ zero); rw [z]; exact .eqRefl _
  have ey : Prf PRAAx (Γ.map Fm.shift) (Y 1 ≐ zero) := by change Prf _ _ (Syn.shift zero ≐ zero); rw [z]; exact .eqRefl _
  exact (countRow X ex).eqTrans (countRow Y ey).eqSymm

private theorem headRead (p k d w : PTm n) : Prf PRAAx Γ
    (terms headCount (inner p k d w) ≐ sumPrefix (program _ fullBody) p (inner p k d w)) := by
  let x := inner p k d w
  have e : reads (ctx := ["t","p","k","d","w"]) (Γ := Γ) (v "t"+1) x one :=
    (exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (zero_add _)
  have p1 := (powNext (Γ := Γ) p zero).eqTrans ((congrMul (powerZ _) (.eqRefl _)).eqTrans (one_mul _))
  exact sumRead _ _ _ _ _ ((call2 powR (PRA.proj 1 _) e).eqTrans p1)

theorem factorDegreeOne (p k w : PTm n) :
    Prf PRAAx Γ (app factorSum (env4 p k one w) ≐ headAt p one w) := by
  let x := inner p k one w
  have t : reads (ctx := ["t","p","k","d","w"]) (Γ := Γ) (v "t"+1) x one :=
    (exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (zero_add _)
  have mod1 := (divideWitness (Γ := Γ) k zero k zero
    (((mul_comm _ _).eqTrans (one_mul _)).eqSymm.eqTrans (add_zero _).eqSymm) (le_refl _)).andE₂
  have mask : reads (ctx := ["t","p","k","d","w"]) (Γ := Γ) (eqB (modE (v "k") (v "t"+1)) 0) x one :=
    equalZeros ((remainderRead (PRA.proj 2 _) t).eqTrans mod1) (numRead 0 _)
  have row : Prf PRAAx Γ (terms layer x ≐ terms headCount x) :=
    (exprMul ((exprMul mask t).eqTrans (one_mul _)) (Prf.eqRefl (terms headCount x))).eqTrans (one_mul _)
  exact (factorRead _).eqTrans ((sumNext _ _ _).eqTrans ((congrAdd (sumZero _ _) row).eqTrans
    ((zero_add _).eqTrans ((headRead _ _ _ _).eqTrans
      ((innerSame _ _ _ _ _).eqTrans (headRead p one one w).eqSymm)))))

/-- Every prime-power layer of X-1 has literal exponent one, for every
    base at least two. This includes the explicit k=0 branch. -/
theorem allLayers (s k : PTm n) : Prf PRAAx Γ
    (app rootDegree (six one zero zero one (modulus s) k) ≐ one) := by
  let p := modulus s
  let env := six one zero zero one p k
  have test : reads (Γ := Γ) (leB 2 (v "p") : E ["d","H","u","v","p","k"]) env one :=
    topLe (numRead 2 _) (PRA.proj 4 _) ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
  refine .orE (zero_or_succ k) ?_ ?_
  · exact iteS test.wk (iteS (u := zero) (equalZeros ((PRA.proj 5 _).eqTrans Prf.hyp0) (numRead 0 _)) (PRA.proj 0 _))
  · let C := (k ≐ succ (pred k))::Γ
    have word : reads (ctx := ["d","H","u","v","p","k"]) (Γ := C)
        (call residueWord [v "d",v "H",v "u",v "v",v "p"]) env (succ s) :=
      (callFive _ (PRA.proj 0 _) (PRA.proj 1 _) (PRA.proj 2 _) (PRA.proj 3 _) (PRA.proj 4 _)).eqTrans (residueCyclo zero s)
    apply iteS test.wk
    apply iteZ (unequalSZ (u := pred k) ((PRA.proj 5 env).eqTrans (show Prf PRAAx C (k ≐ succ (pred k)) from Prf.hyp0)) (numRead 0 _))
    refine (PRA.comp factorSum _ _).eqTrans ((congrApp factorSum (us := env4 p k one (succ s)) ?_).eqTrans ?_)
    · intro i; rcases ((by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i) with t|t|t|t <;> subst i <;> first | exact word | exact PRA.proj _ _
    · exact (factorDegreeOne p k (succ s)).eqTrans ((countLinear _ _ _).eqTrans
        ((cycloFirst s zero).eqSymm.eqTrans (oneDegree s)))

#print axioms factorDegreeOne
#print axioms allLayers
end GRHPort.OneDegree
