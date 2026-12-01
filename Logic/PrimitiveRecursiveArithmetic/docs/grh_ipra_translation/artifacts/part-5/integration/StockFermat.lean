import ProjectBezout
import IPRADerivations.AnalyticNumberTheory.Fermat

namespace GRHPort.StockFermat
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus)
open GRHPort.Scan GRHPort.VariableWord GRHPort.ExponentDescent GRHPort.PrimeField
open scoped Fm
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev one : PTm n := num 1
private abbrev two : PTm n := num 2

private theorem subPower {m : Nat} (σ : Env n m) (a b : PTm n) :
    Syn.subst σ (power a b) = power (Syn.subst σ a) (Syn.subst σ b) := by
  change app _ _ = app _ _
  congr 1; funext i
  rcases (show i=0 ∨ i=1 by omega) with e|e <;> subst i <;> rfl

private abbrev powInv : Fm PTm 2 :=
  let j : PTm 2 := Syn.var 0
  let x : PTm 2 := Syn.var 1
  power x j ≐ pw x j

/-- The source packet and the arithmetic library use the same power values. -/
theorem powersAgree (x j : PTm n) : Prf PRAAx Γ (power x j ≐ pw x j) := by
  have full : Prf PRAAx [] powInv := by
    apply LeanProofs.IPRA.ind powInv trivial
    · simp only [powInv,Fm.subst_eq,subPower,pw,subst_ap2,Syn.subst_var,Syn.inst_zero,Syn.inst_one]
      exact (powerZ _).eqTrans (pw_zero _).eqSymm
    · simp only [powInv,Fm.subst_eq,subPower,pw,subst_ap2,Syn.subst_var,Syn.repl_zero,repl_one]
      exact (powNext _ _).eqTrans ((congrMul (show Prf PRAAx [powInv] powInv from Prf.hyp0) (.eqRefl _)).eqTrans (pw_succ _ _).eqSymm)
  have out := LeanProofs.IPRA.inst (Γ := Γ) full (pair j x)
  simp only [powInv,Fm.subst_eq,subPower,pw,subst_ap2,Syn.subst_var] at out
  exact out

/-- Division uniqueness identifies the packet and the upstream remainder programs. -/
theorem remaindersAgree (x c : PTm n) :
    Prf PRAAx Γ (GRHPort.Division.R x (succ c) ≐ rem x (succ c)) := by
  have d := div_mod (Γ := Γ) x c
  exact (GRHPort.Division.witness _ _ _ _ (d.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))) d.andE₂).andE₂

private theorem subPrimeBit {m : Nat} (σ : Env n m) (s : PTm n) :
    Syn.subst σ (primeBit s) = primeBit (Syn.subst σ s) := rfl

/-- The actual packet prime code implies the library's universally quantified prime predicate. -/
theorem primeAccepted (s : PTm n) (test : Prf PRAAx Γ (primeBit s ≐ one)) :
    Prf PRAAx Γ (LeanProofs.IPRA.AnalyticNumberTheory.Primes.prime (modulus s)) := by
  apply Prf.andI ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
  apply Prf.allI
  apply Prf.impI; apply Prf.impI; apply Prf.impI
  let w : PTm (n+1) := Syn.var 0
  let z := Syn.shift s
  let p := modulus z
  let i := monus w two
  let Δ := dvd w p :: lt w p :: le two w :: Γ.map Fm.shift
  have hdv : Prf PRAAx Δ (dvd w p) := Prf.hyp0
  have hlt : Prf PRAAx Δ (lt w p) := Prf.hyp1
  have low : Prf PRAAx Δ (le two w) := (show Prf PRAAx (le two w :: Γ.map Fm.shift) (le two w) from Prf.hyp0).wk.wk
  have e : Prf PRAAx Δ (w ≐ modulus i) := (eq_add_of_le low).eqTrans <|
    (succ_add _ _).eqTrans ((congrSucc (succ_add _ _)).eqTrans (congrSucc (congrSucc (zero_add _))))
  have hdv' : Prf PRAAx Δ (dvd (modulus i) p) := (congrAp2 remF (.eqRefl _) e.eqSymm).eqTrans hdv
  have bnd := le_congr (congrSucc e) (.eqRefl _) hlt
  have li := (succ_monus_succ _ _).eqSymm.eqTrans ((succ_monus_succ _ _).eqSymm.eqTrans bnd)
  have htest : Prf PRAAx (Γ.map Fm.shift) (primeBit z ≐ one) := by
    have h := test.shift
    simp only [Fm.shift,Fm.subst_eq,subPrimeBit,one,PTm.subst_num] at h
    exact h
  exact succ_ne_zero' _ (htest.wk.wk.wk.eqSymm.eqTrans (properDivisorRejected _ _ _ li (eq_of_dvd hdv')))

/-- Fermat at every packet residue, from the accepted prime bit alone. -/
theorem packetFrobenius (x s : PTm n) (test : Prf PRAAx Γ (primeBit s ≐ one)) :
    Prf PRAAx Γ (FrobeniusReduction.frob x (succ s) s) := by
  let p := modulus s
  have f := LeanProofs.IPRA.AnalyticNumberTheory.Fermat.fermat_at (primeAccepted s test) x
  exact (cgR (powersAgree x p) (.eqRefl _)).eqTrans <|
    (remaindersAgree (pw x p) (succ s)).eqTrans <| f.eqTrans <|
    (remaindersAgree x (succ s)).eqSymm.eqTrans (cgR ((powersAgree x one).eqTrans (pw_one x)).eqSymm (.eqRefl _))

/-- A canonical multiplicative inverse for every positive representative below the prime. -/
theorem canonicalInverseAtPrime (s z : PTm n) (test : Prf PRAAx Γ (primeBit s ≐ one))
    (range : Prf PRAAx Γ (le (succ (succ z)) (modulus s))) :
    Prf PRAAx Γ (GRHPort.Division.R ((succ z)*power (succ z) s) (modulus s) ≐ one) := by
  let p := modulus s
  let x := succ z
  let a := Bezout.cur one zero (succ p) x p
  let b := Bezout.cur zero one (succ p) x p
  have hd := ProjectBezout.gcdAtPrime s z test range
  have signed : Prf PRAAx Γ (FrobeniusReduction.signs x p one a b) :=
    .orE (ProjectBezout.stockSigns x p)
      (.orI₁ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) hd.wk)))
      (.orI₂ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) hd.wk)))
  exact fermatInverse _ _ _ _ (packetFrobenius x s test) signed

#print axioms canonicalInverseAtPrime
#print axioms powersAgree
#print axioms remaindersAgree
#print axioms primeAccepted
#print axioms packetFrobenius
end GRHPort.StockFermat
