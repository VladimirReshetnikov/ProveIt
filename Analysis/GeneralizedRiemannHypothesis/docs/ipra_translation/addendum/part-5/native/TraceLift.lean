import FrobeniusReduction
namespace GRHPort.TraceLift
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus)
open GRHPort.Scan GRHPort.Division GRHPort.VariableWord GRHPort.ExponentDescent
open GRHPort.PacketIntersection GRHPort.PacketEdges
open scoped Fm
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev one : PTm n := num 1

private theorem smallRem (x p : PTm n) (h : Prf PRAAx Γ (le (succ x) p)) :
    Prf PRAAx Γ (R x p ≐ x) :=
  (witness x p zero x ((zero_add _).eqSymm.eqTrans (congrAdd (zero_mul _).eqSymm (.eqRefl _))) h).andE₂

private theorem plusMultiple (v x s : PTm n) :
    Prf PRAAx Γ (R (v*succ s+x) (succ s) ≐ R x (succ s)) := by
  let p := succ s
  have e := euclidean (Γ := Γ) x s
  have eq := (congrAdd (Prf.eqRefl (v*p)) e.andE₁).eqTrans
    ((add_assoc _ _ _).eqSymm.eqTrans (congrAdd (add_mul _ _ _).eqSymm (.eqRefl _)))
  exact (divideWitness _ s (v+Q x p) (R x p) eq e.andE₂).andE₂

private theorem strip (t u v x s : PTm n) (inv : Prf PRAAx Γ (t*u ≐ v*succ s+one)) :
    Prf PRAAx Γ (R ((t*x)*u) (succ s) ≐ R x (succ s)) := by
  have a : Prf PRAAx Γ ((t*x)*u ≐ (t*u)*x) :=
    (mul_assoc _ _ _).eqTrans ((congrMul (.eqRefl _) (mul_comm _ _)).eqTrans (mul_assoc _ _ _).eqSymm)
  have c : Prf PRAAx Γ ((v*succ s)*x ≐ (v*x)*succ s) :=
    (mul_assoc _ _ _).eqTrans ((congrMul (.eqRefl _) (mul_comm _ _)).eqTrans (mul_assoc _ _ _).eqSymm)
  have b := a.eqTrans ((congrMul inv (.eqRefl _)).eqTrans
    ((add_mul _ _ _).eqTrans (congrAdd c (one_mul _))))
  exact (cgR b (.eqRefl _)).eqTrans (plusMultiple _ _ _)

theorem unitCancel (t u v x y s : PTm n) (inv : Prf PRAAx Γ (t*u ≐ v*succ s+one))
    (eq : Prf PRAAx Γ (R (t*x) (succ s) ≐ R (t*y) (succ s))) :
    Prf PRAAx Γ (R x (succ s) ≐ R y (succ s)) := by
  have mid := cgR (congrMul eq (Prf.eqRefl u)) (Prf.eqRefl (succ s))
  exact (strip t u v x s inv).eqSymm.eqTrans ((mulReduce (t*x) u s).eqTrans
    (mid.eqTrans ((mulReduce (t*y) u s).eqSymm.eqTrans (strip t u v y s inv))))

private theorem complementInverse (d k s : PTm n)
    (prod : Prf PRAAx Γ (succ k*d ≐ succ s)) :
    Prf PRAAx Γ (succ k*monus (modulus s) d ≐ k*modulus s+one) := by
  let t := succ k
  let p := modulus s
  let L := succ s
  let u := monus p d
  have le1 : Prf PRAAx Γ (le one t) := (succ_monus_succ _ _).eqTrans (zero_le _)
  have dL := le_congr (one_mul _) prod (mul_le_mul_right d le1)
  have sum := eq_add_of_le (le_trans dL (le_succ_self L))
  have left : Prf PRAAx Γ (t*u+L ≐ t*p) :=
    (congrAdd (.eqRefl _) prod.eqSymm).eqTrans
      ((mul_add t u d).eqSymm.eqTrans (congrMul (.eqRefl _) ((add_comm _ _).eqTrans sum.eqSymm)))
  have oneL : Prf PRAAx Γ (one+L ≐ p) := (succ_add _ _).eqTrans (congrSucc (zero_add _))
  have right : Prf PRAAx Γ ((k*p+one)+L ≐ t*p) :=
    (add_assoc _ _ _).eqTrans ((congrAdd (.eqRefl _) oneL).eqTrans (succ_mul _ _).eqSymm)
  exact (add_monus _ _).eqSymm.eqTrans
    ((congrMonus (left.eqTrans right.eqSymm) (.eqRefl L)).eqTrans (add_monus _ _))

/-- Convert the single scalar trace congruence into the desired integer
    packet count. No primality or field-cancellation axiom is assumed. -/
theorem traceToCount (s h d k : PTm n) (prod : Prf PRAAx Γ (succ k*d ≐ succ s))
    (trace : Prf PRAAx Γ (R (succ k*packet s h) (modulus s) ≐ R (succ k*d) (modulus s))) :
    Prf PRAAx Γ (packet s h ≐ d) := by
  let p := modulus s
  let t := succ k
  let c := packet s h
  have h1 : Prf PRAAx Γ (le one t) := (succ_monus_succ _ _).eqTrans (zero_le _)
  have dL := le_congr (one_mul _) prod (mul_le_mul_right d h1)
  have clt : Prf PRAAx Γ (le (succ c) p) := (succ_monus_succ _ _).eqTrans (packetNonzeroBudget s h)
  have dlt : Prf PRAAx Γ (le (succ d) p) := (succ_monus_succ _ _).eqTrans dL
  have eq := unitCancel t (monus p d) k c d (succ s) (complementInverse d k s prod) trace
  exact (smallRem c p clt).eqSymm.eqTrans (eq.eqTrans (smallRem d p dlt))

#print axioms unitCancel
#print axioms traceToCount
end GRHPort.TraceLift
