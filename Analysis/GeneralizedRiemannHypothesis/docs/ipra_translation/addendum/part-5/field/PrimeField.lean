import TraceLift
import GeometricFilter
namespace GRHPort.PrimeField
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan GRHPort.Division GRHPort.VariableWord GRHPort.ExponentDescent
open GRHPort.FrobeniusReduction GRHPort.GeometricFilter GRHPort.BoolElim
open scoped Fm
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev one : PTm n := num 1
abbrev primeBit (s : PTm n) := app primeCode (fun _ => modulus s)
private abbrev body : E ["i","p"] := eqB (eqB (modE (v "p") (v "i"+2)) 0) 0

/-- The accepted trial-division predicate excludes each supplied proper divisor. -/
theorem properDivisorRejected (s i q : PTm n) (lte : Prf PRAAx Γ (le (succ i) s))
    (divides : Prf PRAAx Γ (modulus s ≐ modulus i*q)) : Prf PRAAx Γ (primeBit s ≐ zero) := by
  let p := modulus s
  let e := modulus i
  let ρ : Env 1 n := fun _ => p
  let σ := push i ρ
  have hd : reads (Γ := Γ) (v "i"+2 : E ["i","p"]) σ e :=
    (exprAdd (PRA.proj 0 σ) (numRead 2 σ)).eqTrans <| (add_succ _ _).eqTrans <|
      congrSucc ((add_succ _ _).eqTrans (congrSucc (add_zero _)))
  have hv := (witness p e q zero ((divides.eqTrans (mul_comm _ _)).eqTrans (add_zero _).eqSymm)
    ((succ_monus_succ _ _).eqTrans (zero_le _))).andE₂
  have hmod : reads (Γ := Γ) (modE (v "p") (v "i"+2) : E ["i","p"]) σ zero :=
    (remainderRead (PRA.proj 1 σ) hd).eqTrans hv
  have row : reads (Γ := Γ) body σ zero := unequalSZ (equalZeros hmod (numRead 0 σ)) (numRead 0 σ)
  have bound : reads (Γ := Γ) (v "p" - 2 : E ["p"]) ρ s :=
    (exprSub (PRA.proj 0 ρ) (numRead 2 ρ)).eqTrans <| (succ_monus_succ _ _).eqTrans <|
      (succ_monus_succ _ _).eqTrans (monus_zero _)
  have all : reads (Γ := Γ) (allTo "i" (v "p"-2) body) ρ zero :=
    (ofBound (allProgram (program _ body)) _ ρ _ bound).eqTrans (allZeroWitness _ _ _ ρ lte row)
  exact (exprMul (Prf.eqRefl (terms (leB 2 (v "p") : E ["p"]) ρ)) all).eqTrans (mul_zero _)

private theorem remOne (s : PTm n) : Prf PRAAx Γ (R one (modulus s) ≐ one) :=
  (witness one (modulus s) zero one ((zero_add one).eqSymm.eqTrans (congrAdd (zero_mul _).eqSymm (.eqRefl _)))
    ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))).andE₂

private theorem mkInv (z a b s : PTm n) (h : Prf PRAAx Γ (z*a ≐ b*modulus s+one))
    (f : Prf PRAAx Γ (frob z (succ s) s)) : Prf PRAAx Γ (R (z*power z s) (modulus s) ≐ one) := by
  let p := modulus s
  have eq : Prf PRAAx Γ (R (z*power z (succ s)) p ≐ R (z*one) p) :=
    (cgR ((mul_comm _ _).eqTrans (powNext _ _).eqSymm) (.eqRefl _)).eqTrans <|
    f.eqTrans (cgR ((powNext z zero).eqTrans ((congrMul (powerZ _) (.eqRefl _)).eqTrans (mul_comm _ _))) (.eqRefl _))
  have out := TraceLift.unitCancel _ _ _ _ _ (succ s) h eq
  exact (cgR ((mul_comm _ _).eqTrans (powNext _ _).eqSymm) (.eqRefl _)).eqTrans (out.eqTrans (remOne _))

private abbrev compCoeff (a s : PTm n) := monus (modulus s) (R a (modulus s))

/-- The signed certificate produces one of two explicit coefficient inverses. -/
theorem bezoutUnits (z a b s : PTm n) (cert : Prf PRAAx Γ (signs z (modulus s) one a b)) :
    Prf PRAAx Γ ((R (z*a) (modulus s) ≐ one) ⋎ (R (z*compCoeff a s) (modulus s) ≐ one)) := by
  let p := modulus s
  refine Prf.orE cert ?_ ?_
  · apply Prf.orI₁
    have h : Prf PRAAx ((z*a ≐ p*b+one)::Γ) (z*a ≐ p*b+one) := Prf.hyp0
    exact (witness _ _ b one (h.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _)))
      ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))).andE₂
  apply Prf.orI₂
  let Δ := (p*b ≐ z*a+one)::Γ
  have rev : Prf PRAAx Δ (p*b ≐ z*a+one) := Prf.hyp0
  -- The negative sign gives z*(p−(a mod p)) congruent to one.
  let u := R a p
  let v := monus p u
  have eu := euclidean (Γ := Δ) a (succ s)
  have hup := le_trans (le_succ_self u) eu.andE₂
  have sum := eq_add_of_le hup
  have av : Prf PRAAx Δ (a+v ≐ succ (GRHPort.Division.Q a p)*p) :=
    (congrAdd eu.andE₁ (.eqRefl v)).eqTrans <| (add_assoc _ _ _).eqTrans <|
    (congrAdd (.eqRefl _) sum.eqSymm).eqTrans (succ_mul _ _).eqSymm
  let K := z*succ (GRHPort.Division.Q a p)
  have rel : Prf PRAAx Δ (z*a+z*v ≐ K*p) :=
    (mul_add _ _ _).eqSymm.eqTrans ((congrMul (.eqRefl z) av).eqTrans (mul_assoc _ _ _).eqSymm)
  have whole : Prf PRAAx Δ (b*p+z*v ≐ K*p+one) :=
    (congrAdd ((mul_comm _ _).eqTrans rev) (.eqRefl _)).eqTrans <|
    (add_assoc _ _ _).eqTrans <| (congrAdd (.eqRefl _) (add_comm _ _)).eqTrans <|
    (add_assoc _ _ _).eqSymm.eqTrans (congrAdd rel (.eqRefl _))
  have inv : Prf PRAAx Δ (R (z*v) p ≐ one) := by
    let k := GRHPort.Division.Q (z*v) p
    let r := R (z*v) p
    have qz := euclidean (Γ := Δ) (z*v) (succ s)
    have den : Prf PRAAx Δ (K*p+one ≐ (b+k)*p+r) := whole.eqSymm.eqTrans <|
      (congrAdd (.eqRefl _) qz.andE₁).eqTrans <| (add_assoc _ _ _).eqSymm.eqTrans <|
      congrAdd (add_mul _ _ _).eqSymm (.eqRefl _)
    have hsmall : Prf PRAAx Δ (le (succ one) p) := (succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _))
    exact (witness _ p (b+k) r den qz.andE₂).andE₂.eqSymm.eqTrans (witness _ p K one (.eqRefl _) hsmall).andE₂
  exact inv

/-- Turn either natural-number sign of Bezout into the canonical Fermat inverse. -/
theorem fermatInverse (z a b s : PTm n) (f : Prf PRAAx Γ (frob z (succ s) s))
    (cert : Prf PRAAx Γ (signs z (modulus s) one a b)) :
    Prf PRAAx Γ (R (z*power z s) (modulus s) ≐ one) := by
  let p := modulus s
  have lift (v : PTm n) : Prf PRAAx ((R (z*v) p ≐ one)::Γ) (R (z*power z s) p ≐ one) := by
    have eq := (euclidean (Γ := (R (z*v) p ≐ one)::Γ) (z*v) (succ s)).andE₁
    exact mkInv _ _ _ _ (eq.eqTrans (congrAdd (.eqRefl _) Prf.hyp0)) f.wk
  exact .orE (bezoutUnits _ _ _ _ cert) (lift a) (lift (compCoeff a s))

/-- An accepted literal prime code forces a common divisor of a nonzero
    smaller input and p to equal one. Both quotient witnesses may be zero. -/
theorem commonDivisorOne (s z d u v : PTm n)
    (pr : Prf PRAAx Γ (primeBit s ≐ one)) (ltz : Prf PRAAx Γ (le (succ (succ z)) (modulus s)))
    (dz : Prf PRAAx Γ (succ z ≐ d*u)) (dp : Prf PRAAx Γ (modulus s ≐ d*v)) :
    Prf PRAAx Γ (d ≐ one) := by
  have dle : Prf PRAAx Γ (le d (succ z)) := by
    refine Prf.orE (zero_or_succ u) ?_ ?_
    · exact succ_ne_zero' _ (dz.wk.eqTrans ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _)))
    · let Δ := (u ≐ succ (pred u))::Γ
      have eu : Prf PRAAx Δ (u ≐ succ (pred u)) := Prf.hyp0
      have pos : Prf PRAAx Δ (le one u) := le_congr (.eqRefl _) eu.eqSymm ((succ_monus_succ _ _).eqTrans (zero_le _))
      exact le_congr ((mul_comm _ _).eqTrans (one_mul _)) dz.wk.eqSymm (mul_le_mul_left d pos)
  have dlt : Prf PRAAx Γ (le (succ d) (modulus s)) :=
    le_trans ((succ_monus_succ _ _).eqTrans dle) ltz
  refine Prf.orE (zero_or_succ d) ?_ ?_
  · exact succ_ne_zero' _ (dz.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _)))
  · let Δ := (d ≐ succ (pred d))::Γ
    have ed : Prf PRAAx Δ (d ≐ succ (pred d)) := Prf.hyp0
    refine Prf.orE (zero_or_succ (pred d)) (ed.wk.eqTrans (congrSucc Prf.hyp0)) ?_
    let i := pred (pred d)
    have h := ed.wk.eqTrans (congrSucc (show Prf PRAAx (((pred d) ≐ succ i)::Δ) _ from Prf.hyp0))
    have lb := le_congr (congrSucc h) (.eqRefl _) dlt.wk.wk
    have li := (succ_monus_succ _ _).eqSymm.eqTrans ((succ_monus_succ _ _).eqSymm.eqTrans lb)
    have bad := properDivisorRejected s i v li (dp.wk.wk.eqTrans (congrMul h (.eqRefl v)))
    exact succ_ne_zero' _ (pr.wk.wk.eqSymm.eqTrans bad)

theorem offOneFromEuclid (z j s d u v a b : PTm n)
    (pr : Prf PRAAx Γ (primeBit s ≐ one)) (range : Prf PRAAx Γ (le (succ (succ z)) (modulus s)))
    (dz : Prf PRAAx Γ (succ z ≐ d*u)) (dp : Prf PRAAx Γ (modulus s ≐ d*v))
    (bez : Prf PRAAx Γ (signs (succ z) (modulus s) d a b))
    (f : Prf PRAAx Γ (frob (succ z) (succ s) s)) (rootRow : Prf PRAAx Γ (root (succ (succ z)) j s)) :
    Prf PRAAx Γ (R (geom (succ (succ z)) j) (modulus s) ≐ zero) := by
  have hd := commonDivisorOne _ _ _ _ _ pr range dz dp
  have signed : Prf PRAAx Γ (signs (succ z) (modulus s) one a b) :=
    .orE bez (.orI₁ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) hd.wk)))
      (.orI₂ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) hd.wk)))
  exact geometricOffOne _ _ _ _ rootRow (fermatInverse _ _ _ _ f signed)

/-- The geometric filter uses Euclid alone for the inverse of the base difference. -/
theorem offOneFromBezout (z j s d u v a b : PTm n)
    (pr : Prf PRAAx Γ (primeBit s ≐ one)) (range : Prf PRAAx Γ (le (succ (succ z)) (modulus s)))
    (dz : Prf PRAAx Γ (succ z ≐ d*u)) (dp : Prf PRAAx Γ (modulus s ≐ d*v))
    (bez : Prf PRAAx Γ (signs (succ z) (modulus s) d a b))
    (rootRow : Prf PRAAx Γ (root (succ (succ z)) j s)) :
    Prf PRAAx Γ (R (geom (succ (succ z)) j) (modulus s) ≐ zero) := by
  have hd := commonDivisorOne _ _ _ _ _ pr range dz dp
  have signed : Prf PRAAx Γ (signs (succ z) (modulus s) one a b) :=
    .orE bez (.orI₁ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) hd.wk)))
      (.orI₂ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) hd.wk)))
  exact .orE (bezoutUnits _ _ _ _ signed)
    (geometricOffOne _ _ _ a rootRow.wk Prf.hyp0)
    (geometricOffOne _ _ _ (compCoeff a s) rootRow.wk Prf.hyp0)

#print axioms bezoutUnits
#print axioms offOneFromBezout
#print axioms commonDivisorOne
#print axioms offOneFromEuclid
#print axioms properDivisorRejected
#print axioms fermatInverse
end GRHPort.PrimeField
