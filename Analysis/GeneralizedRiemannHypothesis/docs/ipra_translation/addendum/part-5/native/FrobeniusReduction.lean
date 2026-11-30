import OneDegree
namespace GRHPort.FrobeniusReduction
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus)
open GRHPort.Scan GRHPort.Division GRHPort.VariableWord
open GRHPort.ExponentDescent GRHPort.PowerCriterion GRHPort.RootIndicator
open GRHPort.PacketIntersection GRHPort.PacketEdges
open scoped Fm
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev one : PTm n := num 1

theorem translateExponent (b i j k s : PTm n) (h : Prf PRAAx Γ (val b i s ≐ val b j s)) :
    Prf PRAAx Γ (val b (i+k) s ≐ val b (j+k) s) := by
  have norm (e : PTm n) : Prf PRAAx Γ (val b (e+k) s ≐ R (val b e s * power b k) (modulus s)) :=
    (cgR (powerAdd _ _ _) (.eqRefl _)).eqTrans (mulReduce _ _ _)
  exact (norm i).eqTrans ((cgR (congrMul h (.eqRefl _)) (.eqRefl _)).eqTrans (norm j).eqSymm)

abbrev frob (b L s : PTm n) := val b (succ L) s ≐ val b one s

/-- From b^(L+1)=b and b^(h+1)=1 deduce b^L=1, without a field inverse. -/
theorem torsionPeriod (b L h s : PTm n) (f : Prf PRAAx Γ (frob b L s))
    (hm : Prf PRAAx Γ (root b (succ h) s)) : Prf PRAAx Γ (root b L s) := by
  have e : Prf PRAAx Γ (succ h+L ≐ succ L+h) :=
    (add_comm _ _).eqTrans ((add_succ _ _).eqTrans (succ_add _ _).eqSymm)
  have o : Prf PRAAx Γ (one+h ≐ succ h) := (succ_add _ _).eqTrans (congrSucc (zero_add _))
  exact (absorb b (succ h) L s hm).eqSymm.eqTrans ((expCongr b s e).eqTrans
    ((translateExponent b _ _ h s f).eqTrans ((expCongr b s o).eqTrans hm)))

/-- The two signs produced by the repository's Bezout invariant. -/
abbrev signs (m L d A B : PTm n) := (m*A ≐ L*B+d) ⋎ (L*B ≐ m*A+d)
private theorem signRoots (b m L d u v A B s : PTm n)
    (hm : Prf PRAAx Γ (m ≐ d*u)) (hL : Prf PRAAx Γ (L ≐ d*v))
    (cert : Prf PRAAx Γ (signs m L d A B)) :
    Prf PRAAx Γ (Fm.iff (root b m s ⋏ root b L s) (root b d s)) := by
  apply Prf.orE cert
  · exact bezoutRoots _ _ _ _ _ _ _ _ _ hm.wk hL.wk Prf.hyp0
  · have swapped := bezoutRoots b L m d v u B A s hL.wk hm.wk Prf.hyp0
    exact .andI (.impI (Prf.impE swapped.andE₁.wk (.andI Prf.hyp0.andE₂ Prf.hyp0.andE₁)))
      (.impI (.andI (Prf.impE swapped.andE₂.wk Prf.hyp0).andE₂ (Prf.impE swapped.andE₂.wk Prf.hyp0).andE₁))

theorem reducedAt (b h L d u v A B s : PTm n) (f : Prf PRAAx Γ (frob b L s))
    (hm : Prf PRAAx Γ (succ h ≐ d*u)) (hL : Prf PRAAx Γ (L ≐ d*v))
    (cert : Prf PRAAx Γ (signs (succ h) L d A B)) :
    Prf PRAAx Γ (Fm.iff (root b (succ h) s) (root b d s)) := by
  have e := signRoots b _ _ _ _ _ _ _ s hm hL cert
  exact .andI (.impI (Prf.impE e.andE₁.wk (.andI Prf.hyp0 (torsionPeriod b L h s f.wk Prf.hyp0))))
    (.impI (Prf.impE e.andE₂.wk Prf.hyp0).andE₁)

private theorem bitIff (x y : PTm n) (e : Prf PRAAx Γ (Fm.iff (x ≐ one) (y ≐ one))) :
    Prf PRAAx Γ (eqb x one ≐ eqb y one) := by
  apply Prf.orE (eq_or_ne x one)
  · exact (eqb_of_eq Prf.hyp0).eqTrans (eqb_of_eq (Prf.impE e.andE₁.wk Prf.hyp0)).eqSymm
  · have no : Prf PRAAx (neg (x ≐ one)::Γ) (neg (y ≐ one)) :=
      .impI (Prf.impE Prf.hyp1 (Prf.impE e.andE₂.wk.wk Prf.hyp0))
    exact (eqb_of_ne Prf.hyp0).eqTrans (eqb_of_ne no).eqSymm

private theorem shiftMul {a b c : PTm n} (h : Prf PRAAx Γ (a ≐ b*c)) :
    Prf PRAAx (Γ.map Fm.shift) (Syn.shift a ≐ Syn.shift b * Syn.shift c) := by
  simpa only [Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_mul] using h.shift
private theorem shiftCert {a b c d e : PTm n} (h : Prf PRAAx Γ (signs a b c d e)) :
    Prf PRAAx (Γ.map Fm.shift) (signs (Syn.shift a) (Syn.shift b) (Syn.shift c) (Syn.shift d) (Syn.shift e)) := by
  simpa only [signs,Fm.shift,Syn.shift,Fm.subst_or,Fm.subst_eq,PTm.subst_mul,PTm.subst_add] using h.shift

/-- Fresh variable a is arbitrary; no range or unit premise on -a is necessary. -/
abbrev frobRow (s L : PTm n) := frob
  (minusResidue (modulus (Syn.shift s)) (Syn.var 0)) (Syn.shift L) (Syn.shift s)

theorem packetReduction (s h L z u v A B : PTm n)
    (f : Prf PRAAx (Γ.map Fm.shift) (frobRow s L))
    (hm : Prf PRAAx Γ (succ h ≐ succ z*u)) (hL : Prf PRAAx Γ (L ≐ succ z*v))
    (cert : Prf PRAAx Γ (signs (succ h) L (succ z) A B)) :
    Prf PRAAx Γ (packet s h ≐ packet s z) := by
  apply Prf.eqTrans (cycloFirstRootSum s h)
  apply Prf.eqTrans _ (cycloFirstRootSum s z).eqSymm
  apply prefixCongr bitSym bitSym (pair s h) (pair s z)
  let C := Γ.map Fm.shift
  let a : PTm (n+1) := Syn.var 0
  let b := minusResidue (modulus (Syn.shift s)) a
  have e := reducedAt b (Syn.shift h) (Syn.shift L) (succ (Syn.shift z))
    _ _ _ _ (Syn.shift s) f (shiftMul hm) (shiftMul hL) (shiftCert cert)
  have pairShift (t : PTm n) : (fun j => Syn.shift (pair s t j)) = pair (Syn.shift s) (Syn.shift t) := by
    funext i; rcases (show i=0 ∨ i=1 by omega) with e|e <;> subst i <;> rfl
  change Prf _ _ (app _ (push a (fun j => Syn.shift (pair s h j))) ≐ app _ (push a (fun j => Syn.shift (pair s z j))))
  rw [pairShift,pairShift]
  exact (readBit (Γ := C) (Syn.shift s) a (Syn.shift h)).eqTrans
    ((bitIff _ _ e).eqTrans (readBit (Syn.shift s) a (Syn.shift z)).eqSymm)

theorem coprimePacket (s h L A B : PTm n)
    (f : Prf PRAAx (Γ.map Fm.shift) (frobRow s L))
    (cert : Prf PRAAx Γ (signs (succ h) L one A B)) : Prf PRAAx Γ (packet s h ≐ one) :=
  (packetReduction s h L zero (succ h) L A B f (one_mul _).eqSymm (one_mul _).eqSymm cert).eqTrans (oneDegree s)

#print axioms torsionPeriod
#print axioms packetReduction
#print axioms coprimePacket
end GRHPort.FrobeniusReduction
