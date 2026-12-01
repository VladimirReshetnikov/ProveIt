import ProjectBezout
import StockFermat

namespace GRHPort.ProjectReduction

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (num pred)
open GRHPort.ExponentDescent GRHPort.FrobeniusReduction GRHPort.PrimeField
open GRHPort.PacketIntersection GRHPort.StockFermat
open LeanProofs.IPRA.Foundations.ChineseRemainder
open scoped Fm

variable {n : Nat} {Γ : List (Fm PTm n)}

private theorem subPrimeBit {m : Nat} (σ : Fin n → PTm m) (s : PTm n) :
    Syn.subst σ (primeBit s) = primeBit (Syn.subst σ s) := rfl

private theorem stockFrobRow (s : PTm n) (pr : Prf PRAAx Γ (primeBit s ≐ num 1)) :
    Prf PRAAx (Γ.map Fm.shift) (frobRow s (succ s)) := by
  have lifted : Prf PRAAx (Γ.map Fm.shift) (primeBit (Syn.shift s) ≐ num 1) := by
    simpa only [Fm.shift,Syn.shift,Fm.subst_eq,subPrimeBit,PTm.subst_num] using pr.shift
  exact packetFrobenius _ (Syn.shift s) lifted

/-- Accepted primality gives the literal root-count reduction to gcd(m,p-1)
    using the stock arbitrary-term Euclidean and Fermat derivations. -/
theorem packetGcdAtPrime (s h : PTm n) (pr : Prf PRAAx Γ (primeBit s ≐ num 1)) :
    Prf PRAAx Γ (packet s h ≐ packet s (pred (gcd (succ h) (succ s)))) := by
  let m := succ h
  let L := succ s
  let d := gcd m L
  let D := succ (pred d)
  have pos : Prf PRAAx Γ (d ≐ D) := gcd_pos (B := L) (Common.succ_pos h)
  have st := setup (Γ := Γ) (Common.succ_pos h) (Common.succ_pos s)
  apply packetReduction s h L (pred d) (quo m D) (quo L D)
    (Bezout.cur one zero (succ L) m L) (Bezout.cur zero one (succ L) m L)
    (stockFrobRow _ pr) st.andE₁ st.andE₂.andE₁
  exact .orE (ProjectBezout.stockSigns m L)
    (.orI₁ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) pos.wk)))
    (.orI₂ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) pos.wk)))

/-- For a coprime exponent the packet's first root count is one. -/
theorem packetCoprimeAtPrime (s h : PTm n) (pr : Prf PRAAx Γ (primeBit s ≐ num 1))
    (coprime : Prf PRAAx Γ (gcd (succ h) (succ s) ≐ one)) :
    Prf PRAAx Γ (packet s h ≐ one) := by
  apply coprimePacket s h (succ s) (Bezout.cur one zero (succ (succ s)) (succ h) (succ s))
    (Bezout.cur zero one (succ (succ s)) (succ h) (succ s)) (stockFrobRow _ pr)
  exact .orE (ProjectBezout.stockSigns (succ h) (succ s))
    (.orI₁ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) coprime.wk)))
    (.orI₂ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) coprime.wk)))

#print axioms packetGcdAtPrime
#print axioms packetCoprimeAtPrime
end GRHPort.ProjectReduction
