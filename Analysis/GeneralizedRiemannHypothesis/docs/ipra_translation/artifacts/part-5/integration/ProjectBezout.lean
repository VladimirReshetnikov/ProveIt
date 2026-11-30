import PrimeField
import IPRADerivations.Core.EuclidLemma

namespace GRHPort.ProjectBezout

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (num pred)
open GRHPort.ExponentDescent GRHPort.FrobeniusReduction GRHPort.GeometricFilter
open GRHPort.PrimeField GRHPort.Division
open scoped Fm

variable {n : Nat} {Γ : List (Fm PTm n)}

private abbrev coefficientA (x p : PTm n) := Bezout.cur one zero (succ p) x p
private abbrev coefficientB (x p : PTm n) := Bezout.cur zero one (succ p) x p

/-- The stock extended Euclidean algorithm supplies the two signs and coefficients
    required by the packet derivation, at the original object-language terms. -/
theorem stockSigns (x p : PTm n) :
    Prf PRAAx Γ (signs x p (gcd x p) (coefficientA x p) (coefficientB x p)) := by
  let a := coefficientA x p
  let b := coefficientB x p
  let d := gcd x p
  refine .orE (bezout_at x p) (.orI₁ ?_) (.orI₂ ?_)
  · have h : Prf PRAAx ((d+b*p ≐ a*x)::Γ) (d+b*p ≐ a*x) := Prf.hyp0
    exact (mul_comm x a).eqTrans (h.eqSymm.eqTrans
      ((add_comm d (b*p)).eqTrans (congrAdd (mul_comm b p) (.eqRefl d))))
  · have h : Prf PRAAx ((d+a*x ≐ b*p)::Γ) (d+a*x ≐ b*p) := Prf.hyp0
    exact (mul_comm p b).eqTrans (h.eqSymm.eqTrans
      ((add_comm d (a*x)).eqTrans (congrAdd (mul_comm a x) (.eqRefl d))))

/-- The literal packet primality code and the range prove relative primality
    internally for every positive representative strictly below p. -/
theorem gcdAtPrime (s z : PTm n)
    (pr : Prf PRAAx Γ (primeBit s ≐ num 1))
    (range : Prf PRAAx Γ (le (succ (succ z)) (modulus s))) :
    Prf PRAAx Γ (gcd (succ z) (modulus s) ≐ one) := by
  let x := succ z
  let p := modulus s
  let d := gcd x p
  have hd : Prf PRAAx Γ (d ≐ succ (pred d)) := by
    refine .orE (zero_or_succ d) ?_ Prf.hyp0
    exact succ_ne_zero' _ (gcd_eq_zero (a := x) (b := p) Prf.hyp0)
  have dv := gcd_dvd_at hd
  have dx := eq_of_dvd (dvd_congr_left hd dv.andE₁)
  have dp := eq_of_dvd (dvd_congr_left hd dv.andE₂)
  exact commonDivisorOne s z d _ _ pr range
    (dx.eqTrans (congrMul hd.eqSymm (.eqRefl _)))
    (dp.eqTrans (congrMul hd.eqSymm (.eqRefl _)))

/-- The pointwise off-one filter requires only primality, range, and a root row. -/
theorem offOneAtPrime (s z j : PTm n)
    (pr : Prf PRAAx Γ (primeBit s ≐ num 1))
    (range : Prf PRAAx Γ (le (succ (succ z)) (modulus s)))
    (rootRow : Prf PRAAx Γ (root (succ (succ z)) j s)) :
    Prf PRAAx Γ (R (geom (succ (succ z)) j) (modulus s) ≐ zero) := by
  let x := succ z
  let p := modulus s
  let a := coefficientA x p
  let b := coefficientB x p
  have h := gcdAtPrime _ _ pr range
  have signed : Prf PRAAx Γ (signs x p one a b) :=
    .orE (stockSigns x p)
      (.orI₁ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) h.wk)))
      (.orI₂ (Prf.hyp0.eqTrans (congrAdd (.eqRefl _) h.wk)))
  exact .orE (bezoutUnits _ _ _ _ signed)
    (geometricOffOne _ _ _ a rootRow.wk Prf.hyp0)
    (geometricOffOne _ _ _ (LeanProofs.IPRA.PTm.monus p (R a p)) rootRow.wk Prf.hyp0)

#print axioms stockSigns
#print axioms gcdAtPrime
#print axioms offOneAtPrime
end GRHPort.ProjectBezout
