import IPRADerivations.Core.Gcd
import IPRADerivations.Core.Integers

/- The integer comparison after clearing a common positive denominator.
   n is the number of short columns; v is the ambient dimension.
   R, V and the signed gain are represented by differences of naturals.
   The input t is the scaled positive part of the whole chain remainder,
   which already includes the chain length. -/
namespace GRHPort.SignedComparison
open_ipra exports
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

variable {k : Nat} {Γ : List (Fm PTm k)}
abbrev upper (n H U t s vp vm gp gm err : PTm k) :=
  le (vp + n*t + (num 2)*n*gm)
     (vm + n*H + n*s + n*U + (num 2)*n*gp + err)
abbrev lower (n v H U vp vm gp gm err : PTm k) :=
  le (v*H + (num 2)*n*gp + vm)
     (vp + (num 9)*v*U + (num 2)*n*gm + err)

/-- Keeps the codimension dividend (v-n)H and both rounding losses. -/
theorem retained {n v H U t s vp vm gp gm eu el : PTm k}
    (hu : Γ ⊢[PRAAx] upper n H U t s vp vm gp gm eu)
    (hl : Γ ⊢[PRAAx] lower n v H U vp vm gp gm el) :
    Γ ⊢[PRAAx] le (n*t + v*H)
      (n*s + n*H + n*U + (num 9)*v*U + eu + el) := by
  let a := monus (vm + n*H + n*s + n*U + (num 2)*n*gp + eu)
                 (vp + n*t + (num 2)*n*gm)
  let b := monus (vp + (num 9)*v*U + (num 2)*n*gm + el)
                 (v*H + (num 2)*n*gp + vm)
  apply le_of_eq_add (d := a+b)
  dsimp only [a,b]
  ipra_lc natEq (eq_add_of_le hu) + natEq (eq_add_of_le hl)

/-- Actual rank slack and optional error reserve pay for the input rounding. -/
theorem paid {n v H U t s vp vm gp gm eu el reserve : PTm k}
    (hu : Γ ⊢[PRAAx] upper n H U t s vp vm gp gm eu)
    (hl : Γ ⊢[PRAAx] lower n v H U vp vm gp gm el)
    (hpay : Γ ⊢[PRAAx] le
        (n*H + n*U + (num 9)*v*U + eu + el)
        (v*H + (num 11)*n*U + n*reserve)) :
    Γ ⊢[PRAAx] le (n*t) (n*(s+(num 11)*U+reserve)) := by
  have h := retained hu hl
  let a := monus (n*s + n*H + n*U + (num 9)*v*U + eu + el) (n*t + v*H)
  let b := monus (v*H + (num 11)*n*U + n*reserve) (n*H + n*U + (num 9)*v*U + eu + el)
  apply le_of_eq_add (d := a+b)
  dsimp only [a,b]
  ipra_lc natEq (eq_add_of_le h) + natEq (eq_add_of_le hpay)

/-- The source rank and dimension bounds suffice without consuming reserve. -/
theorem payExact {n v H U : PTm k}
    (hd : Γ ⊢[PRAAx] le n v) (hr : Γ ⊢[PRAAx] le ((num 10)*v) ((num 11)*n)) :
    Γ ⊢[PRAAx] le (n*H + n*U + (num 9)*v*U + zero + zero)
        (v*H + (num 11)*n*U + n*zero) := by
  apply le_of_eq_add (d := monus v n*(H+U) + monus ((num 11)*n) ((num 10)*v)*U)
  ipra_lc (𝔞 H + 𝔞 U) * natEq (eq_add_of_le hd) + 𝔞 U * natEq (eq_add_of_le hr)

/-- Dividing out a positive short rank recovers the signed one-scale conclusion. -/
theorem exactScale (n0 v H U t s vp vm gp gm : PTm k)
    (hu : Γ ⊢[PRAAx] upper (succ n0) H U t s vp vm gp gm zero)
    (hl : Γ ⊢[PRAAx] lower (succ n0) v H U vp vm gp gm zero)
    (hd : Γ ⊢[PRAAx] le (succ n0) v)
    (hr : Γ ⊢[PRAAx] le ((num 10)*v) ((num 11)*(succ n0))) :
    Γ ⊢[PRAAx] le t (s+(num 11)*U) := by
  have h := mul_le_cancel (paid hu hl (payExact hd hr))
  apply le_congr (.eqRefl _) _ h
  ipra_ring

/-- A sharp unconditional reserve for the coarse two-row interface. -/
theorem payRounding {n v H U eu el : PTm k}
    (hd : Γ ⊢[PRAAx] le n v) (hr : Γ ⊢[PRAAx] le ((num 10)*v) ((num 11)*n))
    (he : Γ ⊢[PRAAx] le ((num 10)*(eu+el)) (n*U)) :
    Γ ⊢[PRAAx] le (n*H + n*U + (num 9)*v*U + eu + el)
        (v*H + (num 11)*n*U + n*zero) := by
  apply mul_le_cancel (d' := num 9)
  apply le_of_eq_add (d := (num 10)*(monus v n)*H +
    (num 9)*(monus ((num 11)*n) ((num 10)*v))*U + monus (n*U) ((num 10)*(eu+el)))
  ipra_lc 10 * 𝔞 H * natEq (eq_add_of_le hd) +
    9 * 𝔞 U * natEq (eq_add_of_le hr) + natEq (eq_add_of_le he)

/-- The unrounded, earlier long-form budget, after doubling the actual index.
    r is the codimension, b the source parameter, C the expense per auxiliary;
    j is the full, doubled index bill. Inputs are in one common unit. -/
abbrev early (n r H U b C t s j err : PTm k) :=
  le (n*t + (n+r)*H)
     (n*s + n*H + (n+(n+r))*U + (n+r)*b + j + r*C + err)

/-- The completed volume inequality before coarsening the auxiliary cost. -/
abbrev completed (n r H U b C j vp vm gp gm err : PTm k) :=
  le ((n+r)*H + (num 2)*n*gp + vm)
     (vp + j + (num 2)*n*gm + r*C + (n+r)*(b+U) + err)

theorem earlyFromRows {n r H U b C t s j vp vm gp gm eu el : PTm k}
    (hu : Γ ⊢[PRAAx] upper n H U t s vp vm gp gm eu)
    (hc : Γ ⊢[PRAAx] completed n r H U b C j vp vm gp gm el) :
    Γ ⊢[PRAAx] early n r H U b C t s j (eu+el) := by
  let a := monus (vm + n*H + n*s + n*U + (num 2)*n*gp + eu)
                 (vp + n*t + (num 2)*n*gm)
  let b' := monus (vp+j+(num 2)*n*gm+r*C+(n+r)*(b+U)+el)
                 ((n+r)*H+(num 2)*n*gp+vm)
  apply le_of_eq_add (d := a+b')
  dsimp only [a,b']
  ipra_lc natEq (eq_add_of_le hu) + natEq (eq_add_of_le hc)

/-- Retaining the source's completion price lowers the coefficient to 8
    plus twice the auxiliary allowance, with an explicit error per column. -/
theorem earlyPaid (n0 r H U b C t s j err eps : PTm k) (letN : PTm k)
    (hn : Γ ⊢[PRAAx] letN ≐ succ n0)
    (h : Γ ⊢[PRAAx] early letN r H U b C t s j err)
    (hi : Γ ⊢[PRAAx] le j ((num 6)*(letN+r)*U))
    (hc : Γ ⊢[PRAAx] le (r*C) ((letN+r)*b))
    (hh : Γ ⊢[PRAAx] le ((num 7)*U+(num 2)*b) H)
    (he : Γ ⊢[PRAAx] le err (letN*eps)) :
    Γ ⊢[PRAAx] le t (s+(num 8)*U+(num 2)*b+eps) := by
  apply mul_le_cancel_at hn
  let d := monus (letN*s + letN*H + (letN+(letN+r))*U + (letN+r)*b + j + r*C + err)
          (letN*t+(letN+r)*H)
  apply le_of_eq_add (d := d + monus ((num 6)*(letN+r)*U) j +
    monus ((letN+r)*b) (r*C) + r*monus H ((num 7)*U+(num 2)*b) +
    monus (letN*eps) err)
  dsimp only [d]
  ipra_lc natEq (eq_add_of_le h) + natEq (eq_add_of_le hi) +
    natEq (eq_add_of_le hc) + 𝔞 r * natEq (eq_add_of_le hh) +
    natEq (eq_add_of_le he)

/-- A closed object sequent for the early comparison with all five arithmetic
    premises displayed under the universal quantifiers. -/
private def earlyMatrix : Fm PTm 11 :=
  let cols := succ (var 0)
  let r := var 1
  let H := var 2
  let U := var 3
  let b := var 4
  let C := var 5
  let t := var 6
  let s := var 7
  let j := var 8
  let err := var 9
  let eps := var 10
  .imp (early cols r H U b C t s j err ⋏
        (le j ((num 6)*(cols+r)*U) ⋏
        (le (r*C) ((cols+r)*b) ⋏
        (le ((num 7)*U+(num 2)*b) H ⋏ le err (cols*eps)))))
       (le t (s+(num 8)*U+(num 2)*b+eps))

theorem earlyClosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11 earlyMatrix := by
  apply closeUniv
  apply Prf.impI
  apply earlyPaid (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    (var 6) (var 7) (var 8) (var 9) (var 10) (succ (var 0)) (.eqRefl _)
  · exact Prf.hyp0.andE₁
  · exact Prf.hyp0.andE₂.andE₁
  · exact Prf.hyp0.andE₂.andE₂.andE₁
  · exact Prf.hyp0.andE₂.andE₂.andE₂.andE₁
  · exact Prf.hyp0.andE₂.andE₂.andE₂.andE₂

#print axioms earlyFromRows
#print axioms earlyClosed
#print axioms payRounding
#print axioms earlyPaid
#print axioms retained
#print axioms paid
#print axioms payExact
#print axioms exactScale
end GRHPort.SignedComparison
