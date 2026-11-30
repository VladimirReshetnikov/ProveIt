import IPRADerivations.Core.Gcd
import IPRADerivations.Core.Integers

/-! Signed congruence certificates for the diagonal projection in an integral
    presentation over the ordinary integers. Every result here constructs an
    object derivation with axiom family PRAAx. -/
namespace GRHPort.LocalRows

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.ConciseIPRA.PTm (succ)
open scoped Fm

variable {n : Nat} {Γ : List (Fm PTm n)}

def congrWitness (m x y k : ZT n) : Fm PTm n := ZT.eq x (y + m * k)

private theorem positiveCancel (s : PTm n) (x y : ZT n)
    (h : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (succ s) * x) (ZT.ofNat (succ s) * y)) :
    Γ ⊢[PRAAx] ZT.eq x y := by
  have value := ZT.toZ_eq h
  simp only [ZT.toZ_mul, ZT.toZ_ofNat] at value
  have scaled : Γ ⊢[PRAAx] (succ s) * (x.pos + y.neg) ≐ (succ s) * (y.pos + x.neg) := by
    apply deriveNat
    simp only [ZT.toZ] at value
    ipra_simps
    linear_combination value
  exact mul_eq_cancel_at (.eqRefl _) scaled

/-- Cancel the raised precision, retaining the same signed quotient witness. -/
theorem lowerRow (s : PTm n) (m x y k : ZT n)
    (h : Γ ⊢[PRAAx] congrWitness (ZT.ofNat (succ s) * m)
      (ZT.ofNat (succ s) * x) (ZT.ofNat (succ s) * y) k) :
    Γ ⊢[PRAAx] congrWitness m x y k := by
  apply positiveCancel s
  ipra_lc ZT.toZ_eq h

/-- Raise the precision using the same signed quotient witness. -/
theorem raiseRow (S m x y k : ZT n) (h : Γ ⊢[PRAAx] congrWitness m x y k) :
    Γ ⊢[PRAAx] congrWitness (S * m) (S * x) (S * y) k := by
  change Γ ⊢[PRAAx] ZT.eq _ _
  ipra_lc (ZT.toZ Γ S) * (ZT.toZ_eq h)

/-- A pivot times a supplied integral factor equals the scale; the explicit
   pivot variable is the factor times the transformed input. -/
theorem pivotRow (S m pivot factor x : ZT n)
    (h : Γ ⊢[PRAAx] ZT.eq (pivot * factor) S) :
    Γ ⊢[PRAAx] congrWitness (S * m) (S * x) (pivot * (factor * x)) (ZT.natLit 0) := by
  change Γ ⊢[PRAAx] ZT.eq _ _
  ipra_lc -(ZT.toZ Γ x) * (ZT.toZ_eq h)

/-- The object formula for a finite presentation. The host list specifies its size. -/
def rows {α : Type} (f : α → Fm PTm n) : List α → Fm PTm n
  | [] => LeanProofs.ConciseIPRA.PTm.zero ≐ LeanProofs.ConciseIPRA.PTm.zero
  | a :: rest => f a ⋏ rows f rest

private theorem mapRows {α : Type} {f g : α → Fm PTm n} (xs : List α)
    (step : ∀ a, Prf PRAAx Γ (f a) → Prf PRAAx Γ (g a))
    (h : Prf PRAAx Γ (rows f xs)) : Prf PRAAx Γ (rows g xs) := by
  induction xs with
  | nil => exact Prf.eqRefl _
  | cons x xs ih => exact .andI (step x h.andE₁) (ih h.andE₂)

/-- A proof in the original calculus for each finite signed Smith presentation.
    Its open inputs, context and the row lists are arbitrary. -/
theorem diagonalPacket (s : PTm n) (m : ZT n)
    (pivots : List (ZT n × ZT n × ZT n)) (tails : List (ZT n × ZT n × ZT n)) :
    let A := ZT.ofNat (succ s)
    let divisors := rows (fun (e : ZT n × ZT n × ZT n) => ZT.eq (e.1 * e.2.1) A) pivots
    let head := rows (fun (e : ZT n × ZT n × ZT n) =>
      congrWitness (A * m) (A * e.2.2) (e.1 * (e.2.1 * e.2.2)) (ZT.natLit 0)) pivots
    let high := rows (fun (e : ZT n × ZT n × ZT n) =>
      congrWitness (A * m) (A * e.1) (A * e.2.1) e.2.2) tails
    let low := rows (fun (e : ZT n × ZT n × ZT n) =>
      congrWitness m e.1 e.2.1 e.2.2) tails
    Prf PRAAx Γ (Fm.imp divisors (Fm.iff (head ⋏ high) low)) := by
  dsimp only
  apply Prf.impI
  apply Prf.andI
  · apply Prf.impI
    exact mapRows tails (fun _ h => lowerRow _ _ _ _ _ h) Prf.hyp0.andE₂
  · apply Prf.impI
    exact .andI (mapRows pivots (fun _ h => pivotRow _ _ _ _ _ h) Prf.hyp1)
      (mapRows tails (fun _ h => raiseRow _ _ _ _ _ h) Prf.hyp0)

/-- A single first-order quantifier ranges over the row indices. A guard can
    constrain it by an object-coded number of pivots or tail equations. -/
def allRows (guard row : Fm PTm (n+1)) : Fm PTm n := Fm.all (Fm.imp guard row)

private theorem mapAllRows {guard f g : Fm PTm (n+1)}
    (step : ∀ {Δ : List (Fm PTm (n+1))}, Prf PRAAx Δ f → Prf PRAAx Δ g)
    (h : Prf PRAAx Γ (allRows guard f)) : Prf PRAAx Γ (allRows guard g) :=
  .allI (.impI (step (.impE h.allOpen.wk Prf.hyp0)))

/-- Variable-size signed Smith diagonal certificate. All entry expressions take
    the row index as their newest object variable; any additional free variables
    can encode the whole presentation. No metatheoretic vector length is fixed. -/
theorem indexedDiagonal (headGuard tailGuard : Fm PTm (n+1))
    (s : PTm (n+1)) (m pivot ratio x u v k : ZT (n+1)) :
    let S := ZT.ofNat (succ s)
    let divs := allRows headGuard (ZT.eq (pivot * ratio) S)
    let head := allRows headGuard
      (congrWitness (S * m) (S * x) (pivot * (ratio * x)) (ZT.natLit 0))
    let high := allRows tailGuard (congrWitness (S * m) (S * u) (S * v) k)
    let low := allRows tailGuard (congrWitness m u v k)
    Prf PRAAx Γ (Fm.imp divs (Fm.iff (head ⋏ high) low)) := by
  dsimp only
  apply Prf.impI
  apply Prf.andI
  · exact .impI (mapAllRows (fun h => lowerRow _ _ _ _ _ h) Prf.hyp0.andE₂)
  · exact .impI (.andI (mapAllRows (fun h => pivotRow _ _ _ _ _ h) Prf.hyp1)
      (mapAllRows (fun h => raiseRow _ _ _ _ _ h) Prf.hyp0))

#print axioms indexedDiagonal
#print axioms diagonalPacket
#print axioms lowerRow
#print axioms raiseRow
#print axioms pivotRow
end GRHPort.LocalRows
