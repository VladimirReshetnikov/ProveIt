import IPRADerivations.Core.Gcd
import IPRADerivations.Core.Integers

namespace GRHPort.QuadraticRay
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open scoped Fm
variable {n : Nat} {Γ : List (Fm PTm n)}

/-- Product formula for the quadratic norm on signed object terms. -/
theorem normMul (s a b c d : ZT n) :
    Γ ⊢[PRAAx] ZT.eq
      ((a*c + s*b*d)*(a*c + s*b*d) - s*(a*d+b*c)*(a*d+b*c))
      ((a*a - s*b*b)*(c*c - s*d*d)) := by ipra_lc

/-- The determinant of the trace Gram matrix for weight x+y sqrt(s). -/
theorem traceDet (s x y : ZT n) :
    Γ ⊢[PRAAx] ZT.eq
      (((ZT.natLit 2)*x)*((ZT.natLit 2)*s*x) -
       ((ZT.natLit 2)*s*y)*((ZT.natLit 2)*s*y))
      ((ZT.natLit 4)*s*(x*x-s*y*y)) := by ipra_lc

/-- An integral shear preserves the Gram determinant. -/
theorem shearDet (a b c k : ZT n) :
    Γ ⊢[PRAAx] ZT.eq
      (a*(c-(ZT.natLit 2)*k*b+k*k*a) - (b-k*a)*(b-k*a))
      (a*c-b*b) := by ipra_lc

/-- A reduced binary form gives the Hermite estimate by a positive slack. -/
theorem reduced (b u w : PTm n) :
    let a := PTm.num 2 * b + u
    let c := a + w
    Γ ⊢[PRAAx] le (PTm.num 3 * a * a + PTm.num 4 * b * b) (PTm.num 4 * a * c) := by
  dsimp only
  apply le_of_eq_add (d := PTm.num 4 * (PTm.num 2 * b + u) * w + u * (PTm.num 4*b + u))
  ipra_ring

private def reducedBody : Fm PTm 3 :=
  let b : PTm 3 := PTm.var 0
  let u : PTm 3 := PTm.var 1
  let w : PTm 3 := PTm.var 2
  let a := PTm.num 2 * b + u
  le (PTm.num 3*a*a + PTm.num 4*b*b) (PTm.num 4*a*(a+w))

theorem reduced_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx]
    Fm.all (Fm.all (Fm.all reducedBody)) :=
  .allI (.allI (.allI (reduced (PTm.var 0) (PTm.var 1) (PTm.var 2))))

#print axioms reduced_closed
#print axioms normMul
#print axioms traceDet
#print axioms shearDet
#print axioms reduced
end GRHPort.QuadraticRay
