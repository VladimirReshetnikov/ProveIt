import Std

/-! Closed finite computations for the progression d = 9239 and its
reduced positive binary quadratic forms. Lean 4 core/Std suffices. -/

namespace CM9239
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

def divisorTest (p : Nat) : Bool :=
  ((List.range (p - 2)).all fun i => p % (i+2) != 0)

theorem noProperDivisor : divisorTest 9239 = true := by decide
theorem classCountPrimeTest : divisorTest 139 = true := by decide
theorem progression : 9239 = 18480 / 2 - 1 := rfl
theorem reducedBound : 3*55^2 ≤ 9239 ∧ 9239 < 3*56^2 := by decide

-- Here t = |b|. Each strict interior t>0 contributes both signs.
def multiplicity (a t : Nat) : Nat :=
  let discSum := 9239 + t*t
  let c := discSum / (4*a)
  if discSum % (4*a) = 0 && a ≤ c && Nat.gcd (Nat.gcd a t) c = 1 then
    if t = 0 || t = a || a = c then 1 else 2
  else 0

def countAt (a : Nat) : Nat :=
  ((List.range (a+1)).map (multiplicity a)).sum

theorem reducedFormCount : ((List.range 55).map fun i => countAt (i+1)).sum = 139 := by
  decide

#print axioms noProperDivisor
#print axioms reducedFormCount

end CM9239
