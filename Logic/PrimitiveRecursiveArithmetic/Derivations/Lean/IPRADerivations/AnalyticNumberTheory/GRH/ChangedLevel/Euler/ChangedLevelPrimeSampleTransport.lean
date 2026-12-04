import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeFactor

/-!
# Transport of the original local sample at a fresh prime

The weighted phase is independent of the level. When the index is a
unit of the larger modulus, the induced sampled character is exactly
the divisor sample at the same clocks.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeSampleTransport

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelCharacterSamples (induced_sample)
open ChangedLevelPrimeFactor (primeSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_sample_of_unit (q M ordinal c K p d a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hdiv : Γ ⊢[PRAAx] dvd q M) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hu : Γ ⊢[PRAAx] gcd d M ≐ one) :
    Γ ⊢[PRAAx] primeSample M (changedIndex q M ordinal) c K p d a b tpos tneg den ≐
      primeSample q ordinal c K p d a b tpos tneg den :=
  qmul_congr ((induced_sample q M ordinal c d hq hM hdiv hi).eqTrans (sel_one (eqb_of_eq hu))) (.eqRefl _)

/-- The exact same local sample can be used before and after each
induction step that precedes the first insertion of this prime. -/
theorem prime_sample_of_fresh_prime (q M ordinal c K p d a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hdiv : Γ ⊢[PRAAx] dvd q M) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hp : Γ ⊢[PRAAx] prime d) (hfresh : Γ ⊢[PRAAx] neg (dvd d M)) :
    Γ ⊢[PRAAx] primeSample M (changedIndex q M ordinal) c K p d a b tpos tneg den ≐
      primeSample q ordinal c K p d a b tpos tneg den :=
  prime_sample_of_unit q M ordinal c K p d a b tpos tneg den hq hM hdiv hi (gcd_prime hp hfresh)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeSampleTransport
