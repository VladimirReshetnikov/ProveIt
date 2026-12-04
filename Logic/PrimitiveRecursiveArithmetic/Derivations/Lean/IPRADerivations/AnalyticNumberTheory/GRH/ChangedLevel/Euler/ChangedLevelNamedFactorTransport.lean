import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelEulerFactorName
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeSampleTransport
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelRepeatedPrime

/-!
# Exact transport of sampled named Euler factors along a level chain

The name clock depends on the requested accuracy and the rational
query, so it is the same at the source and intermediate level. A fresh
prime keeps its original factor, and a repeated prime gives one exactly.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelNamedFactorTransport

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticDivision (qsub_congr qone_canonical)
open GaussianRationalReciprocal (qone)
open GaussianRationalReconstruction (qsub_zero_right)
open ChangedLevelEulerFactorName (nameF data name_at_literal_factor)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelPrimeSampleTransport (prime_sample_of_fresh_prime)
open ChangedLevelRepeatedPrime (dividing_prime_sample_zero)
open GeneratedExponentTables (count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sample_of_fresh_prime (r q M ordinal d a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hdiv : Γ ⊢[PRAAx] dvd q M) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hp : Γ ⊢[PRAAx] prime d) (hfresh : Γ ⊢[PRAAx] neg (dvd d M)) :
    Γ ⊢[PRAAx] ap2 nameF r (data M (changedIndex q M ordinal) d a b tpos tneg den) ≐
      ap2 nameF r (data q ordinal d a b tpos tneg den) := by
  let u := GaussianFastValueCut.exponent ChangedLevelEulerFactorName.cost r
  let c := CharacterRootPhaseCutoffs.phasePrecisionFloor u
  let K := RawCharacterRealWeightAgreement.rawClock u b
  have e := prime_sample_of_fresh_prime q M ordinal c K u d a b tpos tneg den hq hM hdiv ho hp hfresh
  exact (name_at_literal_factor r M (changedIndex q M ordinal) d a b tpos tneg den).eqTrans
    ((qsub_congr (.eqRefl qone) e).eqTrans (name_at_literal_factor r q ordinal d a b tpos tneg den).eqSymm)

theorem sample_of_dividing_prime (r q ordinal d a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hp : Γ ⊢[PRAAx] prime d) (hdiv : Γ ⊢[PRAAx] dvd d q) :
    Γ ⊢[PRAAx] ap2 nameF r (data q ordinal d a b tpos tneg den) ≐ qone := by
  let u := GaussianFastValueCut.exponent ChangedLevelEulerFactorName.cost r
  let c := CharacterRootPhaseCutoffs.phasePrecisionFloor u
  let K := RawCharacterRealWeightAgreement.rawClock u b
  have e := dividing_prime_sample_zero q ordinal c K u d a b tpos tneg den hq ho hp hdiv
  exact (name_at_literal_factor r q ordinal d a b tpos tneg den).eqTrans
    ((qsub_congr (.eqRefl qone) e).eqTrans (qsub_zero_right _ qone_canonical))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelNamedFactorTransport
