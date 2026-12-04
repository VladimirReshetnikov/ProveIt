import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthIrreducibleWordReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthLocalDegree
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicWordLift

/-!
# Compute the local degree and monic relation from the conductor
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthConductorMonic

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open HeckeColengthLocalDegree (markedLocalDegree subst_markedLocalDegree marked_local_degree_reads)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthIrreducibleWordReading (first_monic_irreducible_word_reads)
open HeckeColengthMonicTensorReading (residueMonicPolynomial)
open HeckeColengthMonicWordLift (selectedRawDeterminantFromPrime subst_selectedRawDeterminantFromPrime)

set_option autoImplicit false

variable {k : ℕ}

/-- The same determinant program obtains both width and monic
relation from the marked prime and the source conductor. -/
def selectedRawDeterminantFromConductor (p q h S v W : PTm k) : PTm k :=
  selectedRawDeterminantFromPrime p h (markedLocalDegree p q) S v W

ipra_subst selectedRawDeterminantFromConductor
  [subst_selectedRawDeterminantFromPrime, subst_markedLocalDegree]

/-- The selected irreducible word has exactly the Frobenius degree of
the input residue class, which the source identifies with local rank. -/
theorem conductor_monic_word_reads (p q : PTm k) (e : Fin k → ℕ) [Fact (termValue p e).Prime]
    (hq : 1 < termValue q e) (U : (ZMod (termValue q e))ˣ)
    (hu : (U : ZMod (termValue q e)) = -(termValue p e : ZMod (termValue q e))) :
    let d := markedLocalDegree p q
    let W := termValue (firstMonicIrreducibleWord p d) e
    W < (termValue p e)^orderOf U ∧
      Irreducible (residueMonicPolynomial (termValue p e) (orderOf U) W) := by
  dsimp only
  haveI : NeZero (termValue q e) := ⟨by omega⟩
  have read := marked_local_degree_reads p q e hq U hu
  have pos : 0 < termValue (markedLocalDegree p q) e := read.symm ▸ orderOf_pos U
  have h := first_monic_irreducible_word_reads p (markedLocalDegree p q) e pos
  exact ⟨read ▸ h.1, read ▸ h.2⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthConductorMonic
