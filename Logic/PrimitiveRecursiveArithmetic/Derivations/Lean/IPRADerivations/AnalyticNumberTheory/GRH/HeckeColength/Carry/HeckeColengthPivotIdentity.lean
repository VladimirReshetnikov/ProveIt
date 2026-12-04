import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotPermutationProduct
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthQuotientWitness

/-!
# The identity factor in the carrying determinant

The original coded identity word reads the unit in every unchanged
column and the scaled unit at the pivot. The residue fold preserves
that entry under the three exact unit products.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotIdentity

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianScalarIdentityDeterminant
  (identityRank subst_identityRank identity_rank_word identity_digit)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthPackedMinor (modulus width order unitWord augmented_cell_at augmented_coordinate_identity)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector pivotMatrix subst_pivotMatrix pivot_diagonal_at pivot_other_column_at)
open HeckeColengthQuotientWitness (scaledUnit)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueDeterminant (productTerm product_term_single_factor residueDeterminant)
open HeckeColengthPivotPermutationProduct (pivot_determinant_identity_at)

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem identity_pivot_factor (P C F a p m i : PTm k)
    (hp : Γ ⊢[PRAAx] lt p m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (pivotMatrix P C F a p m) (digit m (wordCode m (identityRank m)) i) i ≐
      sel (eqb i p) (scaledUnit P a) (unitVector P) := by
  let B := pivotMatrix P C F a p m
  have hd := (digit_congr (.eqRefl m) (identity_rank_word (Γ := Γ) m) (.eqRefl i)).eqTrans
    (identity_digit m i hi)
  have eq : Γ ⊢[PRAAx] cell B (digit m (wordCode m (identityRank m)) i) i ≐ cell B i i :=
    entry_congr (entry_congr (.eqRefl B) hd) (.eqRefl i)
  refine eq.eqTrans (.orE (eq_or_ne i p) ?_ ?_)
  · have atPivot : (i ≐ p) :: Γ ⊢[PRAAx] cell B i i ≐ cell B p p :=
      entry_congr (entry_congr (.eqRefl B) Prf.hyp0) Prf.hyp0
    exact (atPivot.eqTrans (pivot_diagonal_at P C F a p m hp.wk)).eqTrans
      (sel_one (eqb_of_eq Prf.hyp0)).eqSymm
  · exact ((pivot_other_column_at P C F a p m i i hi.wk hi.wk Prf.hyp0).eqTrans
      (sel_one (eqb_of_eq (.eqRefl i)))).eqTrans (sel_zero (eqb_of_ne Prf.hyp0)).eqSymm

/-- The actual identity-permutation product of the carrying matrix
is its original scaled-unit entry. -/
theorem pivot_identity_product (P C F a p m : PTm k) (hp : Γ ⊢[PRAAx] lt p m)
    (hUU : Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) (unitVector P) (unitVector P) ≐
      unitVector P)
    (hUV : Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) (unitVector P) (scaledUnit P a) ≐
      scaledUnit P a)
    (hVU : Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) (scaledUnit P a) (unitVector P) ≐
      scaledUnit P a) :
    Γ ⊢[PRAAx] productTerm (modulus P) (productTable P C) (width P)
      (unitVector P) (pivotMatrix P C F a p m) m (identityRank m) ≐ scaledUnit P a := by
  refine product_term_single_factor _ _ _ _ _ _ _ _ _ hp ?_ hUU hUV hVU
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  have hp' : Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift p) (Syn.shift m) := by
    simpa only [Fm.shift, subst_lt, Syn.shift] using hp.shift
  have term := identity_pivot_factor (Γ := Δ) (Syn.shift P) (Syn.shift C) (Syn.shift F)
    (Syn.shift a) (Syn.shift p) (Syn.shift m) (var 0) hp'.wk Prf.hyp0
  simpa only [Δ, Syn.shift, subst_pivotMatrix, subst_identityRank,
    scaledUnit, HeckeColengthPackedMinor.subst_augmentedCell, residueWordVector,
    TerminalRowMultiplicity.subst_digitRows, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero] using term

/-- The literal pivot determinant is the scaled unit at every live
coordinate, given the verified multiplication step equations. -/
theorem pivot_determinant_coordinate (P C F a p m l : PTm k)
    (hp : Γ ⊢[PRAAx] lt p m) (hl : Γ ⊢[PRAAx] lt l (width P)) (hq : Γ ⊢[PRAAx] le one (modulus P))
    (hUU : Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) (unitVector P) (unitVector P) ≐ unitVector P)
    (hUV : Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) (unitVector P) (scaledUnit P a) ≐ scaledUnit P a)
    (hVU : Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) (scaledUnit P a) (unitVector P) ≐ scaledUnit P a) :
    Γ ⊢[PRAAx] entry (residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P)
      (pivotMatrix P C F a p m) m) l ≐ entry (scaledUnit P a) l := by
  have hEntry := (augmented_cell_at P a zero (order P) l hl).eqTrans
    (augmented_coordinate_identity P a zero (order P) l (le_refl _))
  exact (pivot_determinant_identity_at P C F a p m l hl).eqTrans
    ((congrAp2 remF (entry_congr (pivot_identity_product P C F a p m hp hUU hUV hVU) (.eqRefl l))
      (.eqRefl _)).eqTrans ((congrAp2 remF hEntry (.eqRefl _)).eqTrans
        ((Division.rem_idempotent (Common.pos_of_one_le hq)).eqTrans hEntry.eqSymm)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotIdentity
