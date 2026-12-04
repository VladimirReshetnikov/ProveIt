import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicResidueRepack
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotQuotient

/-! Bounded inverse search in the same packed residue basis as the
determinant. A certified inverse vector supplies a candidate even when
its generating term is not part of the search program. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueInverseSearch

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack
  (packResidueVector pack_residue_vector_lt decoded_pack_equal_residues product_vector_congr_residues)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthPivotQuotient
  (findQuotient subst_findQuotient find_quotient_of_witness quotient_coordinate_at)
open HeckeColengthQuotientSearch (quotientBound subst_quotientBound)
open HeckeColengthQuotientWitness (quotientProduct vector_agreement_reflect)
open HeckeColengthResidueAlgebra (productVector packed_vectors_eq_of_entries)
open TerminalJetResidueProducts (equalResidues)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 480000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Decode the bounded search for a multiplier giving the supplied target. -/
def residueQuotient (P C X Y : PTm k) : PTm k :=
  residueWordVector (modulus P) (width P) (findQuotient P C X Y)

ipra_subst residueQuotient [residueWordVector, subst_digitRows, modulus, width,
  subst_findQuotient, subst_fstT, subst_sndT]

/-- Decode the bounded search for a multiplier giving the original unit. -/
def residueInverse (P C X : PTm k) : PTm k := residueQuotient P C X (unitVector P)

ipra_subst residueInverse [subst_residueQuotient, residueWordVector, subst_digitRows, modulus, width,
  unitWord, unitVector, subst_fstT, subst_sndT]

/-- A checked multiplier certifies the literal bounded search at the
same precision and target width. -/
theorem residue_quotient_of_product (P C X Y W : PTm k)
    (positive : Γ ⊢[PRAAx] le one (modulus P))
    (target : ∃ (f : PTm 2) (x : PTm k), Y = sequence f (width P) x)
    (witness : Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) X W ≐ Y) :
    Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) X (residueQuotient P C X Y) ≐ Y := by
  let Q := modulus P
  let d := width P
  let K := packResidueVector Q d W
  have clean : Γ ⊢[PRAAx] equalResidues Q d X X := .allI (.impI (.eqRefl _))
  have candidate : Γ ⊢[PRAAx] quotientProduct P C X K ≐ Y :=
    (product_vector_congr_residues Q (productTable P C) d X W X (residueWordVector Q d K)
      positive clean (decoded_pack_equal_residues Q d W positive)).eqSymm.eqTrans witness
  have found := find_quotient_of_witness P C X Y K (pack_residue_vector_lt Q d W positive)
    ((vector_agreement_reflect (quotientProduct P C X K) Y d).iffMpr
      (.allI (.impI (entry_congr candidate.shift.wk (.eqRefl (var 0))))))
  change Γ ⊢[PRAAx] quotientProduct P C X (findQuotient P C X Y) ≐ Y
  refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ target (.allI (.impI ?_))
  let l : PTm (k+1) := var 0
  let Δ := lt l (Syn.shift d) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let C' := Syn.shift C
  let X' := Syn.shift X
  let Y' := Syn.shift Y
  have live : Δ ⊢[PRAAx] lt l (width P') := by
    simpa only [Δ, d, P', Syn.shift, width, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift d))
  have found' : Δ ⊢[PRAAx] lt (findQuotient P' C' X' Y') (quotientBound P') := by
    simpa only [P', C', X', Y', Syn.shift, subst_findQuotient, subst_quotientBound] using
      (Order.shift_lt found).wk
  simpa only [Δ, d, P', C', X', Y', l, Syn.shift, quotientProduct, modulus, width, residueWordVector,
    subst_fstT, subst_sndT, subst_digitRows, subst_findQuotient,
    HeckeColengthPackedProducts.subst_productTable, HeckeColengthResidueAlgebra.subst_productVector] using
    quotient_coordinate_at P' C' X' Y' l found' live

/-- A checked inverse certifies the literal inverse search. -/
theorem residue_inverse_of_product (P C X W : PTm k)
    (positive : Γ ⊢[PRAAx] le one (modulus P))
    (witness : Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) X W ≐ unitVector P) :
    Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) X (residueInverse P C X) ≐ unitVector P :=
  residue_quotient_of_product P C X (unitVector P) W positive ⟨_, _, rfl⟩ witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueInverseSearch
