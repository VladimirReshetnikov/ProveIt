import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotPermutation
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminant

/-!
# The nonidentity residue products of the carrying determinant vanish
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotPermutationProduct

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Analysis.GaussianScalarIdentityDeterminant
  (identityWord identityRank subst_identityRank identity_rank_bound identity_rank_word identity_inversions)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count parity subst_parity)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector pivotMatrix subst_pivotMatrix)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)
open HeckeColengthPivotPermutation (outsideMismatch nonidentity_pivot_factor_zero)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open HeckeColengthResidueDeterminant
  (productTerm subst_productTerm product_term_zero_at residueDeterminant residue_determinant_single_at)
open TerminalJetResidueProducts (zeroCoordinates zero_coordinates_congr)

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Every nonidentity term of the actual carrying determinant has zero
product in the original residue algebra. -/
theorem nonidentity_pivot_product_zero (P C F a p m r : PTm k)
    (hr : Γ ⊢[PRAAx] lt r (count m)) (hne : Γ ⊢[PRAAx] neg (r ≐ identityRank m)) :
    Γ ⊢[PRAAx] zeroCoordinates (productTerm (modulus P) (productTable P C) (width P)
      (unitVector P) (pivotMatrix P C F a p m) m r) (width P) := by
  let j := outsideMismatch m (wordCode m r) p
  have hit := nonidentity_pivot_factor_zero P C F a p m r hr hne
  exact product_term_zero_at _ _ _ _ _ _ _ j hit.andE₁
    (zero_coordinates_congr _ hit.andE₂.eqSymm (packed_zero_coordinates (modulus P) (width P)))

/-- The actual determinant of the pivot matrix reduces to the actual
identity-permutation product at each live residue coordinate. -/
theorem pivot_determinant_identity_at (P C F a p m l : PTm k)
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (residueDeterminant (modulus P) (productTable P C) (width P)
      (unitVector P) (pivotMatrix P C F a p m) m) l ≐
      rem (entry (productTerm (modulus P) (productTable P C) (width P)
        (unitVector P) (pivotMatrix P C F a p m) m (identityRank m)) l) (modulus P) := by
  have hPar : Γ ⊢[PRAAx] parity m (wordCode m (identityRank m)) ≐
      parity m (identityWord m) := by
    ipra_congr (parity (var 0) (var 1) : PTm 2) with [.eqRefl m, identity_rank_word m]
  have heven := hPar.eqTrans ((congrAp1 parF (identity_inversions m)).eqTrans par_zero)
  refine residue_determinant_single_at _ _ _ _ _ _ _ _ (identity_rank_bound m) hl heven ?_
  refine .allI (.impI (.impI ?_))
  let Δ := neg (var 0 ≐ Syn.shift (identityRank m)) ::
    lt (var 0) (Syn.shift (count m)) :: Γ.map Fm.shift
  have hr : Δ ⊢[PRAAx] lt (var 0) (count (Syn.shift m)) := by
    simpa only [Δ, Syn.shift, subst_count] using (Prf.hyp0.wk : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (count m)))
  have hne : Δ ⊢[PRAAx] neg (var 0 ≐ identityRank (Syn.shift m)) := by
    simpa only [Δ, Syn.shift, subst_identityRank] using
      (Prf.hyp0 : Δ ⊢[PRAAx] neg (var 0 ≐ Syn.shift (identityRank m)))
  have hz := nonidentity_pivot_product_zero (Γ := Δ) (Syn.shift P) (Syn.shift C) (Syn.shift F)
    (Syn.shift a) (Syn.shift p) (Syn.shift m) (var 0) hr hne
  simpa only [Δ, Syn.shift, subst_productTerm, subst_productTable, subst_pivotMatrix,
    residueWordVector, subst_digitRows, subst_fstT, subst_sndT] using hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotPermutationProduct
