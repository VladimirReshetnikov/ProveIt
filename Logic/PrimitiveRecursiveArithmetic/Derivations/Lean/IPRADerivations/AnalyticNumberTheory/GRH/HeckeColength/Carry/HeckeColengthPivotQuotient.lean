import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthQuotientSearch
import IPRADerivations.Foundations.BooleanizationCorollaries
import IPRADerivations.AnalyticNumberTheory.Sieve.Counting.SievePeriod

/-!
# A bounded quotient for a colength pivot

The pivot and target are two vectors in the original residue basis.
The candidate is searched at the same radix and width as the selected
minor quotient. Its product with the pivot is checked coordinatewise.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotQuotient

open_ipra exports
open LeanProofs.IPRA.Foundations.BooleanizationCorollaries (first first_found inst2_nf nf)
open LeanProofs.IPRA.Foundations.BoundedSyntax (bit_cases)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePeriod (rem_self')
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_vector_at)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthQuotientWitness
  (quotientProduct vectorAgreementBit subst_vectorAgreementBit vector_agreement_at)
open HeckeColengthQuotientSearch (quotientBound subst_quotientBound)

set_option autoImplicit false
set_option maxHeartbeats 400000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The candidate's actual residue product agrees with the target row. -/
def quotientBit (P C X Y W : PTm k) : PTm k :=
  vectorAgreementBit (quotientProduct P C X W) Y (width P)

ipra_subst quotientBit [quotientProduct, residueWordVector, TerminalRowMultiplicity.subst_digitRows,
  subst_productVector, subst_productTable, subst_vectorAgreementBit, subst_fstT, subst_sndT]

private def searchData (P C X Y : PTm k) : PTm k := pairT (pairT P C) (pairT X Y)

ipra_subst searchData [subst_pairT]

private def candidateBody : PTm 2 :=
  quotientBit (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private theorem candidate_body_at (P C X Y W : PTm k) :
    Γ ⊢[PRAAx] inst2 candidateBody W (searchData P C X Y) ≐ quotientBit P C X Y W := by
  simp only [candidateBody, searchData, inst2, subst_quotientBit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have pc := fst_pair (Γ := Γ) (pairT P C) (pairT X Y)
  have xy := snd_pair (Γ := Γ) (pairT P C) (pairT X Y)
  ipra_congr (quotientBit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [pc.fstE, pc.sndE, xy.fstE, xy.sndE, .eqRefl W]

/-- Search all bounded quotient words at the precision of this pivot. -/
def findQuotient (P C X Y : PTm k) : PTm k :=
  first candidateBody (quotientBound P) (searchData P C X Y)

ipra_subst findQuotient [first, Search.mu, subst_ap2, subst_quotientBound, subst_searchData]

/-- A successful search has checked each coordinate of the actual product. -/
theorem find_quotient_accepted (P C X Y : PTm k)
    (h : Γ ⊢[PRAAx] lt (findQuotient P C X Y) (quotientBound P)) :
    Γ ⊢[PRAAx] quotientBit P C X Y (findQuotient P C X Y) ≐ one := by
  let W := findQuotient P C X Y
  have eq := candidate_body_at (Γ := Γ) P C X Y W
  have cases : Γ ⊢[PRAAx] (quotientBit P C X Y W ≐ zero) ⋎ (quotientBit P C X Y W ≐ one) := by
    unfold quotientBit vectorAgreementBit
    exact bit_cases _ _
  exact eq.eqSymm.eqTrans (first_found candidateBody
    (.orE cases (.orI₁ (eq.wk.eqTrans Prf.hyp0)) (.orI₂ (eq.wk.eqTrans Prf.hyp0))) h)

/-- A bounded quotient witness forces the same search to succeed. -/
theorem find_quotient_of_witness (P C X Y W : PTm k)
    (hW : Γ ⊢[PRAAx] lt W (quotientBound P)) (h : Γ ⊢[PRAAx] quotientBit P C X Y W ≐ one) :
    Γ ⊢[PRAAx] lt (findQuotient P C X Y) (quotientBound P) := by
  have chosen := (candidate_body_at P C X Y W).eqTrans h
  have nf0 : Γ ⊢[PRAAx] inst2 (nf candidateBody) W (searchData P C X Y) ≐ zero := by
    rw [inst2_nf]
    exact (congrMonus (.eqRefl one) chosen).eqTrans (monus_self one)
  exact (Search.search_found nf0 hW).andE₁

/-- The selected quotient multiplies the pivot to the target at each
live basis coordinate. -/
theorem quotient_coordinate_at (P C X Y l : PTm k)
    (h : Γ ⊢[PRAAx] lt (findQuotient P C X Y) (quotientBound P))
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (quotientProduct P C X (findQuotient P C X Y)) l ≐ entry Y l :=
  vector_agreement_at _ _ _ _ (find_quotient_accepted P C X Y h) hl

/-- Subtract the selected multiple of the pivot in the original
residue coordinate. -/
def clearedCoordinate (P C X Y l : PTm k) : PTm k :=
  rem (entry Y l + monus (modulus P) (entry (quotientProduct P C X (findQuotient P C X Y)) l))
    (modulus P)

/-- The actual nonpivot subtraction is zero in every live coordinate
of the original residue basis. -/
theorem cleared_coordinate_zero (P C X Y l : PTm k)
    (hQ : Γ ⊢[PRAAx] le one (modulus P))
    (h : Γ ⊢[PRAAx] lt (findQuotient P C X Y) (quotientBound P))
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] clearedCoordinate P C X Y l ≐ zero := by
  let V := quotientProduct P C X (findQuotient P C X Y)
  have same := quotient_coordinate_at P C X Y l h hl
  have hEntry : Γ ⊢[PRAAx] lt (entry V l) (modulus P) :=
    lt_congr (product_vector_at (modulus P) (productTable P C) (width P) X
      (residueWordVector (modulus P) (width P) (findQuotient P C X Y)) l hl).eqSymm
      (.eqRefl _) (rem_lt _ _ hQ)
  have hSum := (eq_add_of_le (LeanProofs.IPRA.le_of_lt hEntry)).eqSymm
  have hClear := (congrAdd same.eqSymm (.eqRefl (monus (modulus P) (entry V l)))).eqTrans hSum
  exact (congrAp2 remF hClear (.eqRefl _)).eqTrans (rem_self' (Common.pos_of_one_le hQ))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotQuotient
