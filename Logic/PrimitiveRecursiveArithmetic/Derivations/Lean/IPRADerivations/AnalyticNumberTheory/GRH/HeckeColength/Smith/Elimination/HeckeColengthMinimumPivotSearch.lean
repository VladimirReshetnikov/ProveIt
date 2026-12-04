import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPrimeInverse
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSourceMinimum
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueZeroFold

/-!
# Run the original pivot search at the computed minimum

At the precision cap the whole reduced column is zero, and the
zero quotient passes at every row. Below the cap the actual prime
multiplication map supplies the inverse of the normalized row.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMinimumPivotSearch

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (remainder_small)
open HeckeColengthCappedValuation (capped_valuation_le)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn divisibleResidueRow subst_divisibleResidueRow
  normalizedSourceColumn monic_source_pivot_of_normalized_prime_inverse)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (sourceColumn rowQuotient subst_rowQuotient)
open HeckeColengthPivotQuotient (findQuotient find_quotient_of_witness quotientBit)
open HeckeColengthPivotSelection (choosePivot choose_pivot_of_eligible)
open HeckeColengthPrimeInverse (primeActionInjective primeInverseWord prime_inverse_word_agreement)
open HeckeColengthQuotientSearch (quotientBound subst_quotientBound)
open HeckeColengthQuotientWitness (quotientProduct vector_agreement_reflect)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueZeroFold (product_vector_zero packed_zero_coordinates)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthSourceMinimum
  (minimumValuation minimumValuationPosition minimum_valuation_position_live minimum_valuation_divides_source)
open TerminalJetResidueProducts (zeroCoordinates subst_zeroCoordinates zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Every live row is zero in every live coordinate. -/
def zeroSourceColumn (D Z n : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift n) ⟶ zeroCoordinates (entry (Syn.shift Z) (var 0)) (Syn.shift D))

ipra_subst zeroSourceColumn [subst_entry, subst_zeroCoordinates, Syn.subst_shift, Syn.shift_subst]

private theorem equal_factor_zero_row (q D a X : PTm k)
    (pos : Γ ⊢[PRAAx] le one q) (eq : Γ ⊢[PRAAx] a ≐ q)
    (divides : Γ ⊢[PRAAx] divisibleResidueRow q D a X) :
    Γ ⊢[PRAAx] zeroCoordinates X D := by
  refine .allI (.impI ?_)
  let q' := Syn.shift q
  let D' := Syn.shift D
  let a' := Syn.shift a
  let X' := Syn.shift X
  let l : PTm (k+1) := var 0
  let Δ := lt l D' :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  have openRow : Δ ⊢[PRAAx] lt l D' ⟶ lt (entry X' l) q' ⋏ rem (entry X' l) a' ≐ zero :=
    divides.allOpen.wk
  have upper := (openRow.impE live).andE₁
  have zero' := (openRow.impE live).andE₂
  have qEq : Δ ⊢[PRAAx] a' ≐ q' := eq.shift.wk
  exact (remainder_small q' (entry X' l) (Order.shift_one_le pos).wk upper).eqSymm.eqTrans
    ((congrAp2 remF (.eqRefl (entry X' l)) qEq.eqSymm).eqTrans zero')

private theorem equal_factor_zero_source (q D a Z n : PTm k)
    (pos : Γ ⊢[PRAAx] le one q) (eq : Γ ⊢[PRAAx] a ≐ q)
    (divides : Γ ⊢[PRAAx] divisibleSourceColumn q D a Z n) :
    Γ ⊢[PRAAx] zeroSourceColumn D Z n := by
  refine .allI (.impI ?_)
  let q' := Syn.shift q
  let D' := Syn.shift D
  let a' := Syn.shift a
  let Z' := Syn.shift Z
  let n' := Syn.shift n
  let i : PTm (k+1) := var 0
  let Δ := lt i n' :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt i n' := Prf.hyp0
  exact equal_factor_zero_row q' D' a' (entry Z' i) (Order.shift_one_le pos).wk eq.shift.wk
    (divides.allOpen.wk.impE live)

private theorem quotient_of_zero_row (P C X Y : PTm k)
    (pos : Γ ⊢[PRAAx] le one (modulus P)) (hY : Γ ⊢[PRAAx] zeroCoordinates Y (width P)) :
    Γ ⊢[PRAAx] lt (findQuotient P C X Y) (quotientBound P) := by
  let q := modulus P
  let D := width P
  let T := productTable P C
  let M := quotientProduct P C X zero
  have zero' : Γ ⊢[PRAAx] zeroCoordinates M D :=
    product_vector_zero q T D X (residueWordVector q D zero) (.orI₂ (packed_zero_coordinates q D))
  refine find_quotient_of_witness P C X Y zero (pw_one_le pos D) ?_
  change Γ ⊢[PRAAx] HeckeColengthQuotientWitness.vectorAgreementBit M Y D ≐ one
  refine (vector_agreement_reflect M Y D).iffMpr (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let D' := Syn.shift D
  let l : PTm (k+1) := var 0
  have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  have left : Δ ⊢[PRAAx] entry (Syn.shift M) l ≐ zero := zero'.allOpen.wk.impE live
  have right : Δ ⊢[PRAAx] entry (Syn.shift Y) l ≐ zero := hY.allOpen.wk.impE live
  exact left.eqTrans right.eqSymm

/-- A zero source column needs no residue inverse to pass the actual
pivot search. The zero word is a valid quotient for every row. -/
theorem choose_pivot_of_zero_source (P C Z n : PTm k)
    (pos : Γ ⊢[PRAAx] le one (modulus P)) (hn : Γ ⊢[PRAAx] le one n)
    (vanishes : Γ ⊢[PRAAx] zeroSourceColumn (width P) Z n) :
    Γ ⊢[PRAAx] lt (choosePivot P C Z n) n := by
  refine choose_pivot_of_eligible P C Z n zero hn (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift n) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let C' := Syn.shift C
  let Z' := Syn.shift Z
  let i : PTm (k+1) := var 0
  have live : Δ ⊢[PRAAx] lt i (Syn.shift n) := Prf.hyp0
  have pos' : Δ ⊢[PRAAx] le one (modulus P') := by
    simpa only [P', Syn.shift, modulus, subst_fstT] using (Order.shift_one_le pos).wk
  have zero' : Δ ⊢[PRAAx] zeroCoordinates (entry Z' i) (width P') := by
    simpa only [Δ, P', Z', i, Syn.shift, width, subst_fstT, subst_sndT] using vanishes.allOpen.wk.impE live
  simpa only [Δ, P', C', Z', i, Syn.shift, subst_rowQuotient, subst_quotientBound, rowQuotient,
    ConciseIPRA.PTm.subst_zero] using quotient_of_zero_row P' C' (entry Z' zero) (entry Z' i) pos' zero'

/-- A live pivot is computed from the literal source matrix once
prime multiplication by its selected normalized row is injective
below the precision cap. The cap branch is unconditional. -/
theorem monic_source_pivot_of_minimum_prime_action (q D F S p A c n H : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] le one n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let Z := sourceColumn A n c
    let prec := succ H
    let r := minimumValuationPosition p prec d Z n
    let e := minimumValuation p prec d Z n
    let a := pw p e
    let j := quo r d
    let V := normalizedSourceColumn a d Z n
    (Γ ⊢[PRAAx] pw p prec ≐ Q) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one Z n) →
    (Γ ⊢[PRAAx] lt e prec ⟶ primeActionInjective P C p (entry V j)) →
    (Γ ⊢[PRAAx] lt (choosePivot P C Z n) n) := by
  intro C P Q d Z prec r e a j V precision reduced injective
  have pos : Γ ⊢[PRAAx] le one Q := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have dPos : Γ ⊢[PRAAx] le one d :=
    le_congr (.eqRefl one) (raw_packet_tensor_unit_fields (Γ := Γ) q D C S).andE₂.andE₁.eqSymm hD
  have common := minimum_valuation_divides_source p prec Q d Z n dPos hn reduced
  have live := (minimum_valuation_position_live p prec d Z n dPos hn).andE₁
  refine .orE (lt_or_le e prec) ?_ ?_
  · have low : lt e prec :: Γ ⊢[PRAAx] lt e prec := Prf.hyp0
    have prime := prime_inverse_word_agreement P C p (entry V j) hp.wk (injective.wk.impE low)
    exact monic_source_pivot_of_normalized_prime_inverse q D F S p a A c n j
      (residueWordVector p d (primeInverseWord P C p (entry V j))) H hq.wk hD.wk hF.wk hp.wk
      (pw_one_le hp.wk e) live.wk common.wk precision.wk prime
  · let Δ := le prec e :: Γ
    have top : Δ ⊢[PRAAx] le prec e := Prf.hyp0
    have atCap : Δ ⊢[PRAAx] e ≐ prec := le_antisymm (capped_valuation_le _ _ _) top
    have equal : Δ ⊢[PRAAx] a ≐ Q := (congrAp2 powF atCap (.eqRefl p)).eqTrans precision.wk
    exact choose_pivot_of_zero_source P C Z n pos.wk hn.wk
      (equal_factor_zero_source Q d a Z n pos.wk equal common.wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMinimumPivotSearch
