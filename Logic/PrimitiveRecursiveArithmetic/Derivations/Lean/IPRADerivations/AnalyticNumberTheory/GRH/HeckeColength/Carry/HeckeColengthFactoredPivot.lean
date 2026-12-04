import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResiduePrimeDefect
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotSelection

/-!
# A factored source pivot passes the actual quotient search

All source rows have one common scalar factor. An inverse of the
candidate's normalized row supplies each bounded quotient word.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthFactoredPivot

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack
  (packResidueVector pack_residue_vector_lt decoded_pack_equal_residues
    product_vector_congr_residues monic_raw_residue_tensor_assoc)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector rowQuotient subst_rowQuotient sourceColumn)
open HeckeColengthPivotQuotient (findQuotient find_quotient_of_witness quotientBit)
open HeckeColengthPivotSelection (eligible choosePivot choose_pivot_of_eligible)
open HeckeColengthQuotientSearch (quotientBound subst_quotientBound)
open HeckeColengthQuotientWitness (quotientProduct vector_agreement_reflect)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_certified)
open HeckeColengthResidueAlgebra (productVector subst_productVector packed_vectors_eq_of_entries)
open HeckeColengthResiduePrimeDefect (monic_residue_unit_lift_of_prime_congruence primeDefectQuotient)
open HeckeColengthResidueScalar (product_vector_scale_left_of_coordinates)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)
open HeckeColengthResidueUnitLift (correctedInverse)
open HeckeColengthResidueUnitSearch (unitBit subst_unitBit)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalJetResidueProducts (equalResidues scaledCoordinates subst_scaledCoordinates)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem scalar_unit_left (P C a W : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P))
    (cert : Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ one) :
    let Q := modulus P
    let d := width P
    let T := productTable P C
    Γ ⊢[PRAAx] scalarVector Q d a (productVector Q T d (unitVector P) W) ≐ scalarVector Q d a W := by
  intro Q d T
  refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  let l : PTm (k+1) := var 0
  let P' := Syn.shift P
  let C' := Syn.shift C
  let a' := Syn.shift a
  let W' := Syn.shift W
  let Q' := modulus P'
  let d' := width P'
  let T' := productTable P' C'
  let M' := productVector Q' T' d' (unitVector P') W'
  have live : Δ ⊢[PRAAx] lt l d' := by
    simpa only [Δ, l, d, d', P', Syn.shift, width, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift d))
  have positive : Δ ⊢[PRAAx] le one Q' := by
    simpa only [P', Q', Syn.shift, modulus, subst_fstT] using (Order.shift_one_le hq).wk
  have cert' : Δ ⊢[PRAAx] unitBit P' C' (unitWord P') ≐ one := by
    simpa only [P', C', Fm.shift, Fm.subst_eq, Syn.shift, subst_unitBit, unitWord, subst_sndT,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using cert.shift.wk
  have unit := certified_left_unit_at P' C' (unitWord P') W' l positive cert' live
  have pos := Common.pos_of_one_le positive
  have result := (scalar_vector_at Q' d' a' M' l live).eqTrans
    ((rem_mul_congr pos (.eqRefl (rem a' Q')) (rem_eq_of_eq_rem pos unit)).eqTrans
      (scalar_vector_at Q' d' a' W' l live).eqSymm)
  simpa only [Δ, l, Q, d, T, M', Q', d', T', P', C', a', W', Syn.shift, modulus, width, unitWord, unitVector,
    subst_fstT, subst_sndT, subst_productVector, subst_productTable, subst_scalarVector, residueWordVector,
    subst_digitRows] using result

/-- A unit in the computed normalization supplies an admissible quotient
for two actual residues with a common scalar factor. -/
theorem quotient_of_factored_pair (q D F S a X Y V W J : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let mul := productVector Q T d
    (Γ ⊢[PRAAx] scaledCoordinates Q d a V X) →
    (Γ ⊢[PRAAx] scaledCoordinates Q d a W Y) →
    (Γ ⊢[PRAAx] mul V J ≐ unitVector P) →
    (Γ ⊢[PRAAx] lt (findQuotient P C X Y) (quotientBound P)) := by
  intro C P Q d T mul hx hy inverse
  let scale := scalarVector Q d a
  let vec := mul J W
  let word := packResidueVector Q d vec
  have positive : Γ ⊢[PRAAx] le one Q := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have cert := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)
  have clean : Γ ⊢[PRAAx] equalResidues Q d X X := .allI (.impI (.eqRefl _))
  have read := product_vector_congr_residues Q T d X vec X (residueWordVector Q d word) positive clean
    (decoded_pack_equal_residues Q d vec positive)
  have replace : Γ ⊢[PRAAx] mul V vec ≐ mul (unitVector P) W := by
    refine (monic_raw_residue_tensor_assoc q D F S V J W hq hD hF).eqSymm.eqTrans ?_
    unfold mul
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl Q, .eqRefl T, .eqRefl d, inverse, .eqRefl W]
  have scaled : Γ ⊢[PRAAx] scale (mul V vec) ≐ scale (mul (unitVector P) W) := by
    unfold scale
    ipra_congr (scalarVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl Q, .eqRefl d, .eqRefl a, replace]
  have result : Γ ⊢[PRAAx] quotientProduct P C X word ≐ scale W := read.eqSymm.eqTrans
    ((product_vector_scale_left_of_coordinates Q T d a V X vec positive hx).eqTrans
      (scaled.eqTrans (scalar_unit_left P C a W positive cert)))
  refine find_quotient_of_witness P C X Y word (pack_residue_vector_lt Q d vec positive) ?_
  change Γ ⊢[PRAAx] HeckeColengthQuotientWitness.vectorAgreementBit (quotientProduct P C X word) Y d ≐ one
  refine (vector_agreement_reflect (quotientProduct P C X word) Y d).iffMpr (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  let W' := Syn.shift W
  let Q' := Syn.shift Q
  let d' := Syn.shift d
  let a' := Syn.shift a
  let l : PTm (k+1) := var 0
  have hy' := (hy.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt l d'))
  have read : Δ ⊢[PRAAx] entry (Syn.shift (scale W)) l ≐ rem (a'*entry W' l) Q' := by
    simpa only [Δ, W', Q', d', a', l, scale, Syn.shift, subst_scalarVector] using
      scalar_vector_at Q' d' a' W' l (Prf.hyp0 : Δ ⊢[PRAAx] lt l d')
  exact (entry_congr result.shift.wk (.eqRefl l)).eqTrans (read.eqTrans hy'.eqSymm)

/-- The original column and its proposed normalized rows share
a single scalar factor, entry by entry. -/
def commonRowFactor (q d a Z V n : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift n) ⟶ entry (Syn.shift Z) (var 0) ≐
    scalarVector (Syn.shift q) (Syn.shift d) (Syn.shift a) (entry (Syn.shift V) (var 0)))

ipra_subst commonRowFactor [subst_entry, subst_scalarVector, Syn.subst_shift, Syn.shift_subst]

private theorem common_row_factor_at (q d a Z V n i : PTm k)
    (h : Γ ⊢[PRAAx] commonRowFactor q d a Z V n) (live : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] entry Z i ≐ scalarVector q d a (entry V i) := by
  have read : Γ ⊢[PRAAx] lt i n ⟶ entry Z i ≐ scalarVector q d a (entry V i) := by
    ipra_simpa_inst [commonRowFactor, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_scalarVector] using
      Prf.allE i h
  exact read.impE live

/-- The same common factor specified only at live source coordinates. -/
def commonCoordinateFactor (q d a Z V n : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift n) ⟶
    scaledCoordinates (Syn.shift q) (Syn.shift d) (Syn.shift a)
      (entry (Syn.shift V) (var 0)) (entry (Syn.shift Z) (var 0)))

ipra_subst commonCoordinateFactor [subst_entry, subst_scaledCoordinates, Syn.subst_shift, Syn.shift_subst]

private theorem common_coordinate_factor_at (q d a Z V n i : PTm k)
    (h : Γ ⊢[PRAAx] commonCoordinateFactor q d a Z V n) (live : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] scaledCoordinates q d a (entry V i) (entry Z i) := by
  have read : Γ ⊢[PRAAx] lt i n ⟶ scaledCoordinates q d a (entry V i) (entry Z i) := by
    ipra_simpa_inst [commonCoordinateFactor, Fm.subst_imp, subst_lt, subst_entry, subst_scaledCoordinates] using
      Prf.allE i h
  exact read.impE live

private theorem common_row_factor_coordinates (q d a Z V n : PTm k)
    (h : Γ ⊢[PRAAx] commonRowFactor q d a Z V n) :
    Γ ⊢[PRAAx] commonCoordinateFactor q d a Z V n := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift n) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let d' := Syn.shift d
  let a' := Syn.shift a
  let Z' := Syn.shift Z
  let V' := Syn.shift V
  let n' := Syn.shift n
  let i : PTm (k+1) := var 0
  have facts : Δ ⊢[PRAAx] commonRowFactor q' d' a' Z' V' n' := by
    simpa only [q', d', a', Z', V', n', Syn.shift, Fm.shift, subst_commonRowFactor] using h.shift.wk
  have row := common_row_factor_at q' d' a' Z' V' n' i facts (Prf.hyp0 : Δ ⊢[PRAAx] lt i n')
  refine .allI (.impI ?_)
  let Λ := lt (var 0) (Syn.shift d') :: Δ.map Fm.shift
  let d'' := Syn.shift d'
  let q'' := Syn.shift q'
  let a'' := Syn.shift a'
  let W := Syn.shift (entry V' i)
  let l : PTm (k+2) := var 0
  have read : Λ ⊢[PRAAx] entry (Syn.shift (scalarVector q' d' a' (entry V' i))) l ≐ rem (a''*entry W l) q'' := by
    simpa only [Λ, d'', q'', a'', W, l, Syn.shift, subst_scalarVector] using
      scalar_vector_at q'' d'' a'' W l (Prf.hyp0 : Λ ⊢[PRAAx] lt l d'')
  exact (entry_congr row.shift.wk (.eqRefl l)).eqTrans read

/-- The exact pivot search uses only the live coordinates of each factored row. -/
theorem monic_choose_pivot_of_coordinate_factors (q D F S a Z V n j J : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    (Γ ⊢[PRAAx] commonCoordinateFactor Q d a Z V n) →
    (Γ ⊢[PRAAx] productVector Q T d (entry V j) J ≐ unitVector P) →
    (Γ ⊢[PRAAx] lt (choosePivot P C Z n) n) := by
  intro C P Q d T factors inverse
  refine choose_pivot_of_eligible P C Z n j hj (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift n) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let D' := Syn.shift D
  let F' := Syn.shift F
  let S' := Syn.shift S
  let a' := Syn.shift a
  let Z' := Syn.shift Z
  let V' := Syn.shift V
  let n' := Syn.shift n
  let j' := Syn.shift j
  let J' := Syn.shift J
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let Q' := modulus P'
  let d' := width P'
  let T' := productTable P' C'
  let i : PTm (k+1) := var 0
  have live : Δ ⊢[PRAAx] lt i n' := Prf.hyp0
  have factors' : Δ ⊢[PRAAx] commonCoordinateFactor Q' d' a' Z' V' n' := by
    simpa only [Q, d, P, C, Q', d', P', C', q', D', F', S', a', Z', V', n', Fm.shift, Syn.shift, modulus, width,
      subst_fstT, subst_sndT, subst_rawPacketFromTensor, subst_monicProductWord, subst_commonCoordinateFactor] using
      factors.shift.wk
  have inverse' : Δ ⊢[PRAAx] productVector Q' T' d' (entry V' j') J' ≐ unitVector P' := by
    simpa only [Q, T, d, P, C, Q', T', d', P', C', q', D', F', S', V', j', J', Fm.shift, Fm.subst_eq, Syn.shift,
      modulus, width, unitWord, unitVector, residueWordVector, subst_digitRows, subst_fstT, subst_sndT,
      subst_rawPacketFromTensor, subst_monicProductWord, subst_productTable, subst_productVector, subst_entry] using
      inverse.shift.wk
  have fit : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [F', q', D', Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk
  have chosen := common_coordinate_factor_at Q' d' a' Z' V' n' j' factors' (Order.shift_lt hj).wk
  have other := common_coordinate_factor_at Q' d' a' Z' V' n' i factors' live
  have found := quotient_of_factored_pair q' D' F' S' a' (entry Z' j') (entry Z' i) (entry V' j') (entry V' i) J'
    (shift_two_le hq).wk (Order.shift_one_le hD).wk fit chosen other inverse'
  simpa only [Δ, i, P, C, P', C', q', D', F', S', Z', j', Syn.shift, subst_rowQuotient, subst_quotientBound,
    subst_rawPacketFromTensor, subst_monicProductWord, rowQuotient] using found

/-- The exact bounded pivot search succeeds once a common factor
has been removed and the normalized candidate has an inverse. -/
theorem monic_choose_pivot_of_factored_rows (q D F S a Z V n j J : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    (Γ ⊢[PRAAx] commonRowFactor Q d a Z V n) →
    (Γ ⊢[PRAAx] productVector Q T d (entry V j) J ≐ unitVector P) →
    (Γ ⊢[PRAAx] lt (choosePivot P C Z n) n) := by
  intro C P Q d T factors inverse
  exact monic_choose_pivot_of_coordinate_factors q D F S a Z V n j J hq hD hF hj
    (common_row_factor_coordinates Q d a Z V n factors) inverse

/-- A proposed normalized source-column pivot with inverse modulo
the prime supplies a live index in the actual carry program. -/
theorem monic_source_pivot_of_factored_prime_inverse (q D F S p a A c V n j B H : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let Z := sourceColumn A n c
    (Γ ⊢[PRAAx] commonRowFactor Q d a Z V n) →
    (Γ ⊢[PRAAx] pw p (succ H) ≐ Q) →
    (Γ ⊢[PRAAx] equalResidues p d (productVector Q T d (entry V j) B) (unitVector P)) →
    (Γ ⊢[PRAAx] lt (choosePivot P C Z n) n) := by
  intro C P Q d T Z factors precision congruence
  let R := primeDefectQuotient Q p d (unitVector P) (productVector Q T d (entry V j) B)
  let J := correctedInverse Q T d B (scalarVector Q d p R) H
  have inverse : Γ ⊢[PRAAx] productVector Q T d (entry V j) J ≐ unitVector P :=
    monic_residue_unit_lift_of_prime_congruence q D F S p (entry V j) B H hq hD hF hp precision congruence
  exact monic_choose_pivot_of_factored_rows q D F S a Z V n j J hq hD hF hj factors inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthFactoredPivot
