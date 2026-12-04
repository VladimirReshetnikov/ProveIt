import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueNilpotence
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicResidueRepack

/-!
# Exact inverse correction at the finite prime-power precision

The input inverse has a prime-multiple defect. The literal Horner
iteration accumulates the finite geometric sum, whose last defect
power vanishes in the actual Hecke residue basis.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueUnitLift

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_certified)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at product_vector_add_left product_vector_add_right)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_vector_at packed_vectors_eq_of_entries)
open HeckeColengthResidueNilpotence (positivePower subst_positivePower positive_power_zero positive_power_succ
  monic_residue_prime_multiple_nilpotent)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalJetResidueProducts (productCoordinate zeroCoordinates subst_zeroCoordinates zero_coordinates_at)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem sum_congr (q D : PTm k) {A A' B B' : PTm k}
    (ha : Γ ⊢[PRAAx] A ≐ A') (hb : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] sumVector q D A B ≐ sumVector q D A' B' := by
  ipra_congr (sumVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl q, .eqRefl D, ha, hb]

private theorem product_congr (q T D : PTm k) {A A' B B' : PTm k}
    (ha : Γ ⊢[PRAAx] A ≐ A') (hb : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] productVector q T D A B ≐ productVector q T D A' B' := by
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q, .eqRefl T, .eqRefl D, ha, hb]

private theorem sum_assoc (q D A B C : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sumVector q D (sumVector q D A B) C ≐ sumVector q D A (sumVector q D B C) := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let q' := Syn.shift q
  let D' := Syn.shift D
  let A' := Syn.shift A
  let B' := Syn.shift B
  let C' := Syn.shift C
  let l : PTm (k+1) := var 0
  let Δ := lt l D' :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  have pos := Common.pos_of_one_le ((Order.shift_one_le hq).wk : Δ ⊢[PRAAx] le one q')
  have lhs := (sum_vector_at q' D' (sumVector q' D' A' B') C' l live).eqTrans
    (rem_add_congr pos (rem_eq_of_eq_rem pos (sum_vector_at q' D' A' B' l live)) (.eqRefl _))
  have rhs := (sum_vector_at q' D' A' (sumVector q' D' B' C') l live).eqTrans
    (rem_add_congr pos (.eqRefl _) (rem_eq_of_eq_rem pos (sum_vector_at q' D' B' C' l live)))
  simpa only [Δ, q', D', A', B', C', l, Syn.shift, subst_sumVector] using
    lhs.eqTrans ((congrAp2 remF (add_assoc _ _ _) (.eqRefl q')).eqTrans rhs.eqSymm)

private def inverseData (q T D B E : PTm k) : PTm k := pairVector 4 ![q,T,D,B,E]
ipra_subst inverseData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 5) : PTm k := pairVectorField 4 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 5) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 4 x i

private theorem field_at (q T D B E : PTm k) (i : Fin 5) :
    Γ ⊢[PRAAx] field (inverseData q T D B E) i ≐ ![q,T,D,B,E] i :=
  pairVectorField_eq 4 ![q,T,D,B,E] (.eqRefl _) i

private def inverseBase : PTm 1 := field (var 0) 3

private def inverseStep : PTm 3 :=
  let x := var 2
  sumVector (field x 0) (field x 2) (field x 3)
    (productVector (field x 0) (field x 1) (field x 2) (var 1) (field x 4))

/-- The initial inverse and one Horner step for each subsequent
power of the literal residue defect. -/
def correctedInverse (q T D B E n : PTm k) : PTm k :=
  ap2 (rec2 inverseBase inverseStep) n (inverseData q T D B E)

ipra_subst correctedInverse [subst_ap2, subst_inverseData]

theorem corrected_inverse_zero (q T D B E : PTm k) :
    Γ ⊢[PRAAx] correctedInverse q T D B E zero ≐ B := by
  refine (rec2_zero inverseBase inverseStep (inverseData q T D B E)).eqTrans ?_
  simp only [inverseBase, subst_field, Syn.subst_var, Matrix.cons_val_zero]
  exact field_at q T D B E 3

theorem corrected_inverse_succ (q T D B E n : PTm k) :
    Γ ⊢[PRAAx] correctedInverse q T D B E (succ n) ≐
      sumVector q D B (productVector q T D (correctedInverse q T D B E n) E) := by
  refine (rec2_succ inverseBase inverseStep n (inverseData q T D B E)).eqTrans ?_
  simp only [inverseStep, subst_sumVector, subst_productVector, subst_field, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let x := inverseData q T D B E
  change Γ ⊢[PRAAx] sumVector (field x 0) (field x 2) (field x 3)
    (productVector (field x 0) (field x 1) (field x 2) (correctedInverse q T D B E n) (field x 4)) ≐ _
  ipra_congr (sumVector (var 0) (var 2) (var 3)
    (productVector (var 0) (var 1) (var 2) (var 5) (var 4)) : PTm 6)
    with [field_at q T D B E 0, field_at q T D B E 1, field_at q T D B E 2, field_at q T D B E 3,
      field_at q T D B E 4, .eqRefl (correctedInverse q T D B E n)]

private theorem unit_times_defect (P C p R : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P))
    (cert : Γ ⊢[PRAAx] HeckeColengthResidueUnitSearch.unitBit P C (unitWord P) ≐ one) :
    let Q := modulus P
    let d := width P
    let E := scalarVector Q d p R
    Γ ⊢[PRAAx] productVector Q (productTable P C) d (unitVector P) E ≐ E := by
  intro Q d E
  refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let C' := Syn.shift C
  let p' := Syn.shift p
  let R' := Syn.shift R
  let l : PTm (k+1) := var 0
  let Q' := modulus P'
  let d' := width P'
  let E' := scalarVector Q' d' p' R'
  have live : Δ ⊢[PRAAx] lt l d' := by
    simpa only [Δ, d, d', P', l, Syn.shift, width, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift d))
  have positive : Δ ⊢[PRAAx] le one Q' := by
    simpa only [P', Q', Syn.shift, modulus, subst_fstT] using (Order.shift_one_le hq).wk
  have cert' : Δ ⊢[PRAAx] HeckeColengthResidueUnitSearch.unitBit P' C' (unitWord P') ≐ one := by
    simpa only [P', C', Fm.shift, Fm.subst_eq, Syn.shift, HeckeColengthResidueUnitSearch.subst_unitBit,
      unitWord, subst_sndT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using cert.shift.wk
  have reduced := scalar_vector_at Q' d' p' R' l live
  have exactUnit := certified_left_unit_at P' C' (unitWord P') E' l positive cert' live
  simpa only [Δ, Q, d, E, Q', d', E', P', C', p', R', l, Syn.shift, modulus, width, unitWord, subst_fstT, subst_sndT,
    subst_productTable, subst_productVector, residueWordVector, subst_digitRows, subst_scalarVector] using
    exactUnit.eqTrans ((rem_eq_of_eq_rem (Common.pos_of_one_le positive) reduced).eqTrans reduced.eqSymm)

private theorem lift_equation_step (q D F S A B E X Y : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let mul := productVector Q T d
    let add := sumVector Q d
    let U := unitVector P
    (Γ ⊢[PRAAx] add (mul A B) E ≐ U) →
    (Γ ⊢[PRAAx] mul U E ≐ E) →
    (Γ ⊢[PRAAx] add (mul A X) Y ≐ U) →
    (Γ ⊢[PRAAx] add (mul A (add B (mul X E))) (mul Y E) ≐ U) := by
  intro C P Q d T mul add U base unit old
  have positive : Γ ⊢[PRAAx] le one Q := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have distribute := product_vector_add_right Q T d A B (mul X E) positive
  have assoc := (monic_raw_residue_tensor_assoc q D F S A X E hq hD hF).eqSymm
  have regroup := (sum_assoc Q d (mul A B) (mul (mul A X) E) (mul Y E) positive).eqTrans
    (sum_congr Q d (.eqRefl (mul A B)) (product_vector_add_left Q T d (mul A X) Y E positive).eqSymm)
  exact (sum_congr Q d (distribute.eqTrans (sum_congr Q d (.eqRefl (mul A B)) assoc)) (.eqRefl (mul Y E))).eqTrans
    (regroup.eqTrans ((sum_congr Q d (.eqRefl (mul A B)) ((product_congr Q T d old (.eqRefl E)).eqTrans unit)).eqTrans base))

private theorem geometric_equation (q D F S A B E n : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let mul := productVector Q T d
    let add := sumVector Q d
    let U := unitVector P
    (Γ ⊢[PRAAx] add (mul A B) E ≐ U) →
    (Γ ⊢[PRAAx] mul U E ≐ E) →
    (Γ ⊢[PRAAx] add (mul A (correctedInverse Q T d B E n)) (positivePower Q T d E n) ≐ U) := by
  intro C P Q d T mul add U base unit
  let q' := Syn.shift q
  let D' := Syn.shift D
  let F' := Syn.shift F
  let S' := Syn.shift S
  let A' := Syn.shift A
  let B' := Syn.shift B
  let E' := Syn.shift E
  let n' := Syn.shift n
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let Q' := modulus P'
  let d' := width P'
  let T' := productTable P' C'
  let mul' := productVector Q' T' d'
  let add' := sumVector Q' d'
  let U' := unitVector P'
  let t : PTm (k+1) := var 0
  let I : Fm PTm (k+1) :=
    add' (mul' A' (correctedInverse Q' T' d' B' E' t)) (positivePower Q' T' d' E' t) ≐ U'
  have atN : Γ ⊢[PRAAx] I.subst (Syn.inst n) := by
    refine qfIndUpTo n trivial ?_ ?_
    · have start := (sum_congr Q d (product_congr Q T d (.eqRefl A) (corrected_inverse_zero Q T d B E))
        (positive_power_zero Q T d E)).eqTrans base
      simpa only [I, C', P', Q', d', T', mul', add', U', q', D', F', S', A', B', E', t, Fm.subst_eq,
        subst_correctedInverse, subst_positivePower, subst_sumVector, subst_productVector, subst_rawPacketFromTensor,
        subst_monicProductWord, subst_productTable, modulus, width, unitWord, residueWordVector, subst_digitRows,
        subst_fstT, subst_sndT, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using start
    · refine .impI ?_
      let Δ := lt t n' :: I :: Γ.map Fm.shift
      let X := correctedInverse Q' T' d' B' E' t
      let Y := positivePower Q' T' d' E' t
      have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
        simpa only [Δ, F', q', D', Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk.wk
      have base' : Δ ⊢[PRAAx] add' (mul' A' B') E' ≐ U' := by
        simpa only [Δ, C, P, Q, d, T, add, mul, U, C', P', Q', d', T', add', mul', U', q', D', F', S', A', B', E',
          Fm.shift, Fm.subst_eq, Syn.shift, subst_sumVector, subst_productVector, subst_rawPacketFromTensor,
          subst_monicProductWord, subst_productTable, modulus, width, unitWord, residueWordVector, subst_digitRows,
          subst_fstT, subst_sndT] using base.shift.wk.wk
      have unit' : Δ ⊢[PRAAx] mul' U' E' ≐ E' := by
        simpa only [Δ, C, P, Q, d, T, mul, U, C', P', Q', d', T', mul', U', q', D', F', S', E',
          Fm.shift, Fm.subst_eq, Syn.shift, subst_productVector, subst_rawPacketFromTensor, subst_monicProductWord,
          subst_productTable, modulus, width, unitWord, residueWordVector, subst_digitRows, subst_fstT, subst_sndT] using
          unit.shift.wk.wk
      have old : Δ ⊢[PRAAx] I := Prf.hyp0.wk
      have step := lift_equation_step q' D' F' S' A' B' E' X Y
        (shift_two_le hq).wk.wk (Order.shift_one_le hD).wk.wk hF' base' unit' old
      have next := (sum_congr Q' d' (product_congr Q' T' d' (.eqRefl A') (corrected_inverse_succ Q' T' d' B' E' t))
        (positive_power_succ Q' T' d' E' t)).eqTrans step
      simpa only [Δ, I, C', P', Q', d', T', mul', add', U', q', D', F', S', A', B', E', n', t, Fm.subst_eq,
        subst_correctedInverse, subst_positivePower, subst_sumVector, subst_productVector, subst_rawPacketFromTensor,
        subst_monicProductWord, subst_productTable, modulus, width, unitWord, residueWordVector, subst_digitRows,
        subst_fstT, subst_sndT, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using next
  simpa only [I, C, P, Q, d, T, mul, add, U, C', P', Q', d', T', mul', add', U', q', D', F', S', A', B', E', t,
    Fm.subst_eq, subst_correctedInverse, subst_positivePower, subst_sumVector, subst_productVector, subst_rawPacketFromTensor,
    subst_monicProductWord, subst_productTable, modulus, width, unitWord, residueWordVector, subst_digitRows,
    subst_fstT, subst_sndT, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using atN

private theorem inverse_of_vanishing_residual (P C A X Y : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P))
    (vanishes : Γ ⊢[PRAAx] zeroCoordinates Y (width P))
    (eq : Γ ⊢[PRAAx] sumVector (modulus P) (width P)
      (productVector (modulus P) (productTable P C) (width P) A X) Y ≐ unitVector P) :
    Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) A X ≐ unitVector P := by
  refine packed_vectors_eq_of_entries (width P) _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (width P)) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let C' := Syn.shift C
  let A' := Syn.shift A
  let X' := Syn.shift X
  let Y' := Syn.shift Y
  let l : PTm (k+1) := var 0
  let Q := modulus P'
  let d := width P'
  let T := productTable P' C'
  let M := productVector Q T d A' X'
  have live : Δ ⊢[PRAAx] lt l d := by
    simpa only [Δ, d, P', l, Syn.shift, width, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (width P)))
  have positive : Δ ⊢[PRAAx] le one Q := by
    simpa only [P', Q, Syn.shift, modulus, subst_fstT] using (Order.shift_one_le hq).wk
  have zero' : Δ ⊢[PRAAx] zeroCoordinates Y' d := by
    simpa only [Y', d, P', Fm.shift, Syn.shift, subst_zeroCoordinates, width, subst_fstT, subst_sndT] using
      vanishes.shift.wk
  have east : Δ ⊢[PRAAx] sumVector Q d M Y' ≐ unitVector P' := by
    simpa only [P', C', A', X', Y', Q, d, T, M, Fm.shift, Fm.subst_eq, Syn.shift, modulus, width, unitWord,
      subst_fstT, subst_sndT, subst_productTable, subst_productVector, subst_sumVector, residueWordVector, subst_digitRows]
      using eq.shift.wk
  have pos := Common.pos_of_one_le positive
  have coordinate := product_vector_at Q T d A' X' l live
  have reduced : Δ ⊢[PRAAx] rem (entry M l) Q ≐ entry M l :=
    (rem_eq_of_eq_rem pos (by simpa only [M, productCoordinate] using coordinate)).eqTrans coordinate.eqSymm
  have remove := (sum_vector_at Q d M Y' l live).eqTrans
    ((congrAp2 remF ((congrAdd (.eqRefl (entry M l)) (zero_coordinates_at Y' d l zero' live)).eqTrans
      (add_zero (entry M l))) (.eqRefl Q)).eqTrans reduced)
  simpa only [Δ, P', C', A', X', Q, d, T, M, l, Syn.shift, modulus, width, unitWord, subst_fstT, subst_sndT,
    subst_productTable, subst_productVector, residueWordVector, subst_digitRows] using
    remove.eqSymm.eqTrans (entry_congr east (.eqRefl l))

/-- An inverse whose exact defect is a prime multiple lifts to an
exact inverse in the same actual monic residue packet at precision p^(n+1). -/
theorem monic_residue_unit_lift (q D F S p A B R n : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let E := scalarVector Q d p R
    (Γ ⊢[PRAAx] pw p (succ n) ≐ Q) →
    (Γ ⊢[PRAAx] sumVector Q d (productVector Q T d A B) E ≐ unitVector P) →
    (Γ ⊢[PRAAx] productVector Q T d A (correctedInverse Q T d B E n) ≐ unitVector P) := by
  intro C P Q d T E precision base
  have positive : Γ ⊢[PRAAx] le one Q := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have cert := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)
  have unit := unit_times_defect P C p R positive cert
  have formula := geometric_equation q D F S A B E n hq hD hF base unit
  have vanishes := monic_residue_prime_multiple_nilpotent q D F S p R n (le_trans le_one_two hq) hD precision
  exact inverse_of_vanishing_residual P C A (correctedInverse Q T d B E n) (positivePower Q T d E n)
    positive vanishes formula

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueUnitLift
