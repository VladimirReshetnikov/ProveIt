import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueUnitLift
import IPRADerivations.Foundations.ChineseRemainder

/-!
# Compute the defect from agreement at the residue prime

Divide each coordinate of the exact difference by the prime. The
packet modulus is added before subtraction, so this program uses only
nonnegative arithmetic at every coordinate.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResiduePrimeDefect

open_ipra exports
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_spec remainder_small)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_vector_at packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueUnitLift (correctedInverse monic_residue_unit_lift)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalJetResidueProducts (productCoordinate equalResidues subst_equalResidues)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def defectData (q p U M : PTm k) : PTm k := pairVector 3 ![q,p,U,M]
ipra_subst defectData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 4) : PTm k := pairVectorField 3 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 4) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 3 x i

private theorem field_at (q p U M : PTm k) (i : Fin 4) :
    Γ ⊢[PRAAx] field (defectData q p U M) i ≐ ![q,p,U,M] i :=
  pairVectorField_eq 3 ![q,p,U,M] (.eqRefl _) i

private def defectBody : PTm 2 :=
  let x := var 1
  let l := var 0
  quo (monus (field x 0 + entry (field x 2) l) (entry (field x 3) l)) (field x 1)

/-- The coordinatewise quotient of the lifted inverse defect. -/
def primeDefectQuotient (q p D U M : PTm k) : PTm k :=
  sequence defectBody D (defectData q p U M)

ipra_subst primeDefectQuotient [subst_sequence, subst_defectData]

theorem prime_defect_quotient_at (q p D U M l : PTm k) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (primeDefectQuotient q p D U M) l ≐
      quo (monus (q+entry U l) (entry M l)) p := by
  refine (sequence_decode defectBody hl).eqTrans ?_
  simp only [defectBody, inst2, quo, subst_ap2, PTm.subst_monus, PTm.subst_add, subst_field, subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 quoF (congrMonus (congrAdd (field_at q p U M 0)
    (entry_congr (field_at q p U M 2) (.eqRefl l))) (entry_congr (field_at q p U M 3) (.eqRefl l)))
    (field_at q p U M 1)

private theorem remainder_defect (q p c m u : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (multiple : Γ ⊢[PRAAx] q ≐ p*c)
    (hm : Γ ⊢[PRAAx] lt m q) (hu : Γ ⊢[PRAAx] lt u q)
    (agreement : Γ ⊢[PRAAx] rem m p ≐ rem u p) :
    Γ ⊢[PRAAx] rem (m + rem (p * quo (monus (q+u) m) p) q) q ≐ u := by
  let x := monus (q+u) m
  have posQ := Common.pos_of_one_le hq
  have posP := Common.pos_of_one_le hp
  have hle : Γ ⊢[PRAAx] le m (q+u) := le_trans (le_of_lt hm) (le_add_right q u)
  have exactSum : Γ ⊢[PRAAx] m+x ≐ q+u := (eq_add_of_le hle).eqSymm
  have hmP : Γ ⊢[PRAAx] rem (q+u) p ≐ rem u p :=
    (congrAp2 remF ((add_comm q u).eqTrans (congrAdd (.eqRefl u) multiple)) (.eqRefl p)).eqTrans (rem_add_mul' posP)
  have zero : Γ ⊢[PRAAx] rem x p ≐ zero :=
    (rem_of_balanced_add posP ((add_comm x m).eqTrans exactSum) (zero_add u) agreement hmP).eqTrans (rem_zero p)
  have factor : Γ ⊢[PRAAx] x ≐ p*quo x p :=
    (divide_spec p x hp).andE₁.eqTrans ((congrAdd (.eqRefl (p*quo x p)) zero).eqTrans (add_zero _))
  have hmQ : Γ ⊢[PRAAx] rem (q+u) q ≐ rem u q :=
    (congrAp2 remF ((add_comm q u).eqTrans (congrAdd (.eqRefl u) ((mul_comm q one).eqTrans (one_mul q)).eqSymm)) (.eqRefl q)).eqTrans (rem_add_mul' posQ)
  exact (rem_add_congr posQ (.eqRefl _) (rem_rem' (p*quo x p) posQ)).eqTrans
    ((congrAp2 remF ((congrAdd (.eqRefl m) factor.eqSymm).eqTrans exactSum) (.eqRefl q)).eqTrans
      (hmQ.eqTrans (remainder_small q u hq hu)))

/-- Prime coordinate agreement of the actual product and packet
unit constructs the exact prime-multiple defect equation. -/
theorem prime_congruent_product_defect (P C p c A B : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hp : Γ ⊢[PRAAx] le one p)
    (multiple : Γ ⊢[PRAAx] modulus P ≐ p*c) :
    let q := modulus P
    let D := width P
    let T := productTable P C
    let U := unitVector P
    let M := productVector q T D A B
    let R := primeDefectQuotient q p D U M
    (Γ ⊢[PRAAx] equalResidues p D M U) →
    (Γ ⊢[PRAAx] sumVector q D M (scalarVector q D p R) ≐ U) := by
  intro q D T U M R agreement
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let C' := Syn.shift C
  let p' := Syn.shift p
  let c' := Syn.shift c
  let A' := Syn.shift A
  let B' := Syn.shift B
  let q' := modulus P'
  let D' := width P'
  let T' := productTable P' C'
  let U' := unitVector P'
  let M' := productVector q' T' D' A' B'
  let R' := primeDefectQuotient q' p' D' U' M'
  let l : PTm (k+1) := var 0
  let u := entry U' l
  let m := entry M' l
  have live : Δ ⊢[PRAAx] lt l D' := by
    simpa only [Δ, l, D, D', P', Syn.shift, width, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift D))
  have qPositive : Δ ⊢[PRAAx] le one q' := by
    simpa only [q', P', Syn.shift, modulus, subst_fstT] using (Order.shift_one_le hq).wk
  have productBound : Δ ⊢[PRAAx] lt m q' := by
    have mRead := product_vector_at q' T' D' A' B' l live
    exact lt_congr mRead.eqSymm (.eqRefl q') (by unfold productCoordinate; exact rem_lt _ _ qPositive)
  have unitBound : Δ ⊢[PRAAx] lt u q' := by
    have uRead := residue_word_vector_at q' D' (unitWord P') l live
    exact lt_congr uRead.eqSymm (.eqRefl q') (rem_lt _ _ qPositive)
  have multiple' : Δ ⊢[PRAAx] q' ≐ p'*c' := by
    simpa only [p', c', q', P', Fm.shift, Fm.subst_eq, Syn.shift, modulus, subst_fstT, PTm.subst_mul] using
      multiple.shift.wk
  have agreementAt : Δ ⊢[PRAAx] rem m p' ≐ rem u p' := by
    have agreement' : Δ ⊢[PRAAx] equalResidues p' D' M' U' := by
      simpa only [p', D, D', q, q', T, T', U, U', M, M', P', C', A', B', Fm.shift, Syn.shift, subst_equalResidues,
        subst_productVector, subst_productTable, subst_digitRows, residueWordVector, modulus, width, unitWord, subst_fstT, subst_sndT] using
        agreement.shift.wk
    have rule : Δ ⊢[PRAAx] lt l D' ⟶ rem m p' ≐ rem u p' := by
      ipra_simpa_inst [equalResidues, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_ap2, m, u] using
        Prf.allE l agreement'
    exact rule.impE live
  have defect := (scalar_vector_at q' D' p' R' l live).eqTrans
    (congrAp2 remF (congrMul (.eqRefl p') (prime_defect_quotient_at q' p' D' U' M' l live)) (.eqRefl q'))
  have conclusion := (sum_vector_at q' D' M' (scalarVector q' D' p' R') l live).eqTrans
    ((congrAp2 remF (congrAdd (.eqRefl m) defect) (.eqRefl q')).eqTrans
      (remainder_defect q' p' c' m u qPositive (Order.shift_one_le hp).wk multiple' productBound unitBound agreementAt))
  simpa only [Δ, l, u, D, q, T, U, M, R, D', q', T', U', M', R', P', C', p', A', B', Syn.shift, modulus, width, unitWord, unitVector,
    subst_fstT, subst_sndT, subst_productTable, subst_productVector, subst_scalarVector, subst_sumVector,
    subst_primeDefectQuotient, residueWordVector, subst_digitRows] using conclusion

/-- Coordinate agreement at the residue prime suffices to construct
the exact inverse in the same generated prime-power packet. -/
theorem monic_residue_unit_lift_of_prime_congruence (q D F S p A B n : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hp : Γ ⊢[PRAAx] le one p) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let U := unitVector P
    let M := productVector Q T d A B
    let R := primeDefectQuotient Q p d U M
    (Γ ⊢[PRAAx] pw p (succ n) ≐ Q) →
    (Γ ⊢[PRAAx] equalResidues p d M U) →
    (Γ ⊢[PRAAx] productVector Q T d A (correctedInverse Q T d B (scalarVector Q d p R) n) ≐ U) := by
  intro C P Q d T U M R precision agreement
  have positive : Γ ⊢[PRAAx] le one Q := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have multiple : Γ ⊢[PRAAx] Q ≐ p*pw p n := precision.eqSymm.eqTrans ((pw_succ p n).eqTrans (mul_comm _ _))
  exact monic_residue_unit_lift q D F S p A B R n hq hD hF precision
    (prime_congruent_product_defect P C p (pw p n) A B positive hp multiple agreement)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResiduePrimeDefect
