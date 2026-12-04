import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueScalar

/-!
# Positive powers of the prime-multiple defect

Use the literal Hecke product fold. A scalar factor in the repeated
element occurs to the matching power in the packed product.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueNilpotence

open_ipra exports
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector subst_productVector productFold subst_productFold product_fold_zero product_fold_succ)
open HeckeColengthResidueScalar
  (product_vector_scale_left scalar_vector_multiply scalar_vector_modulus_zero monic_product_vector_scale_right)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open TerminalJetResidueProducts (zeroCoordinates zero_coordinates_congr)

set_option autoImplicit false
set_option maxHeartbeats 530000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Fold a repeated factor, starting with that factor. This is its
power at exponent one more than the loop count. -/
def positivePower (q T D A n : PTm k) : PTm k := productFold (var 1) q T D A n A

ipra_subst positivePower [subst_productFold]

theorem positive_power_zero (q T D A : PTm k) :
    Γ ⊢[PRAAx] positivePower q T D A zero ≐ A :=
  product_fold_zero (var 1) q T D A A

theorem positive_power_succ (q T D A n : PTm k) :
    Γ ⊢[PRAAx] positivePower q T D A (succ n) ≐ productVector q T D (positivePower q T D A n) A := by
  simpa only [positivePower, inst2, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero] using
    product_fold_succ (Γ := Γ) (var 1) q T D A n A

private theorem scalar_congr (q d : PTm k) {s s' A A' : PTm k}
    (hs : Γ ⊢[PRAAx] s ≐ s') (hA : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] scalarVector q d s A ≐ scalarVector q d s' A' := by
  ipra_congr (scalarVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl q, .eqRefl d, hs, hA]

private theorem scaled_power_base (q T d p A : PTm k) :
    Γ ⊢[PRAAx] positivePower q T d (scalarVector q d p A) zero ≐
      scalarVector q d (pw p one) (positivePower q T d A zero) :=
  (positive_power_zero q T d _).eqTrans
    (scalar_congr q d (pw_one p).eqSymm (positive_power_zero q T d A).eqSymm)

private theorem scaled_power_step (q D F S p A t : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let pp := positivePower Q T d
    (Γ ⊢[PRAAx] pp (scalarVector Q d p A) t ≐ scalarVector Q d (pw p (succ t)) (pp A t)) →
    (Γ ⊢[PRAAx] pp (scalarVector Q d p A) (succ t) ≐ scalarVector Q d (pw p (succ (succ t))) (pp A (succ t))) := by
  intro C P Q d T pp old
  let E := scalarVector Q d p A
  let b := pw p (succ t)
  let W := pp A t
  let ret := productVector Q T d W A
  have hQ : Γ ⊢[PRAAx] le one Q := raw_packet_modulus_positive q D C S hq
  have replace : Γ ⊢[PRAAx] productVector Q T d (pp E t) E ≐
      productVector Q T d (scalarVector Q d b W) E := by
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl Q, .eqRefl T, .eqRefl d, old, .eqRefl E]
  have inside : Γ ⊢[PRAAx] productVector Q T d W E ≐ scalarVector Q d p ret :=
    monic_product_vector_scale_right q D F S p W A hq hD
  exact (positive_power_succ Q T d E t).eqTrans (replace.eqTrans
    ((product_vector_scale_left Q T d b W E hQ).eqTrans
      ((scalar_congr Q d (.eqRefl b) inside).eqTrans
        ((scalar_vector_multiply Q d b p ret hQ).eqTrans
          (scalar_congr Q d (pw_succ p (succ t)).eqSymm (positive_power_succ Q T d A t).eqSymm)))))

/-- The original monic product fold takes out one copy of the scalar
for every occurrence of its repeated factor. -/
theorem monic_residue_positive_power_scale (q D F S p A n : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    Γ ⊢[PRAAx] positivePower Q T d (scalarVector Q d p A) n ≐
      scalarVector Q d (pw p (succ n)) (positivePower Q T d A n) := by
  intro C P Q d T
  let q' := Syn.shift q
  let D' := Syn.shift D
  let F' := Syn.shift F
  let S' := Syn.shift S
  let p' := Syn.shift p
  let A' := Syn.shift A
  let n' := Syn.shift n
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let Q' := modulus P'
  let d' := width P'
  let T' := productTable P' C'
  let t : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := positivePower Q' T' d' (scalarVector Q' d' p' A') t ≐
    scalarVector Q' d' (pw p' (succ t)) (positivePower Q' T' d' A' t)
  have atN : Γ ⊢[PRAAx] I.subst (Syn.inst n) := by
    refine qfIndUpTo n trivial ?_ ?_
    · simpa only [I, C', P', Q', d', T', q', D', F', S', p', A', t, Fm.subst_eq, subst_positivePower,
        subst_scalarVector, subst_rawPacketFromTensor, subst_monicProductWord, subst_productTable, modulus, width,
        subst_fstT, subst_sndT, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_ap2, pw,
        ConciseIPRA.PTm.subst_succ] using scaled_power_base (Γ := Γ) Q T d p A
    · refine .impI ?_
      let Δ := lt t n' :: I :: Γ.map Fm.shift
      have old : Δ ⊢[PRAAx] I := Prf.hyp0.wk
      have step := scaled_power_step q' D' F' S' p' A' t (Order.shift_one_le hq).wk.wk
        (Order.shift_one_le hD).wk.wk old
      simpa only [I, Δ, C', P', Q', d', T', q', D', F', S', p', A', t, Fm.subst_eq, subst_positivePower,
        subst_scalarVector, subst_rawPacketFromTensor, subst_monicProductWord, subst_productTable, modulus, width,
        subst_fstT, subst_sndT, Syn.subst_var, Syn.repl_zero, subst_repl_shift, subst_ap2, pw,
        ConciseIPRA.PTm.subst_succ] using step
  simpa only [I, C', P', Q', d', T', q', D', F', S', p', A', t, C, P, Q, d, T, Fm.subst_eq, subst_positivePower,
    subst_scalarVector, subst_rawPacketFromTensor, subst_monicProductWord, subst_productTable, modulus, width,
    subst_fstT, subst_sndT, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, subst_ap2, pw,
    ConciseIPRA.PTm.subst_succ] using atN

/-- At prime-power precision, a prime-multiple vector vanishes
when raised to the precision exponent. -/
theorem monic_residue_prime_multiple_nilpotent (q D F S p A n : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    (Γ ⊢[PRAAx] pw p (succ n) ≐ Q) →
    (Γ ⊢[PRAAx] zeroCoordinates (positivePower Q T d (scalarVector Q d p A) n) d) := by
  intro C P Q d T precision
  let power := positivePower Q T d A n
  have hQ : Γ ⊢[PRAAx] le one Q := raw_packet_modulus_positive q D C S hq
  have reduction := (monic_residue_positive_power_scale q D F S p A n hq hD).eqTrans
    (scalar_congr Q d precision (.eqRefl power))
  exact zero_coordinates_congr d reduction.eqSymm (scalar_vector_modulus_zero Q d power hQ)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueNilpotence
