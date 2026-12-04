import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithNormalizedDiagonal
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithNormalizedSuffix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueSuffixInverse

/-! The normalized projection of the original emitted basis has an
explicit determinant inverse. Both determinant and inverse consume the
same original row and column addresses. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueDiagonalInverse (residueDiagonalInverse subst_residueDiagonalInverse)
open HeckeColengthResidueInverseSearch (residueInverse residue_inverse_of_product)
open HeckeColengthResidueSuffixInverse (residueSuffixDeterminant subst_residueSuffixDeterminant
  monic_residue_suffix_inverse_zero monic_residue_suffix_inverse_succ residue_suffix_full_determinant)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit subst_smithCanonicalBit)
open HeckeColengthSmithElimination (smithState subst_smithState)
open HeckeColengthSmithEliminationDeterminant
  (smithDeterminantPaid subst_smithDeterminantPaid smithStateDeterminant subst_smithStateDeterminant)
open HeckeColengthSmithNormalizedDiagonal (monic_smith_paid_normalized_diagonal_unit)
open HeckeColengthSmithNormalizedProjection (smithNormalizedProjection subst_smithNormalizedProjection)
open HeckeColengthSmithNormalizedSuffix (monic_smith_paid_normalized_suffix_clear)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The determinant of the trailing square selected by the original
backward height is inverted by the literal bounded diagonal program. -/
theorem monic_smith_paid_normalized_suffix_inverse (p D S A n U H W t : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (bound : Γ ⊢[PRAAx] le t n) :
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let N := smithNormalizedProjection P C p (succ H) A n U
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] productVector Q (productTable P C) d
      (residueSuffixDeterminant P C N (monus n t) t) (residueDiagonalInverse P C N n t) ≐ unitVector P) := by
  intro q F C P Q d N canon paid
  let T := productTable P C
  let P' := Syn.shift P
  let C' := Syn.shift C
  let N' := Syn.shift N
  let Q' := Syn.shift Q
  let d' := Syn.shift d
  let T' := Syn.shift T
  let unit' := Syn.shift (unitVector P)
  let n' := Syn.shift n
  let i : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := productVector Q' T' d'
    (residueSuffixDeterminant P' C' N' (monus n' i) i) (residueDiagonalInverse P' C' N' n' i) ≐ unit'
  have upto : Γ ⊢[PRAAx] I.subst (Syn.inst t) := by
    refine qfIndUpTo t trivial ?_ ?_
    · have hp := (prime_of_test hpc).andE₁
      have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
      have hF := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
      have base := monic_residue_suffix_inverse_zero q D F S N n hq hD hF
      simpa only [I, Q', T', d', P', C', N', n', unit', i, Fm.subst_eq, subst_productVector, PTm.subst_monus,
        subst_residueSuffixDeterminant, subst_residueDiagonalInverse, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt i (Syn.shift t) :: I :: Γ.map Fm.shift
      let p' := Syn.shift p
      let D' := Syn.shift D
      let S' := Syn.shift S
      let A' := Syn.shift A
      let U' := Syn.shift U
      let H' := Syn.shift H
      let W' := Syn.shift W
      let q₁ := pw p' (succ H')
      let F₁ := prescribedMonicWord p' (succ H') D'
      let C₁ := monicProductWord q₁ D' F₁
      let P₁ := rawPacketFromTensor q₁ D' C₁ S'
      let N₁ := smithNormalizedProjection P₁ C₁ p' (succ H') A' n' U'
      let o := monus n' (succ i)
      have prime : Δ ⊢[PRAAx] le one (ap1 primeCode p') := by
        simpa only [p', Syn.shift, subst_ap1] using (Order.shift_one_le hpc).wk.wk
      have degree : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk.wk
      have fit : Δ ⊢[PRAAx] lt (firstMonicIrreducibleWord p' D') (pw p' D') := by
        simpa only [p', D', Syn.shift, subst_firstMonicIrreducibleWord, pw, subst_ap2] using (Order.shift_lt found).wk.wk
      have canon₁ : Δ ⊢[PRAAx] smithCanonicalBit (modulus P₁) (width P₁) A' n' ≐ one := by
        simpa only [P₁, C₁, q₁, F₁, p', D', S', H', A', n', P, C, q, F, Q, d, Fm.shift, Fm.subst_eq, Syn.shift,
          subst_smithCanonicalBit, modulus, width, subst_fstT, subst_sndT, subst_rawPacketFromTensor,
          subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ,
          ConciseIPRA.PTm.subst_zero] using canon.shift.wk.wk
      have paid₁ : Δ ⊢[PRAAx] smithDeterminantPaid P₁ C₁ p' H'
          (smithStateDeterminant P₁ C₁ U' (smithState A' n' zero U')) W' := by
        simpa only [P₁, C₁, q₁, F₁, p', D', S', H', A', n', U', W', P, C, q, F, Fm.shift, Syn.shift,
          subst_smithDeterminantPaid, subst_smithStateDeterminant, subst_smithState, subst_rawPacketFromTensor,
          subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ,
          ConciseIPRA.PTm.subst_zero] using paid.shift.wk.wk
      have hp := (prime_of_test prime).andE₁
      have hq : Δ ⊢[PRAAx] le two q₁ := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H')))
      have hF := lift_monic_word_lt p' q₁ D' (firstMonicIrreducibleWord p' D') (le_trans le_one_two hq)
      have positive := raw_packet_modulus_positive q₁ D' C₁ S' (le_trans le_one_two hq)
      have live : Δ ⊢[PRAAx] lt i n' :=
        lt_of_lt_of_le Prf.hyp0 (Order.shift_le bound).wk.wk
      have pivotLive : Δ ⊢[PRAAx] lt o n' := Common.monus_succ_lt n' i live
      have size : Δ ⊢[PRAAx] le (o + succ i) n' :=
        le_congr ((eq_add_of_le live).eqTrans (add_comm (succ i) o)) (.eqRefl n') (le_refl n')
      have clear := monic_smith_paid_normalized_suffix_clear p' D' S' A' n' U' H' W' o i
        prime degree fit size canon₁ paid₁
      have inverse := residue_inverse_of_product P₁ C₁ (cell N₁ o o) _ positive
        (monic_smith_paid_normalized_diagonal_unit p' D' S' A' n' U' H' W' o prime degree fit pivotLive canon₁ paid₁)
      have prior : Δ ⊢[PRAAx] productVector (modulus P₁) (productTable P₁ C₁) (width P₁)
          (residueSuffixDeterminant P₁ C₁ N₁ (monus n' i) i) (residueDiagonalInverse P₁ C₁ N₁ n' i) ≐ unitVector P₁ := by
        simpa only [Δ, I, Q', T', d', P', C', N', n', i, unit', T, Q, d, N, P, C, q, F, P₁, C₁, N₁, q₁, F₁,
          p', D', S', A', U', H', Syn.shift, modulus, width, unitVector, unitWord, residueWordVector,
          subst_digitRows, subst_fstT, subst_sndT, HeckeColengthPackedProducts.subst_productTable,
          subst_smithNormalizedProjection, subst_rawPacketFromTensor, subst_monicProductWord,
          subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ] using (Prf.hyp0.wk : Δ ⊢[PRAAx] I)
      have next := monic_residue_suffix_inverse_succ q₁ D' F₁ S' N₁ n' i hq degree hF live clear inverse prior
      simp only [I, Q', T', d', P', C', N', n', unit', i, Fm.subst_eq, subst_productVector, PTm.subst_monus,
        subst_residueSuffixDeterminant, subst_residueDiagonalInverse, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      simpa only [Δ, I, Q', T', d', P', C', N', n', i, unit', T, Q, d, N, P, C, q, F, P₁, C₁, N₁, q₁, F₁,
        p', D', S', A', U', H', ConciseIPRA.PTm.subst_succ,
        Syn.shift, modulus, width, unitVector, unitWord, residueWordVector, subst_digitRows, subst_fstT, subst_sndT,
        HeckeColengthPackedProducts.subst_productTable, subst_smithNormalizedProjection, subst_rawPacketFromTensor,
        subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2] using next
  simpa only [I, Q', T', d', P', C', N', n', unit', i, Fm.subst_eq, subst_productVector, PTm.subst_monus,
    subst_residueSuffixDeterminant, subst_residueDiagonalInverse, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using upto

/-- The actual normalized Smith projection has an invertible residue
determinant at the original packet precision. -/
theorem monic_smith_paid_normalized_determinant_inverse (p D S A n U H W : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let N := smithNormalizedProjection P C p (succ H) A n U
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] productVector Q T d
      (residueDeterminant Q T d (unitVector P) N n) (residueDiagonalInverse P C N n n) ≐ unitVector P) := by
  intro q F C P Q d T N canon paid
  have suffix := monic_smith_paid_normalized_suffix_inverse p D S A n U H W n hpc hD found (le_refl n) canon paid
  have hp := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le one q := le_trans (le_trans le_one_two hp) (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have pos := raw_packet_modulus_positive q D C S hq
  have shift : Γ ⊢[PRAAx] residueSuffixDeterminant P C N (monus n n) n ≐ residueSuffixDeterminant P C N zero n := by
    ipra_congr (residueSuffixDeterminant (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl P, .eqRefl C, .eqRefl N, monus_self n, .eqRefl n]
  have exactDet := shift.eqTrans (residue_suffix_full_determinant P C N n pos)
  refine (?_ : Γ ⊢[PRAAx] productVector Q T d (residueDeterminant Q T d (unitVector P) N n)
        (residueDiagonalInverse P C N n n) ≐
      productVector Q T d (residueSuffixDeterminant P C N (monus n n) n) (residueDiagonalInverse P C N n n)).eqTrans suffix
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl Q, .eqRefl T, .eqRefl d, exactDet.eqSymm, .eqRefl (residueDiagonalInverse P C N n n)]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedDeterminant
