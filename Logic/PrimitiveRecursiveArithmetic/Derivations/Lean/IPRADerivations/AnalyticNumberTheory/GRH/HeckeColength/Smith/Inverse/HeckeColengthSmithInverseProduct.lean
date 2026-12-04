import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Inverse.HeckeColengthSmithRowInverse
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProduct

/-! The literal inverse Smith coefficient matrix acts as its bounded
positive-quotient shear under ordinary residue matrix multiplication. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithInverseProduct

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientSum (carry_dot_sum_two_indices)
open HeckeColengthCarryCoefficientSupport (carryDotTerm subst_carryDotTerm)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix)
open HeckeColengthCarryPrefixCells
  (fixed_carry_shear_prefix_pivot_cell_at fixed_carry_shear_prefix_nonpivot_cell_at)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (zeroVector unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_certified)
open HeckeColengthResidueAdd (sum_vector_at)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect residue_matrix_product_rect_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates product_vector_zero)
open HeckeColengthSmithRowInverse (smithRowInverseMatrix subst_smithRowInverseMatrix
  smith_row_inverse_diagonal_at smith_row_inverse_off_at)
open TerminalJetResidueProducts (zero_coordinates_at zero_coordinates_congr)

set_option autoImplicit false
set_option maxHeartbeats 880000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The actual inverse coefficients have the same bounded two-address support
as forward Smith carrying, with a positive pivot-column coefficient. -/
theorem smith_inverse_dot_support (P C A X r c n i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let M := smithRowInverseMatrix P C A r c n
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift n) ⟶ neg ((var 0) ≐ Syn.shift i) ⟶
      neg ((var 0) ≐ Syn.shift r) ⟶
        carryDotTerm (Syn.shift P) (Syn.shift C) (Syn.shift M) (Syn.shift X)
          (Syn.shift i) (Syn.shift j) (var 0) (Syn.shift l) ≐ zero) := by
  intro M
  refine .allI (.impI (.impI (.impI ?_)))
  let P' := Syn.shift P
  let C' := Syn.shift C
  let A' := Syn.shift A
  let X' := Syn.shift X
  let n' := Syn.shift n
  let r' := Syn.shift r
  let c' := Syn.shift c
  let i' := Syn.shift i
  let j' := Syn.shift j
  let l' := Syn.shift l
  let D := width P'
  let s : PTm (k+1) := var 0
  let Δ := neg (s ≐ r') :: neg (s ≐ i') :: lt s n' :: Γ.map Fm.shift
  let M' := smithRowInverseMatrix P' C' A' r' c' n'
  have idx : Δ ⊢[PRAAx] lt s n' := Prf.hyp0.wk.wk
  have live : Δ ⊢[PRAAx] lt l' D := by
    simpa only [Δ, l', D, P', Syn.shift, width, subst_fstT, subst_sndT] using (Order.shift_lt hl).wk.wk.wk
  have off : Δ ⊢[PRAAx] neg (i' ≐ s) := Order.ne_symm Prf.hyp0.wk
  have coefficient := smith_row_inverse_off_at P' C' A' r' c' n' i' s (Order.shift_lt hi).wk.wk.wk idx off Prf.hyp0
  have cleared := zero_coordinates_congr D coefficient.eqSymm (packed_zero_coordinates (modulus P') D)
  have res := product_vector_zero (modulus P') (productTable P' C') D (cell M' i' s) (cell X' s j') (.orI₁ cleared)
  have zeroed : Δ ⊢[PRAAx] carryDotTerm P' C' M' X' i' j' s l' ≐ zero := zero_coordinates_at _ D l' res live
  simpa only [Δ, M, M', P', C', A', X', r', c', n', i', j', l', s, Syn.shift, subst_smithRowInverseMatrix] using zeroed

/-- Ordinary rectangle multiplication by the literal inverse coefficients
reads the same row as executing the inverse bounded shear. -/
theorem monic_smith_inverse_product_at (q D F S A X r c n N i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (capacity : Γ ⊢[PRAAx] le n N)
    (hr : Γ ⊢[PRAAx] lt r n) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j N) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let M := smithRowInverseMatrix P C A r c n
    let G := fixedCarryShearPrefix P C X M N r n
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C M X n N) i j) l ≐ rem (entry (cell G i j) l) Q) := by
  intro C P Q M G hl
  let d := width P
  let T := productTable P C
  let term t := carryDotTerm P C M X i j t l
  have positive := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have pos := Common.pos_of_one_le positive
  have cert := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)
  have hiN := lt_of_lt_of_le hi capacity
  have hrN := lt_of_lt_of_le hr capacity
  have total := carry_dot_sum_two_indices P C M X n r i j l hi hr (smith_inverse_dot_support P C A X r c n i j l hi hl)
  have diag := smith_row_inverse_diagonal_at P C A r c n i hi
  have diagonal : Γ ⊢[PRAAx] term i ≐ rem (entry (cell X i j) l) Q := by
    refine (?_ : Γ ⊢[PRAAx] term i ≐ entry (productVector Q T d (unitVector P) (cell X i j)) l).eqTrans
      (certified_left_unit_at P C (unitWord P) (cell X i j) l positive cert hl)
    unfold term carryDotTerm
    ipra_congr (entry (productVector (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) : PTm 6)
      with [.eqRefl Q, .eqRefl T, .eqRefl d, diag, .eqRefl (cell X i j), .eqRefl l]
  refine (residue_matrix_product_rect_at P C M X n N i j l hi hj hl).eqTrans (.orE (eq_or_ne i r) ?_ ?_)
  · let Δ := (i ≐ r) :: Γ
    have same : Δ ⊢[PRAAx] i ≐ r := Prf.hyp0
    have select : Δ ⊢[PRAAx] sel (eqb i r) zero (term i) ≐ zero := sel_one (eqb_of_eq same)
    have atPivot : Δ ⊢[PRAAx] term r ≐ term i := by
      unfold term
      ipra_congr (carryDotTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
        with [.eqRefl P, .eqRefl C, .eqRefl M, .eqRefl X, .eqRefl i, .eqRefl j, same.eqSymm, .eqRefl l]
    have pre := total.wk.eqTrans ((congrAdd select (atPivot.eqTrans diagonal.wk)).eqTrans (zero_add _))
    have keep : Δ ⊢[PRAAx] cell G i j ≐ cell X i j :=
      (entry_congr (entry_congr (.eqRefl G) same) (.eqRefl j)).eqTrans
        ((fixed_carry_shear_prefix_pivot_cell_at P C X M N r n j hrN hj).wk.eqTrans
          (entry_congr (entry_congr (.eqRefl X) same.eqSymm) (.eqRefl j)))
    exact (congrAp2 remF pre (.eqRefl Q)).eqTrans ((rem_rem' _ pos.wk).eqTrans
      (congrAp2 remF (entry_congr keep.eqSymm (.eqRefl l)) (.eqRefl Q)))
  · let Δ := neg (i ≐ r) :: Γ
    have off : Δ ⊢[PRAAx] neg (i ≐ r) := Prf.hyp0
    have select : Δ ⊢[PRAAx] sel (eqb i r) zero (term i) ≐ term i := sel_zero (eqb_of_ne off)
    have pre := total.wk.eqTrans (congrAdd (select.eqTrans diagonal.wk) (.eqRefl (term r)))
    have remsum : Δ ⊢[PRAAx] rem (rem (entry (cell X i j) l) Q + term r) Q ≐
        rem (entry (cell X i j) l + term r) Q :=
      rem_add_congr pos.wk (rem_rem' _ pos.wk) (.eqRefl (rem (term r) Q))
    have modentry := (entry_congr (fixed_carry_shear_prefix_nonpivot_cell_at P C X M N r n i j
      hrN.wk hiN.wk hj.wk hi.wk off) (.eqRefl l)).eqTrans
      (sum_vector_at Q d (cell X i j) (productVector Q T d (cell M i r) (cell X r j)) l hl.wk)
    exact (congrAp2 remF pre (.eqRefl Q)).eqTrans
      (remsum.eqTrans (rem_eq_of_eq_rem pos.wk modentry).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithInverseProduct
