import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMinorProducts
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMinorGrouping

/-!
# The residue determinant has one live block at a cleared column

Every other block is zero because its permutation assigns the
cleared column to another row. The surviving terms are in the same
rank order as the column-deleted smaller determinant.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMinorBlock

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLastRowGrouping (reorderedBody reordered_body_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationPacking
  (grid subst_grid column minorRank unpackRank subst_unpackRank column_bound minor_rank_bound)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count words_nonempty digit digit_bound)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_spec)
open HeckeColengthResidueDeterminant
  (productTerm product_term_zero_at residueDeterminant signedResidueTerm subst_signedResidueTerm residue_determinant_as_signed_sum_at)
open HeckeColengthResidueMinorProducts (residue_other_minor_block_zero)
open HeckeColengthResidueMinorGrouping (outsideMinorBlock natural_sum_grouped natural_sum_only_minor_block)
open TerminalJetResidueProducts (zeroCoordinates subst_zeroCoordinates zero_coordinates_at rem_sum_factor)

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The chosen column is zero in every row before the last row. -/
def clearedBeforeLastRow (A m c D : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift m) ⟶ zeroCoordinates (cell (Syn.shift A) (var 0) (Syn.shift c)) (Syn.shift D))

ipra_subst clearedBeforeLastRow [subst_zeroCoordinates, subst_cell, Syn.subst_shift, Syn.shift_subst]

/-- A column zero in every live row annihilates the actual residue
determinant, without any multiplicative tensor hypotheses. -/
theorem residue_determinant_zero_of_zero_column (q T D U A m c l : PTm k)
    (hc : Γ ⊢[PRAAx] lt c m) (hl : Γ ⊢[PRAAx] lt l D)
    (cleared : Γ ⊢[PRAAx] clearedBeforeLastRow A m c D) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A m) l ≐ zero := by
  let f : PTm 2 := zero
  have read : Γ ⊢[PRAAx] entry (residueDeterminant q T D U A m) l ≐ rem (ap2 (sumF f) (count m) zero) q := by
    refine residue_determinant_as_signed_sum_at f q T D U A m l zero hl (.allI (.impI ?_))
    let s : PTm (k+1) := var 0
    let Δ := lt s (Syn.shift (count m)) :: Γ.map Fm.shift
    let q' := Syn.shift q
    let T' := Syn.shift T
    let D' := Syn.shift D
    let U' := Syn.shift U
    let A' := Syn.shift A
    let m' := Syn.shift m
    let c' := Syn.shift c
    let l' := Syn.shift l
    let r := digit m' (wordCode m' s) c'
    have hc' : Δ ⊢[PRAAx] lt c' m' := by
      simpa only [Δ, c', m', Fm.shift, subst_lt, Syn.shift] using hc.shift.wk
    have hl' : Δ ⊢[PRAAx] lt l' D' := by
      simpa only [Δ, l', D', Fm.shift, subst_lt, Syn.shift] using hl.shift.wk
    have all : Δ ⊢[PRAAx] clearedBeforeLastRow A' m' c' D' := by
      simpa only [Δ, A', m', c', D', Fm.shift, subst_clearedBeforeLastRow, Syn.shift] using cleared.shift.wk
    have atR : Δ ⊢[PRAAx] lt r m' ⟶ zeroCoordinates (cell A' r c') D' := by
      ipra_simpa_inst [clearedBeforeLastRow, Fm.subst_imp, subst_lt, subst_zeroCoordinates, subst_cell] using all.allE r
    have product := product_term_zero_at q' T' D' U' A' m' s c' hc' (atR.impE (digit_bound m' _ c' hc'))
    have ze := zero_coordinates_at _ D' l' product hl'
    have term : Δ ⊢[PRAAx] signedResidueTerm q' T' D' U' A' m' s l' ≐ zero :=
      (congrMul (.eqRefl _) ze).eqTrans (mul_zero _)
    simpa only [Δ, f, inst2, ConciseIPRA.PTm.subst_zero] using term.eqSymm
  exact read.eqTrans ((congrAp2 remF (sum_zeroB (count m) zero) (.eqRefl q)).eqTrans (rem_zero q))

private def termData (q T D U A n l : PTm k) : PTm k := pairVector 6 ![q,T,D,U,A,n,l]

ipra_subst termData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 7) : PTm k := pairVectorField 6 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 7) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i :=
  subst_pairVectorField σ 6 x i

private theorem field_at (q T D U A n l : PTm k) (i : Fin 7) :
    Γ ⊢[PRAAx] field (termData q T D U A n l) i ≐ ![q,T,D,U,A,n,l] i :=
  pairVectorField_eq 6 ![q,T,D,U,A,n,l] (.eqRefl _) i

private def determinantBody : PTm 2 :=
  signedResidueTerm (field (var 1) 0) (field (var 1) 1) (field (var 1) 2)
    (field (var 1) 3) (field (var 1) 4) (field (var 1) 5) (var 0) (field (var 1) 6)

private theorem determinant_body_at (q T D U A n l r : PTm k) :
    Γ ⊢[PRAAx] inst2 determinantBody r (termData q T D U A n l) ≐ signedResidueTerm q T D U A n r l := by
  simp only [determinantBody, inst2, subst_signedResidueTerm, subst_field, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ipra_congr (signedResidueTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [field_at q T D U A n l 0, field_at q T D U A n l 1, field_at q T D U A n l 2,
      field_at q T D U A n l 3, field_at q T D U A n l 4, field_at q T D U A n l 5, .eqRefl r,
      field_at q T D U A n l 6]

private theorem terms_reordered_at (q T D U A m l z : PTm k) :
    Γ ⊢[PRAAx] inst2 (reorderedBody determinantBody) z (pairT m (termData q T D U A (succ m) l)) ≐
      signedResidueTerm q T D U A (succ m) (unpackRank m z) l :=
  (reordered_body_at determinantBody m (termData q T D U A (succ m) l) z).eqTrans
    (determinant_body_at q T D U A (succ m) l (unpackRank m z))

/-- The actual retained block of the residue determinant at the
specified last-row column. -/
def residueLastRowBlock (q T D U A m c l : PTm k) : PTm k :=
  rem (ap2 (sumF (offB (reorderedBody determinantBody))) (count m)
    (pairT (count m*c) (pairT m (termData q T D U A (succ m) l)))) q

/-- Each position in the surviving block reads the original signed
term whose word inserts the last row label at the cleared column. -/
theorem residue_last_row_block_term_at (q T D U A m c l r : PTm k) :
    Γ ⊢[PRAAx] inst2 (offB (reorderedBody determinantBody)) r
      (pairT (count m*c) (pairT m (termData q T D U A (succ m) l))) ≐
      signedResidueTerm q T D U A (succ m) (unpackRank m (count m*c+r)) l :=
  (inst2_offB_pair (reorderedBody determinantBody) r (count m*c)
    (pairT m (termData q T D U A (succ m) l))).eqTrans (terms_reordered_at q T D U A m l (count m*c+r))

/-- Read the surviving block through a body with an explicit common
residue scalar, using the actual retained terms in the premise. -/
theorem residue_last_row_block_scale_sum_at (f : PTm 2) (q T D U A m c l a x : PTm k)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (count m)) ⟶
      rem (signedResidueTerm (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift U) (Syn.shift A)
        (succ (Syn.shift m)) (unpackRank (Syn.shift m) (Syn.shift (count m*c) + var 0)) (Syn.shift l)) (Syn.shift q) ≐
      rem (Syn.shift a * inst2 f (var 0) (Syn.shift x)) (Syn.shift q))) :
    Γ ⊢[PRAAx] residueLastRowBlock q T D U A m c l ≐ rem (a * rem (ap2 (sumF f) (count m) x) q) q := by
  let b := offB (reorderedBody determinantBody)
  let y := pairT (count m*c) (pairT m (termData q T D U A (succ m) l))
  have pos := Common.pos_of_one_le hq
  refine (rem_sum_factor b f (count m) q a y x hq ?_).eqTrans
    (rem_mul_congr pos (.eqRefl (rem a q)) (rem_rem' _ pos).eqSymm)
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift (count m)) :: Γ.map Fm.shift
  let m' := Syn.shift m
  let c' := Syn.shift c
  let q' := Syn.shift q
  have value := residue_last_row_block_term_at (Γ := Δ) q' (Syn.shift T) (Syn.shift D) (Syn.shift U)
    (Syn.shift A) m' c' (Syn.shift l) (var 0)
  have target : Δ ⊢[PRAAx] rem (signedResidueTerm q' (Syn.shift T) (Syn.shift D) (Syn.shift U)
      (Syn.shift A) (succ m') (unpackRank m' (count m'*c' + var 0)) (Syn.shift l)) q' ≐
        rem (Syn.shift a * inst2 f (var 0) (Syn.shift x)) q' := by
    simpa only [Δ, m', c', q', Syn.shift, subst_count, PTm.subst_mul] using
      h.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (count m)))
  simpa only [Δ, b, y, q', m', c', Syn.shift, subst_count, PTm.subst_mul, subst_pairT, subst_termData,
    ConciseIPRA.PTm.subst_succ] using (congrAp2 remF value (.eqRefl q')).eqTrans target

private theorem other_blocks_zero (q T D U A m c l : PTm k)
    (hc : Γ ⊢[PRAAx] lt c (succ m)) (hl : Γ ⊢[PRAAx] lt l D)
    (cleared : Γ ⊢[PRAAx] clearedBeforeLastRow A m c D) :
    Γ ⊢[PRAAx] outsideMinorBlock (reorderedBody determinantBody) m c (pairT m (termData q T D U A (succ m) l)) := by
  refine .allI (.impI (.impI ?_))
  let m' := Syn.shift m
  let c' := Syn.shift c
  let A' := Syn.shift A
  let D' := Syn.shift D
  let q' := Syn.shift q
  let T' := Syn.shift T
  let U' := Syn.shift U
  let l' := Syn.shift l
  let z : PTm (k+1) := var 0
  let Δ := neg (quo z (Syn.shift (count m)) ≐ c') :: lt z (Syn.shift (grid m)) :: Γ.map Fm.shift
  let p := column m' z
  let r := minorRank m' z
  have hz : Δ ⊢[PRAAx] lt z (grid m') := by
    simpa only [Δ, m', Syn.shift, subst_grid] using (Prf.hyp1 : Δ ⊢[PRAAx] lt z (Syn.shift (grid m)))
  have different : Δ ⊢[PRAAx] neg (c' ≐ p) := by
    have ne : Δ ⊢[PRAAx] neg (p ≐ c') := by
      simpa only [Δ, p, column, m', Syn.shift, subst_count] using
        (Prf.hyp0 : Δ ⊢[PRAAx] neg (quo z (Syn.shift (count m)) ≐ c'))
    exact Order.ne_symm ne
  have hc' : Δ ⊢[PRAAx] lt c' (succ m') := by
    simpa only [Δ, c', m', Syn.shift, ConciseIPRA.PTm.subst_succ] using (Order.shift_lt hc).wk.wk
  have clear' : Δ ⊢[PRAAx] clearedBeforeLastRow A' m' c' D' := by
    simpa only [Δ, A', m', c', D', Fm.shift, Syn.shift, subst_clearedBeforeLastRow] using cleared.shift.wk.wk
  have zeroProduct := residue_other_minor_block_zero q' T' D' U' A' m' c' p r hc' (column_bound m' z hz)
    (minor_rank_bound m' z) different clear'
  have packed : Δ ⊢[PRAAx] z ≐ count m'*p+r := (divide_spec (count m') z (words_nonempty m')).andE₁
  have zeroValue := zero_coordinates_at _ D' l' zeroProduct (Order.shift_lt hl).wk.wk
  have unpack : Δ ⊢[PRAAx] unpackRank m' z ≐ unpackRank m' (count m'*p+r) := by
    ipra_congr (unpackRank (var 0) (var 1) : PTm 2) with [.eqRefl m', packed]
  have signed : Δ ⊢[PRAAx] signedResidueTerm q' T' D' U' A' (succ m') (unpackRank m' (count m'*p+r)) l' ≐ zero := by
    unfold signedResidueTerm
    exact (congrMul (.eqRefl _) zeroValue).eqTrans (by ipra_ring)
  have signCongr : Δ ⊢[PRAAx] signedResidueTerm q' T' D' U' A' (succ m') (unpackRank m' z) l' ≐
      signedResidueTerm q' T' D' U' A' (succ m') (unpackRank m' (count m'*p+r)) l' := by
    ipra_congr (signedResidueTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl q', .eqRefl T', .eqRefl D', .eqRefl U', .eqRefl A', .eqRefl (succ m'), unpack, .eqRefl l']
  simpa only [outsideMinorBlock, Δ, q', T', D', U', A', m', c', l', z, Syn.shift, subst_pairT, subst_termData,
    ConciseIPRA.PTm.subst_succ] using (terms_reordered_at q' T' D' U' A' m' l' z).eqTrans (signCongr.eqTrans signed)

/-- In a cleared column, the literal residue determinant coordinate
is the one block read by the ordered smaller minor. -/
theorem residue_determinant_one_minor_block_at (q T D U A m c l : PTm k)
    (hc : Γ ⊢[PRAAx] lt c (succ m)) (hl : Γ ⊢[PRAAx] lt l D)
    (cleared : Γ ⊢[PRAAx] clearedBeforeLastRow A m c D) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A (succ m)) l ≐ residueLastRowBlock q T D U A m c l := by
  let x := termData q T D U A (succ m) l
  have actual := residue_determinant_as_signed_sum_at determinantBody q T D U A (succ m) l x hl
    (.allI (.impI (by
      simpa only [x, Syn.shift, subst_termData, ConciseIPRA.PTm.subst_succ] using
        determinant_body_at (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift U) (Syn.shift A)
          (succ (Syn.shift m)) (Syn.shift l) (var 0))))
  have restricted := natural_sum_only_minor_block (reorderedBody determinantBody) m c (pairT m x) hc
    (other_blocks_zero q T D U A m c l hc hl cleared)
  exact actual.eqTrans (congrAp2 remF ((natural_sum_grouped determinantBody m x).eqTrans restricted) (.eqRefl q))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMinorBlock
