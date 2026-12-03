import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowIndependence
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition

/-!
# Full computed row rank from a presented right inverse

A rectangular coefficient table with an actual right inverse has full
computed transpose rank. The certificate compares the literal finite
matrix product to the identity at every bounded entry.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalCertifiedRowRank

open_ipra exports
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalHorner (qzero)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRankNullityCriterion (rank rank_bound zeroVector zero_nonzero_absurd)
open GaussianRationalRightInverseRank (identityCells identityRow subst_identityRow subst_identityCells identity_dot)
open GaussianRationalRightMapComposition (left_map_preserves_null)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRowElimination (nullRows null_at)
open GaussianRationalRowIndependence (transpose transpose_lookup transpose_shape subst_transpose)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianTranslatedNonconstant (recode recode_congr subst_recode)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem swap_delta (i j : PTm n) : Γ ⊢[PRAAx] delta i j ≐ delta j i := by
  refine .orE (eq_or_ne i j) ?_ ?_
  · exact (delta_equal i j Prf.hyp0).eqTrans
      (delta_equal j i (Prf.hyp0 : (i ≐ j) :: Γ ⊢[PRAAx] i ≐ j).eqSymm).eqSymm
  · exact (delta_unequal i j Prf.hyp0).eqTrans
      (delta_unequal j i (Order.ne_symm Prf.hyp0)).eqSymm

private theorem identity_at (A N i j : PTm n) (h : Γ ⊢[PRAAx] identityCells A N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] recode (cell A i j) ≐ delta i j := by
  have row : Γ ⊢[PRAAx] lt i N ⟶ identityRow A N i := by
    simpa only [identityCells,Fm.subst_imp,subst_lt,subst_identityRow,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] using h.allE i
  have checked : Γ ⊢[PRAAx] lt j N ⟶ recode (cell A i j) ≐ delta i j := by
    simpa only [identityRow,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_recode,subst_cell,subst_delta,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using (Prf.impE row hi).allE j
  exact .impE checked hj

/-- The scalar dot product for transposed rectangular factors reverses the factors and indices. -/
theorem transpose_scalar_dot (B U N L i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] scalarDot (transpose U L N) (transpose B N L) L i j ≐ scalarDot B U L j i := by
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let B' := Syn.shift B
  let U' := Syn.shift U
  let N' := Syn.shift N
  let L' := Syn.shift L
  let i' := Syn.shift i
  let j' := Syn.shift j
  let k : PTm (n + 1) := var 0
  let Δ := lt k L' :: Γ.map Fm.shift
  have a := transpose_lookup (Γ := Δ) U' L' N' i' k (Order.shift_lt hi).wk Prf.hyp0
  have b := transpose_lookup (Γ := Δ) B' N' L' k j' Prf.hyp0 (Order.shift_lt hj).wk
  have left := (scalar_body_at _ _ _ _ _).eqTrans (qmul_congr a b)
  have right := (scalar_body_at (Γ := Δ) B' U' j' i' k).eqSymm
  simpa only [Δ,B',U',N',L',i',j',k,Syn.shift,subst_scalarData,subst_transpose] using
    left.eqTrans ((qmul_commutative _ _).eqTrans right)

/-- The right inverse supplies a left inverse for the transposed coefficient table. -/
theorem transpose_identity (B U N L : PTm n)
    (h : Γ ⊢[PRAAx] identityCells (rightMap B U N L N) N) :
    Γ ⊢[PRAAx] identityCells (rightMap (transpose U L N) (transpose B N L) N L N) N := by
  refine .allI (.impI (.allI (.impI ?_)))
  let B' := Syn.shift (Syn.shift B)
  let U' := Syn.shift (Syn.shift U)
  let N' := Syn.shift (Syn.shift N)
  let L' := Syn.shift (Syn.shift L)
  let Δ := lt (var 0) N' :: (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift).map Fm.shift
  let i : PTm (n + 2) := var 1
  let j : PTm (n + 2) := var 0
  have hi : Δ ⊢[PRAAx] lt i N' :=
    (Order.shift_lt (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
      (a := var 0) (b := Syn.shift N) Prf.hyp0).wk
  have hj : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
  have hs : Δ ⊢[PRAAx] identityCells (rightMap B' U' N' L' N') N' := by
    simpa only [Δ,B',U',N',L',List.map_cons,Fm.shift,Syn.shift,subst_identityCells,subst_rightMap]
      using h.shift.shift.wk.wk
  have left := right_map_cell (transpose U' L' N') (transpose B' N' L') N' L' N' i j hi hj
  have right := right_map_cell B' U' N' L' N' j i hj hi
  have e := left.eqTrans ((transpose_scalar_dot B' U' N' L' i j hi hj).eqTrans right.eqSymm)
  have checked := (recode_congr e).eqTrans ((identity_at _ _ j i hs hj hi).eqTrans (swap_delta j i))
  simpa only [Δ,B',U',N',L',i,j,Syn.shift,subst_rightMap,subst_transpose,Syn.subst_subst,
    Syn.subst_var,Fin.succ_zero_eq_one] using checked

private theorem null_is_zero (A N v : PTm n) (hI : Γ ⊢[PRAAx] identityCells A N)
    (hNull : Γ ⊢[PRAAx] nullRows A N N v) : Γ ⊢[PRAAx] zeroVector v N := by
  refine .allI (.impI ?_)
  let A' := Syn.shift A
  let N' := Syn.shift N
  let v' := Syn.shift v
  let i : PTm (n + 1) := var 0
  let Δ := lt i N' :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i N' := Prf.hyp0
  have hIs : Δ ⊢[PRAAx] identityCells A' N' := by
    simpa only [Δ,A',N',Fm.shift,Syn.shift,subst_identityCells] using hI.shift.wk
  have hNs : Δ ⊢[PRAAx] nullRows A' N' N' v' := by
    simpa only [Δ,A',N',v',Fm.shift,Syn.shift,GaussianRationalRowElimination.subst_nullRows]
      using hNull.shift.wk
  exact (identity_dot A' N' v' i hIs hi).eqSymm.eqTrans (null_at A' N' N' v' i hNs hi)

/-- A checked right inverse proves full computed rank for any coefficient table. -/
theorem rank_of_right_inverse (B U N L : PTm n)
    (h : Γ ⊢[PRAAx] identityCells (rightMap B U N L N) N) :
    Γ ⊢[PRAAx] rank (transpose B N L) L N ≐ N := by
  let T := transpose B N L
  let S := transpose U L N
  refine .orE (lt_or_eq_of_le (rank_bound T L N)) ?_ Prf.hyp0
  let Δ := lt (rank T L N) N :: Γ
  let v := GaussianRationalAnnihilatorVector.run T L N
  have cert := GaussianRationalAnnihilatorVector.returned_certificate (Γ := Δ) T L N
    (.andI (transpose_shape B N L) Prf.hyp0)
  have nullProduct := left_map_preserves_null S T N L N v cert.andE₂.andE₂
  have zero := null_is_zero _ _ _ (transpose_identity B U N L h.wk) nullProduct
  exact .botE _ (zero_nonzero_absurd v N zero cert.andE₂.andE₁)

/-- Universal iPRA theorem for the literal coefficient matrix and supplied right inverse. -/
theorem rank_of_right_inverse_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (identityCells (rightMap (var 0) (var 1) (var 2) (var 3) (var 2)) (var 2) ⟶
      rank (transpose (var 0) (var 2) (var 3)) (var 3) (var 2) ≐ var 2) :=
  closeUniv 4 (.impI (rank_of_right_inverse _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianRationalCertifiedRowRank
