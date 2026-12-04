import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianFiniteSumSquaredNorm
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity

/-!
# A dimension-free bound for the row sums of a finite Gaussian grid

Apply the finite scalar squared-norm estimate to each original row and
transpose the resulting grid of nonnegative summands. The bound has
the original column count as its only multiplier.
-/

namespace LeanProofs.IPRA.Analysis.GaussianGridSumSquaredNorm

open_ipra
open GaussianFiniteSumSquaredNorm (normBody norm_term finite_sum_squared_norm)
open GaussianRationalFubini (row column rowBody columnBody rowSumBody columnSumBody rowFirst columnFirst
  row_sum_at column_sum_at fubini)
open GaussianRationalMetric (qnormSq subst_qnormSq)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative natCode_multiply)
open RationalGaussianEmbedding (embed subst_embed)
open RationalGaussianRealPart (realBody real_sum embedBody embed_sum)
open RationalConvexSecants (scale)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalSumConstants (constantBody term_constant sum_constant)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "gsum" => GaussianRationalFiniteSum.sum
local notation "rsum" => RationalFiniteSum.sum

/-- Store the squared moduli in the real axis of the Gaussian grid. -/
def squareGrid (a : PTm 3) : PTm 3 := embed (qnormSq a)

private theorem embedded_sum_real (t : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] fstT (gsum (embedBody t) N x) ≐ rsum t N x := by
  let s := rsum t N x
  have normalized : Γ ⊢[PRAAx] RationalArithmetic.recode s ≐ s :=
    RationalNormalForm.well_formed_unique _ _ (RationalArithmetic.recode_guard s)
      (RationalFiniteSum.sum_well_formed _ _ _)
      (RationalGaussianEmbedding.rational_cross _ _ (RationalArithmetic.recode_equal s))
  exact (congrFst (embed_sum t N x).eqSymm).eqTrans ((fst_pair _ _).eqTrans normalized)

private theorem row_square (a : PTm 3) (r q x : PTm n) :
    Γ ⊢[PRAAx] fstT (row (squareGrid a) r q x) ≐ rsum (normBody (rowBody a)) q (pairT r x) := by
  have body : rowBody (squareGrid a) = embedBody (normBody (rowBody a)) := by
    simp only [rowBody, squareGrid, embedBody, normBody, subst_embed, subst_qnormSq]
  simpa only [row, body] using embedded_sum_real (normBody (rowBody a)) q (pairT r x)

/-- The energy of a column is the actual finite sum of its squared moduli. -/
theorem column_square (a : PTm 3) (j b x : PTm n) :
    Γ ⊢[PRAAx] fstT (column (squareGrid a) j b x) ≐ rsum (normBody (columnBody a)) b (pairT j x) := by
  have body : columnBody (squareGrid a) = embedBody (normBody (columnBody a)) := by
    simp only [columnBody, squareGrid, embedBody, normBody, subst_embed, subst_qnormSq]
  simpa only [column, body] using embedded_sum_real (normBody (columnBody a)) b (pairT j x)

private theorem norm_congr {u v : PTm n} (h : Γ ⊢[PRAAx] u ≐ v) : Γ ⊢[PRAAx] qnormSq u ≐ qnormSq v := by
  ipra_congr (qnormSq (var 0) : PTm 1) with [h] using [subst_qnormSq]

/-- The row sum energy is at most the original column count times the total
energy read in column order. -/
theorem row_energy_bound (a : PTm 3) (b q x : PTm n) :
    Γ ⊢[PRAAx] rationalLE (rsum (normBody (rowSumBody a)) b (pairT q x))
      (scale q (fstT (columnFirst (squareGrid a) b q x))) := by
  let R := realBody (rowSumBody (squareGrid a))
  let C := pairT q x
  have hom := sum_homogeneous (Γ := Γ) R b (natCode q) C
  have concat := (real_sum (Γ := Γ) (rowSumBody (squareGrid a)) b C).eqSymm.eqTrans
    (congrFst (GaussianRationalFubini.fubini (Γ := Γ) (squareGrid a) b q x))
  refine rationalLE_congr (.eqRefl _) (hom.eqTrans (multiply_congr (.eqRefl _) concat)) ?_
  refine RationalFiniteSum.sum_monotone (normBody (rowSumBody a)) (scaledBody R) b C (pairT (natCode q) C)
    (.allI (.impI ?_))
  let r : PTm (n+1) := var 0
  let Δ := lt r (Syn.shift b) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let x' := Syn.shift x
  let C' := pairT q' x'
  have left := norm_congr (row_sum_at (Γ := Δ) a r q' x')
  have raw := scaled_term (Γ := Δ) R r (natCode q') C'
  have read : Δ ⊢[PRAAx] RationalFiniteSum.term R r C' ≐ fstT (row (squareGrid a) r q' x') := by
    simpa only [R, realBody, RationalFiniteSum.term, inst2, subst_fstT] using
      congrFst (row_sum_at (Γ := Δ) (squareGrid a) r q' x')
  have right := raw.eqTrans (multiply_congr (.eqRefl _) (read.eqTrans (row_square (Γ := Δ) a r q' x')))
  simpa only [Δ, r, q', x', C, C', Syn.shift, subst_pairT, subst_natCode, norm_term] using
    rationalLE_congr left.eqSymm right.eqSymm
      (finite_sum_squared_norm (Γ := Δ) (rowBody a) q' (pairT r x'))

/-- Every column of the original grid has its unscaled energy at most L. -/
def columnEnergyCaps (a : PTm 3) (b q x L : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶ rationalLE
    (fstT (column (squareGrid a) (var 0) (Syn.shift b) (Syn.shift x))) (Syn.shift L))

private theorem scale_scale (r s L : PTm n) : Γ ⊢[PRAAx] scale r (scale s L) ≐ scale (r*s) L :=
  (multiply_associative (natCode r) (natCode s) L).eqSymm.eqTrans (multiply_congr (natCode_multiply r s) (.eqRefl _))

/-- If each original column has energy at most L then the energy of the row sums
is at most q² times L, irrespective of the row count. -/
theorem row_energy_uniform_bound (a : PTm 3) (b q x L : PTm n)
    (hL : Γ ⊢[PRAAx] RationalNormalForm.wellFormed L) (cap : Γ ⊢[PRAAx] columnEnergyCaps a b q x L) :
    Γ ⊢[PRAAx] rationalLE (rsum (normBody (rowSumBody a)) b (pairT q x)) (scale (q*q) L) := by
  let C := realBody (columnSumBody (squareGrid a))
  have bounds : Γ ⊢[PRAAx] RationalFiniteSum.termwiseLE C constantBody q (pairT b x) L := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift q) :: Γ.map Fm.shift
    have h : Δ ⊢[PRAAx] rationalLE
        (fstT (column (squareGrid a) (var 0) (Syn.shift b) (Syn.shift x))) (Syn.shift L) :=
      .impE cap.allOpen.wk Prf.hyp0
    have read := congrFst (column_sum_at (Γ := Δ) (squareGrid a) (var 0) (Syn.shift b) (Syn.shift x))
    simpa only [Δ, C, Syn.shift, subst_pairT, term_constant, realBody, RationalFiniteSum.term, inst2, subst_fstT, constantBody, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero] using
      rationalLE_congr read.eqSymm (.eqRefl _) h
  have sum := RationalFiniteSum.sum_monotone C constantBody q (pairT b x) L bounds
  have e := (sum_constant q L hL).eqTrans (multiply_commutative L (natCode q))
  have read := real_sum (Γ := Γ) (columnSumBody (squareGrid a)) q (pairT b x)
  have raw := rationalLE_congr read.eqSymm e sum
  exact transitive (row_energy_bound a b q x)
    (rationalLE_congr (.eqRefl _) (scale_scale q q L)
      (RationalArithmetic.multiply_monotone (natCode q) _ _ (natCode_nonnegative q) raw))

/-- A column energy cap of q² times L yields q⁴ times L on the row sums. -/
theorem row_energy_group_order_bound (a : PTm 3) (b q x L : PTm n)
    (cap : Γ ⊢[PRAAx] columnEnergyCaps a b q x (scale (q*q) L)) :
    Γ ⊢[PRAAx] rationalLE (rsum (normBody (rowSumBody a)) b (pairT q x)) (scale ((q*q)*(q*q)) L) :=
  rationalLE_congr (.eqRefl _) (scale_scale (q*q) (q*q) L)
    (row_energy_uniform_bound a b q x _ (RationalArithmetic.multiply_guard _ _) cap)

end LeanProofs.IPRA.Analysis.GaussianGridSumSquaredNorm
