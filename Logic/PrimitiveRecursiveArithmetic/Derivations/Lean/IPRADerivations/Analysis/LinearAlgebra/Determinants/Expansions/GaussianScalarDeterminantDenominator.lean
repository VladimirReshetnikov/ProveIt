import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminant
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalCommonDenominator
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalNormalization
import IPRADerivations.Analysis.Polynomials.Elimination.RowReduction.GaussianRationalRowElimination
import IPRADerivations.Foundations.RealizerComposition

/-!
# Common denominator of the actual scalar determinant

Every signed term in the checked Leibniz sum is a product of exactly
one entry per column. A common entry denominator therefore contributes
exactly one power per column to a common determinant denominator.
-/

namespace LeanProofs.IPRA.Analysis.GaussianScalarDeterminantDenominator

open_ipra exports
open GaussianRationalCommonDenominator
  (hasDen subst_hasDen has_den_congr qone_has_den_one qmul_has_den qnegative_has_den
    termsHaveDen sum_has_den product_has_den)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianScalarDeterminant
  (scalarDet scalarSum scalar_leibniz signedBody signedTerm signed_body_at factorBody
    factorData subst_factorData factor_body_at rawProduct)
open GaussianPolynomialDeterminant (wordCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell signPoint)
open GaussianRationalSyntheticDivision (qone)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_bound parity_cases)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length subst_length flatten flatMap fold subst_fold flattenedPrefix flatten_lookup identityInner
    identity_block identity_prefix)
open LeanProofs.IPRA.Foundations.RealizerComposition (flat_offset_bound)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open RationalIntegerNormalization (positive_form)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rowHasDen (A N E i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ hasDen (cell (Syn.shift A) (Syn.shift i) (var 0)) (Syn.shift E))

ipra_subst rowHasDen [subst_cell, subst_hasDen, Syn.subst_shift, Syn.shift_subst]

/-- Every bounded cell satisfies the numerical common denominator condition. -/
def cellsHaveDen (A M N E : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ rowHasDen (Syn.shift A) (Syn.shift N) (Syn.shift E) (var 0))

ipra_subst cellsHaveDen [subst_rowHasDen, Syn.subst_shift, Syn.shift_subst]

theorem cell_has_den_at (A M N E i j : PTm n) (h : Γ ⊢[PRAAx] cellsHaveDen A M N E)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx] hasDen (cell A i j) E := by
  have a : Γ ⊢[PRAAx] lt i M ⟶ rowHasDen A N E i := by
    simpa only [cellsHaveDen, Fm.subst_imp, subst_lt, subst_rowHasDen, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using h.allE i
  have b : Γ ⊢[PRAAx] lt j N ⟶ hasDen (cell A i j) E := by
    simpa only [rowHasDen, Fm.subst_imp, subst_lt, subst_hasDen, subst_cell, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using (Prf.impE a hi).allE j
  exact .impE b hj

private theorem raw_product_has_den (A N w E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] cellsHaveDen A N N E) : Γ ⊢[PRAAx] hasDen (rawProduct A N w) (pw E N) := by
  refine product_has_den factorBody N (factorData A N w) E hE (.allI (.impI ?_))
  let A' := Syn.shift A
  let N' := Syn.shift N
  let w' := Syn.shift w
  let E' := Syn.shift E
  let Δ := lt (var 0) N' :: Γ.map Fm.shift
  have shifted : Γ.map Fm.shift ⊢[PRAAx] cellsHaveDen A' N' N' E' := by
    simpa only [A', N', E', Syn.shift, Fm.shift, subst_cellsHaveDen] using h.shift
  have iBound : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
  have cellDen := cell_has_den_at A' N' N' E' _ (var 0) shifted.wk (digit_bound N' w' (var 0) iBound) iBound
  simpa only [Δ, A', N', w', E', Syn.shift, subst_factorData] using
    has_den_congr (factor_body_at A' N' w' (var 0)).eqSymm (.eqRefl _) cellDen

private theorem sign_has_den_one (N w : PTm n) : Γ ⊢[PRAAx] hasDen (signPoint N w) one := by
  refine .orE (parity_cases N w) ?_ ?_
  · exact has_den_congr (sel_zero Prf.hyp0).eqSymm (.eqRefl _) qone_has_den_one
  · exact has_den_congr (sel_one Prf.hyp0).eqSymm (.eqRefl _)
      (qnegative_has_den qone one (le_refl _) qone_has_den_one)

/-- The actual Gaussian scalar determinant has common denominator `E^N`. -/
theorem determinant_has_den (A N E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] cellsHaveDen A N N E) : Γ ⊢[PRAAx] hasDen (scalarDet A N) (pw E N) := by
  refine has_den_congr (scalar_leibniz A N).eqSymm (.eqRefl _) (?_ : Γ ⊢[PRAAx] hasDen (scalarSum A N) (pw E N))
  refine sum_has_den signedBody _ _ _ (pw_one_le hE N) (.allI (.impI ?_))
  let A' := Syn.shift A
  let N' := Syn.shift N
  let E' := Syn.shift E
  let H := LeanProofs.IPRA.Foundations.RuntimePermutationWords.count N
  let Δ := lt (var 0) (Syn.shift H) :: Γ.map Fm.shift
  let w := wordCode N' (var 0)
  have shifted : Γ.map Fm.shift ⊢[PRAAx] cellsHaveDen A' N' N' E' := by
    simpa only [A', N', E', Syn.shift, Fm.shift, subst_cellsHaveDen] using h.shift
  have positive : Δ ⊢[PRAAx] le one E' := (Order.shift_one_le hE).wk
  have product := qmul_has_den (signPoint N' w) (rawProduct A' N' w) one (pw E' N')
    (le_refl _) (pw_one_le positive N') (sign_has_den_one N' w) (raw_product_has_den A' N' w E' positive shifted.wk)
  simpa only [Δ, H, A', N', E', Syn.shift, subst_pairT, pw, subst_ap2] using
    has_den_congr (signed_body_at A' N' (var 0)).eqSymm (one_mul (pw E' N')) product

/-- A computed positive common denominator from the original table entries. -/
def tableCommonDen (A : PTm n) : PTm n := GaussianRationalNormalization.denominator (flatten A)

ipra_subst tableCommonDen [GaussianRationalNormalization.subst_denominator, flatten, flatMap,
  subst_fold, subst_length, PTm.subst_zero]

theorem table_common_den_positive (A : PTm n) : Γ ⊢[PRAAx] le one (tableCommonDen A) :=
  GaussianRationalNormalization.denominator_positive _

private theorem flattened_entry_has_den (A i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (length A)) (hj : Γ ⊢[PRAAx] lt j (length (entry A i))) :
    Γ ⊢[PRAAx] hasDen (cell A i j) (tableCommonDen A) := by
  let P := flatten A
  let k := flattenedPrefix A i + j
  have block := congrFst (identity_block (Γ := Γ) A i)
  have hk : Γ ⊢[PRAAx] lt k (length P) :=
    lt_congr (congrAdd (identity_prefix A i) (.eqRefl j)) (.eqRefl _)
      (flat_offset_bound identityInner A zero i j hi (lt_congr (.eqRefl _) block.eqSymm hj))
  have den : Γ ⊢[PRAAx] hasDen (entry P k) (tableCommonDen A) := by
    refine .andI ?_ ?_
    · exact dvd_of_eq' (positive_form (RationalArgmin.denominator_positive _))
        (GaussianRationalNormalization.cofactor_clears .real P k hk).eqSymm
    · exact dvd_of_eq' (positive_form (RationalArgmin.denominator_positive _))
        (GaussianRationalNormalization.cofactor_clears .imag P k hk).eqSymm
  exact has_den_congr (flatten_lookup A i j hi hj) (.eqRefl _) den

/-- The table's computed positive denominator clears every original cell. -/
theorem table_cells_have_den (A M N : PTm n) (hA : Γ ⊢[PRAAx] shape A M N) :
    Γ ⊢[PRAAx] cellsHaveDen A M N (tableCommonDen A) := by
  refine .allI (.impI (.allI (.impI ?_)))
  let A' := Syn.shift (Syn.shift A)
  let M' := Syn.shift (Syn.shift M)
  let N' := Syn.shift (Syn.shift N)
  let Δ := lt (var 0) N' :: List.map Fm.shift (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift)
  have hA' : Δ ⊢[PRAAx] shape A' M' N' := by
    simpa only [Δ, A', M', N', Fm.shift, Syn.shift, subst_shape, List.map_cons] using hA.shift.wk.shift.wk
  have hi : Δ ⊢[PRAAx] lt (var 1) M' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift M) Prf.hyp0).wk
  have rowLength : Δ ⊢[PRAAx] lt (var 1) M' ⟶ length (entry A' (var 1)) ≐ N' := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_length, subst_entry, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using hA'.andE₂.allE (var 1)
  have hj : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
  simpa only [Δ, A', N', Syn.shift, subst_tableCommonDen, subst_cell, Syn.subst_var, Fin.succ_zero_eq_one] using
    flattened_entry_has_den A' (var 1) (var 0) (lt_congr (.eqRefl _) hA'.andE₁.eqSymm hi)
      (lt_congr (.eqRefl _) (Prf.impE rowLength hi).eqSymm hj)

end LeanProofs.IPRA.Analysis.GaussianScalarDeterminantDenominator
