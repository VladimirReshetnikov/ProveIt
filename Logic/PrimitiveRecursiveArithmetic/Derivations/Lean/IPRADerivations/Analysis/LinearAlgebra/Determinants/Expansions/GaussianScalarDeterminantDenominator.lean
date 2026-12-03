import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminant
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalCommonDenominator
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalNormalization
import IPRADerivations.Analysis.Polynomials.Elimination.RowReduction.GaussianRationalRowElimination
import IPRADerivations.Foundations.RealizerComposition
import IPRADerivations.Foundations.CrtLcm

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
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_trans' dvd_le')
open LeanProofs.IPRA.AnalyticNumberTheory.TotientCorollaries (lcm)
open LeanProofs.IPRA.AnalyticNumberTheory.LcmUpto (lcm_pos)
open LeanProofs.IPRA.Foundations.CrtLcm (Lc Lc_pos m_dvd_Lc Lc_cong dvd_lcm_left dvd_lcm_right lcm_dvd_of)
open LeanProofs.IPRA.Foundations.CrtCoprime (mS mS_at)
open RationalIntegerNormalization (positive_form)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open RationalArgmin (denominator_positive)
open GaussianRationalNormalization (denominator subst_denominator cofactor_clears)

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

private def entriesHaveDen (P M E : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ hasDen (entry (Syn.shift P) (var 0)) (Syn.shift E))

ipra_subst entriesHaveDen [subst_entry, subst_hasDen, Syn.subst_shift, Syn.shift_subst]

private theorem entries_have_den_at (P E k : PTm n) (h : Γ ⊢[PRAAx] entriesHaveDen P (length P) E)
    (hk : Γ ⊢[PRAAx] lt k (length P)) : Γ ⊢[PRAAx] hasDen (entry P k) E := by
  have gate : Γ ⊢[PRAAx] lt k (length P) ⟶ hasDen (entry P k) E := by
    ipra_simpa_inst [entriesHaveDen, Fm.subst_imp, subst_lt, subst_length, subst_hasDen, subst_entry] using h.allE k
  exact .impE gate hk

private theorem product_entries_have_den (P : PTm n) : Γ ⊢[PRAAx] entriesHaveDen P (length P) (denominator P) := by
  refine .allI (.impI ?_)
  let P' := Syn.shift P
  let Δ := lt (var 0) (Syn.shift (length P)) :: Γ.map Fm.shift
  have hk : Δ ⊢[PRAAx] lt (var 0) (length P') := by
    simpa only [Δ, P', Syn.shift, subst_length] using (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (length P)))
  have den : Δ ⊢[PRAAx] hasDen (entry P' (var 0)) (denominator P') := by
    refine .andI ?_ ?_
    · exact dvd_of_eq' (positive_form (denominator_positive _)) (cofactor_clears .real P' (var 0) hk).eqSymm
    · exact dvd_of_eq' (positive_form (denominator_positive _)) (cofactor_clears .imag P' (var 0) hk).eqSymm
  simpa only [Δ, P', Syn.shift, subst_denominator] using den

private theorem flattened_cell_has_den (A i j E : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (length A)) (hj : Γ ⊢[PRAAx] lt j (length (entry A i)))
    (h : Γ ⊢[PRAAx] entriesHaveDen (flatten A) (length (flatten A)) E) : Γ ⊢[PRAAx] hasDen (cell A i j) E := by
  let k := flattenedPrefix A i + j
  have block := congrFst (identity_block (Γ := Γ) A i)
  have hk : Γ ⊢[PRAAx] lt k (length (flatten A)) :=
    lt_congr (congrAdd (identity_prefix A i) (.eqRefl j)) (.eqRefl _)
      (flat_offset_bound identityInner A zero i j hi (lt_congr (.eqRefl _) block.eqSymm hj))
  exact has_den_congr (flatten_lookup A i j hi hj) (.eqRefl _) (entries_have_den_at _ E k h hk)

private theorem table_cells_have_den_of_entries (A M N E : PTm n) (hA : Γ ⊢[PRAAx] shape A M N)
    (h : Γ ⊢[PRAAx] entriesHaveDen (flatten A) (length (flatten A)) E) : Γ ⊢[PRAAx] cellsHaveDen A M N E := by
  refine .allI (.impI (.allI (.impI ?_)))
  let A' := Syn.shift (Syn.shift A)
  let M' := Syn.shift (Syn.shift M)
  let N' := Syn.shift (Syn.shift N)
  let E' := Syn.shift (Syn.shift E)
  let Δ := lt (var 0) N' :: List.map Fm.shift (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift)
  have hA' : Δ ⊢[PRAAx] shape A' M' N' := by
    simpa only [Δ, A', M', N', Fm.shift, Syn.shift, subst_shape, List.map_cons] using hA.shift.wk.shift.wk
  have h' : Δ ⊢[PRAAx] entriesHaveDen (flatten A') (length (flatten A')) E' := by
    simpa only [Δ, A', E', Fm.shift, Syn.shift, subst_entriesHaveDen, flatten, flatMap, subst_fold,
      subst_length, PTm.subst_zero, List.map_cons] using h.shift.wk.shift.wk
  have hi : Δ ⊢[PRAAx] lt (var 1) M' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift M) Prf.hyp0).wk
  have rowLength : Δ ⊢[PRAAx] lt (var 1) M' ⟶ length (entry A' (var 1)) ≐ N' := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_length, subst_entry, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using hA'.andE₂.allE (var 1)
  have hj : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
  simpa only [Δ, A', N', E', Syn.shift, subst_cell, Syn.subst_var, Fin.succ_zero_eq_one] using
    flattened_cell_has_den A' (var 1) (var 0) E' (lt_congr (.eqRefl _) hA'.andE₁.eqSymm hi)
      (lt_congr (.eqRefl _) (Prf.impE rowLength hi).eqSymm hj) h'

/-- The table's computed positive denominator clears every original cell. -/
theorem table_cells_have_den (A M N : PTm n) (hA : Γ ⊢[PRAAx] shape A M N) :
    Γ ⊢[PRAAx] cellsHaveDen A M N (tableCommonDen A) :=
  table_cells_have_den_of_entries A M N _ hA (product_entries_have_den (flatten A))

private def pointLcm (q : PTm n) : PTm n := lcm (denominatorOf (fstT q)) (denominatorOf (sndT q))

private theorem subst_scalar_gcd {m : ℕ} (σ : Fin n → PTm m) (u v : PTm n) :
    Syn.subst σ (gcd u v) = gcd (Syn.subst σ u) (Syn.subst σ v) := by
  simp only [gcd, subst_ex2, PTm.subst_succ]

private theorem subst_pointLcm {m : ℕ} (σ : Fin n → PTm m) (q : PTm n) :
    Syn.subst σ (pointLcm q) = pointLcm (Syn.subst σ q) := by
  simp only [pointLcm, AnalyticNumberTheory.TotientCorollaries.lcm, subst_ap2, subst_scalar_gcd,
    subst_denominatorOf, PTm.subst_mul, subst_fstT, subst_sndT]

private def pointDenPred : PTm 2 := pred (pointLcm (entry (var 1) (var 0)))

private theorem point_lcm_positive (q : PTm n) : Γ ⊢[PRAAx] pointLcm q ≐ succ (pred (pointLcm q)) :=
  lcm_pos (positive_form (denominator_positive _)) (positive_form (denominator_positive _))

private theorem point_lcm_at (P i : PTm n) :
    Γ ⊢[PRAAx] inst2 (mS pointDenPred) i P ≐ pointLcm (entry P i) := by
  rw [mS_at]
  simpa only [pointDenPred, inst2, subst_pointLcm, subst_entry, PTm.subst_pred, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one] using (point_lcm_positive (Γ := Γ) (entry P i)).eqSymm

private def listLcmDen (P : PTm n) : PTm n := Lc pointDenPred (length P) P

ipra_subst listLcmDen [Lc, subst_ap2, subst_length]

/-- The least common multiple of the scalar denominators in the actual table. -/
def tableLcmDen (A : PTm n) : PTm n := listLcmDen (flatten A)

ipra_subst tableLcmDen [subst_listLcmDen, flatten, flatMap, subst_fold, subst_length, PTm.subst_zero]

theorem table_lcm_den_positive (A : PTm n) : Γ ⊢[PRAAx] le one (tableLcmDen A) :=
  Common.one_le_of_pos (Lc_pos pointDenPred _ _)

private theorem lcm_entries_have_den (P : PTm n) : Γ ⊢[PRAAx] entriesHaveDen P (length P) (listLcmDen P) := by
  refine .allI (.impI ?_)
  let P' := Syn.shift P
  let Δ := lt (var 0) (Syn.shift (length P)) :: Γ.map Fm.shift
  have hk : Δ ⊢[PRAAx] lt (var 0) (length P') := by
    simpa only [Δ, P', Syn.shift, subst_length] using (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (length P)))
  let q := entry P' (var 0)
  have lcmDivides : Δ ⊢[PRAAx] dvd (pointLcm q) (listLcmDen P') :=
    dvd_congr_left (point_lcm_at P' (var 0)) (m_dvd_Lc pointDenPred hk)
  have rpos : Δ ⊢[PRAAx] denominatorOf (fstT q) ≐ succ (pred (denominatorOf (fstT q))) :=
    positive_form (denominator_positive _)
  have ipos : Δ ⊢[PRAAx] denominatorOf (sndT q) ≐ succ (pred (denominatorOf (sndT q))) :=
    positive_form (denominator_positive _)
  have both : Δ ⊢[PRAAx] hasDen q (listLcmDen P') :=
    .andI (dvd_trans' rpos (point_lcm_positive q) (dvd_lcm_left rpos ipos) lcmDivides)
      (dvd_trans' ipos (point_lcm_positive q) (dvd_lcm_right rpos ipos) lcmDivides)
  simpa only [Δ, q, P', Syn.shift, subst_listLcmDen] using both

/-- The lcm clears every cell of the original shaped table. -/
theorem table_cells_have_lcm_den (A M N : PTm n) (hA : Γ ⊢[PRAAx] shape A M N) :
    Γ ⊢[PRAAx] cellsHaveDen A M N (tableLcmDen A) :=
  table_cells_have_den_of_entries A M N _ hA (lcm_entries_have_den (flatten A))

private theorem list_lcm_den_dvd (P E : PTm n) (h : Γ ⊢[PRAAx] entriesHaveDen P (length P) E) :
    Γ ⊢[PRAAx] dvd (listLcmDen P) E := by
  have hc := Lc_cong pointDenPred (x := E) (z := zero) (K := length P) (y := P) (.allI (.impI (by
    let Δ := lt (var 0) (Syn.shift (length P)) :: Γ.map Fm.shift
    let q := entry (Syn.shift P) (var 0)
    have den : Δ ⊢[PRAAx] hasDen q (Syn.shift E) := Prf.impE h.allOpen.wk Prf.hyp0
    have hq : Δ ⊢[PRAAx] dvd (pointLcm q) (Syn.shift E) :=
      lcm_dvd_of (positive_form (denominator_positive _)) (positive_form (denominator_positive _)) den.andE₁ den.andE₂
    have atTerm := dvd_congr_left (point_lcm_at (Syn.shift P) (var 0)).eqSymm hq
    simpa only [Δ, Syn.shift, PTm.subst_zero] using atTerm.eqTrans (rem_zero _).eqSymm)))
  exact hc.eqTrans (rem_zero _)

/-- The computed lcm divides the previously computed product of scalar denominators. -/
theorem table_lcm_den_dvd_product (A : PTm n) : Γ ⊢[PRAAx] dvd (tableLcmDen A) (tableCommonDen A) :=
  list_lcm_den_dvd (flatten A) _ (product_entries_have_den (flatten A))

/-- The lcm gives a denominator no larger than the product receiver's denominator. -/
theorem table_lcm_den_le_product (A : PTm n) : Γ ⊢[PRAAx] le (tableLcmDen A) (tableCommonDen A) :=
  dvd_le' (positive_form (table_lcm_den_positive A)) (table_lcm_den_dvd_product A)
    (positive_form (table_common_den_positive A))

end LeanProofs.IPRA.Analysis.GaussianScalarDeterminantDenominator
