import IPRADerivations.Core.Fubini
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.SumOrder
import IPRADerivations.DiophantineNumberTheory.Coprime

/-!
# Common row-total scaling for a finite natural matrix

Multiply each row by the quotient of the product of all positive row
totals by its own total. Every scaled row has the same total. The exact
column product identity clears the row denominators without division.
-/

namespace LeanProofs.IPRA.Foundations.FiniteRowNormalization

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original total of row `j` across `m` columns. -/
def rowTotal (a : PTm 3) (m j x : PTm n) : PTm n :=
  ap2 (sumF (rowB a)) m (pairT j x)

/-- The product of the original totals across `d` rows. -/
def totalProduct (a : PTm 3) (d m x : PTm n) : PTm n :=
  ap2 (prodF (oB a)) d (pairT m x)

/-- The original row totals are positive below the number of rows. -/
def rowTotalsPositive (a : PTm 3) (d m x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶ le one (rowTotal a (Syn.shift m) (var 0) (Syn.shift x)))

/-- The natural product of the entries in a fixed column. -/
def columnProduct (a : PTm 3) (d i x : PTm n) : PTm n :=
  ap2 (prodF (colB a)) d (pairT i x)

/-- The actual common-total scaling of one entry. -/
def scaledEntry (a : PTm 3) (d m j i x : PTm n) : PTm n :=
  inst3 a j i x * quo (totalProduct a d m x) (rowTotal a m j x)

/-- Persistent input to the scaled matrix, retaining both dimensions. -/
def scaledData (d m x : PTm n) : PTm n := pairT d (pairT m x)

/-- Actual scaled matrix body in row-column order. -/
def scaledBody (a : PTm 3) : PTm 3 :=
  scaledEntry a (fstT (var 2)) (fstT (sndT (var 2))) (var 0) (var 1) (sndT (sndT (var 2)))

ipra_subst rowTotal
ipra_subst totalProduct
ipra_subst rowTotalsPositive [subst_rowTotal, Syn.subst_shift, Syn.shift_subst]
ipra_subst columnProduct
ipra_subst scaledEntry [subst_inst3, subst_ap2, subst_totalProduct, subst_rowTotal, PTm.subst_mul]
ipra_subst scaledData

theorem scaled_entry_at (a : PTm 3) (d m j i x : PTm n) :
    Γ ⊢[PRAAx] inst3 (scaledBody a) j i (scaledData d m x) ≐ scaledEntry a d m j i x := by
  show Γ ⊢[PRAAx] Syn.subst ![j, i, scaledData d m x] (scaledBody a) ≐ _
  simp only [scaledBody, subst_scaledEntry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  let y := scaledData d m x
  have tail : Γ ⊢[PRAAx] sndT y ≐ pairT m x := snd_pair _ _
  have mRead := (congrFst tail).eqTrans (fst_pair m x)
  have xRead := (congrSnd tail).eqTrans (snd_pair m x)
  unfold scaledEntry rowTotal totalProduct
  exact congrMul (congrInst3 a (.eqRefl j) (.eqRefl i) xRead)
    (congrAp2 quoF (congrAp2 _ (fst_pair d (pairT m x)) (congrPairT mRead xRead))
      (congrAp2 _ mRead (congrPairT (.eqRefl j) xRead)))

theorem row_total_positive_at (a : PTm 3) {d m j x : PTm n}
    (h : Γ ⊢[PRAAx] rowTotalsPositive a d m x) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] le one (rowTotal a m j x) := by
  have atRow : Γ ⊢[PRAAx] lt j d ⟶ le one (rowTotal a m j x) := by
    ipra_simpa_inst [rowTotalsPositive, Fm.subst_imp, subst_le, subst_lt, subst_rowTotal, PTm.subst_succ, PTm.subst_zero] using h.allE j
  exact .impE atRow hj

theorem total_product_positive (a : PTm 3) (d m x : PTm n)
    (h : Γ ⊢[PRAAx] rowTotalsPositive a d m x) : Γ ⊢[PRAAx] le one (totalProduct a d m x) := by
  refine prod_one_le_bounded (oB a) (pairT m x) d (.allI (.impI ?_))
  rw [shift_pairT]
  exact le_congr (.eqRefl _) (oB_at a (var 0) (Syn.shift m) (Syn.shift x)).eqSymm
    (Prf.impE h.allOpen.wk Prf.hyp0)

/-- The quotient by a positive original row total is exact. -/
theorem row_total_mul_quotient (a : PTm 3) {d m j x : PTm n}
    (hj : Γ ⊢[PRAAx] lt j d) (hp : Γ ⊢[PRAAx] le one (rowTotal a m j x)) :
    Γ ⊢[PRAAx] rowTotal a m j x * quo (totalProduct a d m x) (rowTotal a m j x) ≐ totalProduct a d m x := by
  let f := oB a
  let y := pairT m x
  let suffix := monus d (succ j)
  let cof := ap2 (prodF f) j y * ap2 (prodF (offB f)) suffix (pairT (succ j) y)
  have width : Γ ⊢[PRAAx] d ≐ succ j + suffix := eq_add_of_le hj
  have split : Γ ⊢[PRAAx] totalProduct a d m x ≐ rowTotal a m j x * cof :=
    (congrAp2 (prodF f) width (.eqRefl y)).eqTrans
      ((prod_split_at f (succ j) suffix y).eqTrans
        ((congrMul ((prod_succ f j y).eqTrans
          (congrMul (.eqRefl _) (oB_at a j m x))) (.eqRefl _)).eqTrans (by
            unfold cof rowTotal
            ipra_ring)))
  have pos := Common.pos_of_one_le hp
  exact (eq_of_dvd' pos (dvd_of_eq' pos split)).eqSymm

private theorem row_body_at (a : PTm 3) (j i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB a) i (pairT j x) ≐ inst3 a j i x := by
  rw [inst2_rowB]
  exact congrInst3 a (fst_pair j x) (.eqRefl _) (snd_pair j x)

private theorem column_body_at (a : PTm 3) (j i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB a) j (pairT i x) ≐ inst3 a j i x := by
  rw [inst2_colB]
  exact congrInst3 a (.eqRefl _) (fst_pair i x) (snd_pair i x)

/-- Every scaled row has the common total. -/
theorem scaled_row_sum (a : PTm 3) {d m j x : PTm n}
    (h : Γ ⊢[PRAAx] rowTotalsPositive a d m x) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] rowTotal (scaledBody a) m j (scaledData d m x) ≐ totalProduct a d m x := by
  let T := totalProduct a d m x
  let t := rowTotal a m j x
  let K := quo T t
  let y := scaledData d m x
  have sum : Γ ⊢[PRAAx] rowTotal (scaledBody a) m j y ≐ K*t := by
    refine sum_scale_bounded (rowB (scaledBody a)) (rowB a) m K (pairT j x) (pairT j y) (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let x' := Syn.shift x
    let j' := Syn.shift j
    let d' := Syn.shift d
    let m' := Syn.shift m
    let y' := scaledData d' m' x'
    let K' := quo (totalProduct a d' m' x') (rowTotal a m' j' x')
    have eq : Δ ⊢[PRAAx] inst2 (rowB (scaledBody a)) (var 0) (pairT j' y') ≐
        K' * inst2 (rowB a) (var 0) (pairT j' x') :=
      (row_body_at _ _ _ _).eqTrans
        ((scaled_entry_at a d' m' j' (var 0) x').eqTrans
          ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) (row_body_at a j' (var 0) x').eqSymm)))
    simpa only [Δ, y, K, T, t, y', K', x', j', d', m', Syn.shift, subst_ap2, subst_pairT,
      subst_totalProduct, subst_rowTotal, subst_scaledData] using eq
  exact sum.eqTrans ((mul_comm _ _).eqTrans (row_total_mul_quotient a hj (row_total_positive_at a h hj)))

private def pairedMulBody (f g : PTm 2) : PTm 2 := PairedSum.fstB f * PairedSum.sndB g

private theorem paired_mul_at (f g : PTm 2) (j x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (pairedMulBody f g) j (pairT x y) ≐ inst2 f j x * inst2 g j y := by
  simp only [pairedMulBody, inst2, PTm.subst_mul]
  change Γ ⊢[PRAAx] inst2 (PairedSum.fstB f) j (pairT x y) *
      inst2 (PairedSum.sndB g) j (pairT x y) ≐ _
  rw [PairedSum.inst2_fstB, PairedSum.inst2_sndB]
  exact congrMul (congrInst2 f (.eqRefl _) (fst_pair x y))
    (congrInst2 g (.eqRefl _) (snd_pair x y))

private theorem paired_prod (f g : PTm 2) (d x y : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF (pairedMulBody f g)) d (pairT x y) ≐
      ap2 (prodF f) d x * ap2 (prodF g) d y := by
  refine (prod_mul_body (PairedSum.fstB f) (PairedSum.sndB g) d (pairT x y)).eqTrans (congrMul ?_ ?_)
  · refine prod_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    rw [shift_pairT, PairedSum.inst2_fstB]
    exact congrInst2 f (.eqRefl _) (fst_pair _ _)
  · refine prod_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    rw [shift_pairT, PairedSum.inst2_sndB]
    exact congrInst2 g (.eqRefl _) (snd_pair _ _)

/-- Clearing the denominators along a column gives the exact common-scale power. -/
theorem scaled_column_product (a : PTm 3) (d m i x : PTm n)
    (h : Γ ⊢[PRAAx] rowTotalsPositive a d m x) :
    Γ ⊢[PRAAx] totalProduct a d m x * columnProduct (scaledBody a) d i (scaledData d m x) ≐
      pw (totalProduct a d m x) d * columnProduct a d i x := by
  let T := totalProduct a d m x
  let U := pairT m x
  let Y := pairT i (scaledData d m x)
  let X := pairT i x
  let f := oB a
  let g := colB (scaledBody a)
  let c : PTm 2 := var 1
  let b := colB a
  refine (paired_prod f g d U Y).eqSymm.eqTrans ?_
  refine (prod_congr_bounded (pairedMulBody f g) (pairedMulBody c b)
    (pairT U Y) (pairT T X) d (.allI (.impI ?_))).eqTrans (paired_prod c b d T X)
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  let d' := Syn.shift d
  let m' := Syn.shift m
  let x' := Syn.shift x
  let i' := Syn.shift i
  let j : PTm (n+1) := var 0
  let u' := pairT m' x'
  let y' := pairT i' (scaledData d' m' x')
  let xcol' := pairT i' x'
  let t' := rowTotal a m' j x'
  let T' := totalProduct a d' m' x'
  have hj : Δ ⊢[PRAAx] lt j d' := Prf.hyp0
  have ht : Δ ⊢[PRAAx] le one t' := Prf.impE h.allOpen.wk hj
  have hq := row_total_mul_quotient a hj ht
  have v : Δ ⊢[PRAAx] inst2 g j y' ≐ scaledEntry a d' m' j i' x' :=
    (column_body_at (scaledBody a) j i' (scaledData d' m' x')).eqTrans (scaled_entry_at a d' m' j i' x')
  have scaled : Δ ⊢[PRAAx] t' * scaledEntry a d' m' j i' x' ≐ T' * inst3 a j i' x' := by
    have reassociate : Δ ⊢[PRAAx] t' * scaledEntry a d' m' j i' x' ≐
        (t' * quo T' t') * inst3 a j i' x' := by
      dsimp only [scaledEntry, T', t']
      ipra_ring
    exact reassociate.eqTrans (congrMul hq (.eqRefl _))
  have original : Δ ⊢[PRAAx] inst2 c j T' ≐ T' := by simp only [c, inst2, Syn.subst_var, Matrix.cons_val_one]; exact .eqRefl _
  have left := (paired_mul_at f g j u' y').eqTrans (congrMul (oB_at a j m' x') v)
  have right := (paired_mul_at c b j T' xcol').eqTrans (congrMul original (column_body_at a j i' x'))
  simpa only [Δ, d', m', x', i', j, u', y', xcol', T', U, Y, T, X, Syn.shift, subst_pairT,
    subst_scaledData, subst_totalProduct] using left.eqTrans (scaled.eqTrans right.eqSymm)

/-- The total over scaled columns is the number of rows times their common total. -/
theorem scaled_total_column_sum (a : PTm 3) (d m x : PTm n)
    (h : Γ ⊢[PRAAx] rowTotalsPositive a d m x) :
    Γ ⊢[PRAAx] ap2 (sumF (pB (scaledBody a))) m (pairT d (scaledData d m x)) ≐
      d * totalProduct a d m x := by
  let s := scaledBody a
  let y := scaledData d m x
  let T := totalProduct a d m x
  refine (fubini s d m y).eqSymm.eqTrans
    ((sum_congr_bounded (oB s) (var 1) (pairT m y) T d (.allI (.impI ?_))).eqTrans (sum_const_param d T))
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  let d' := Syn.shift d
  let m' := Syn.shift m
  let x' := Syn.shift x
  let y' := scaledData d' m' x'
  have h' : Δ ⊢[PRAAx] rowTotalsPositive a d' m' x' := by
    simpa only [Δ, d', m', x', Fm.shift, Syn.shift, subst_rowTotalsPositive] using h.shift.wk
  have read := oB_at (Γ := Δ) s (var 0) m' y'
  simpa only [Δ, s, d', m', x', y', y, T, Syn.shift, subst_pairT, subst_scaledData, subst_totalProduct,
    inst2, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero] using read.eqTrans (scaled_row_sum a h' Prf.hyp0)

end LeanProofs.IPRA.Foundations.FiniteRowNormalization
