import IPRADerivations.Foundations.FinitePowerComparison
import IPRADerivations.Foundations.FiniteAMGM
import IPRADerivations.Foundations.FiniteRowNormalization

/-!
# Sum finite geometric lower bounds over the terminal minors

For tables whose rows were scaled to one common total, the finite
arithmetic–geometric mean inequality compares each column product
with its column sum. Summing those comparisons preserves the powered
ratio without introducing roots into the object language.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHeightMean

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteAMGM (finite_amgm)
open LeanProofs.IPRA.Foundations.FinitePowerComparison (sum_power_le)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (pw_pos')
open LeanProofs.IPRA.Foundations.FiniteRowNormalization
  (rowTotal totalProduct subst_totalProduct scaledData subst_scaledData scaledBody
    columnProduct subst_columnProduct rowTotalsPositive subst_rowTotalsPositive
    scaled_row_sum scaled_column_product total_product_positive)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Each row of the normalized nonnegative matrix has the same total. -/
def equalRowSums (a : PTm 3) (d M x T : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift d) ⟶
    inst2 (oB a) (var 0) (pairT (Syn.shift M) (Syn.shift x)) ≐ Syn.shift T)

ipra_subst equalRowSums [subst_inst2, subst_pairT, Syn.subst_shift, Syn.shift_subst]

/-- Each price is bounded by the powered column quantity after clearing the common factors. -/
def columnPriceBound (a : PTm 3) (price : PTm 2) (d M x y C D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    le (Syn.shift C * pw (inst2 price (var 0) (Syn.shift y)) (Syn.shift d))
      (Syn.shift D * columnProduct a (Syn.shift d) (var 0) (Syn.shift x)))

ipra_subst columnPriceBound [subst_lt, subst_le, PTm.subst_mul, pw, subst_ap2, subst_inst2,
  subst_columnProduct, Syn.subst_shift, Syn.shift_subst]

private theorem same_total (a : PTm 3) (d M x T : PTm n) (h : Γ ⊢[PRAAx] equalRowSums a d M x T) :
    Γ ⊢[PRAAx] ap2 (sumF (pB a)) M (pairT d x) ≐ d*T := by
  refine (fubini a d M x).eqSymm.eqTrans
    ((sum_congr_bounded (oB a) (var 1 : PTm 2) _ _ d (.allI (.impI ?_))).eqTrans (sum_const_param d T))
  have e := Prf.impE h.allOpen.wk Prf.hyp0
  simpa only [equalRowSums, Syn.shift, subst_pairT, inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using e

private theorem price_at (a : PTm 3) (price : PTm 2) (d M x y C D i : PTm n)
    (h : Γ ⊢[PRAAx] columnPriceBound a price d M x y C D) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] le (C * pw (inst2 price i y) d) (D * columnProduct a d i x) := by
  have gate : Γ ⊢[PRAAx] lt i M ⟶ le (C * pw (inst2 price i y) d) (D * columnProduct a d i x) := by
    simpa only [columnPriceBound, Fm.subst_imp, subst_lt, subst_le, PTm.subst_mul, pw,
      subst_ap2, subst_inst2, subst_columnProduct, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  exact .impE gate hi

/-- The sum of the column prices satisfies the same cleared geometric lower
bound against the common row total. The row count is numerical and positive. -/
theorem normalized_column_prices (a : PTm 3) (price : PTm 2) (r M x y T C D : PTm n)
    (hRows : Γ ⊢[PRAAx] equalRowSums a (succ r) M x T)
    (hPrices : Γ ⊢[PRAAx] columnPriceBound a price (succ r) M x y C D) :
    Γ ⊢[PRAAx] le (C * pw (ap2 (sumF price) M y) (succ r)) (D * pw T (succ r)) := by
  let d := succ r
  let u := pw d d
  have comparison : Γ ⊢[PRAAx] le ((C*u) * pw (ap2 (sumF price) M y) d)
      (D * pw (ap2 (sumF (pB a)) M (pairT d x)) d) := by
    refine sum_power_le price (pB a) M y (pairT d x) (C*u) D d (zero_lt_succ _) (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    let r' := Syn.shift r
    let d' := succ r'
    let x' := Syn.shift x
    let y' := Syn.shift y
    let C' := Syn.shift C
    let D' := Syn.shift D
    let product := columnProduct a d' (var 0) x'
    let priceValue := inst2 price (var 0) y'
    have shifted : Δ ⊢[PRAAx] columnPriceBound a price d' (Syn.shift M) x' y' C' D' := by
      simpa only [Δ, d, d', r', x', y', C', D', Fm.shift, Syn.shift, subst_columnPriceBound,
        ConciseIPRA.PTm.subst_succ] using hPrices.shift.wk
    have p := price_at a price d' (Syn.shift M) x' y' C' D' (var 0) shifted Prf.hyp0
    have scaled : Δ ⊢[PRAAx] le ((C'*pw d' d') * pw priceValue d') (D' * (pw d' d' * product)) :=
      le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (pw d' d') p)
    have amgm := finite_amgm (Γ := Δ) (colB a) r' (pairT (var 0) x')
    have read := pB_at (Γ := Δ) a (var 0) d' x'
    have right := congrMul (.eqRefl D') (congrAp2 powF (.eqRefl d') read.eqSymm)
    have result := le_trans scaled (le_congr (.eqRefl _) right (mul_le_mul_left D' amgm))
    simpa only [Δ, r', d', x', y', C', D', priceValue, product, d, u, Syn.shift, subst_pairT,
      ConciseIPRA.PTm.subst_succ, PTm.subst_mul, pw, subst_ap2] using result
  have hT := same_total a d M x T hRows
  have right := (congrAp2 powF (.eqRefl d) hT).eqTrans (pw_mul_bases d T d)
  have rearranged : Γ ⊢[PRAAx] le (u * (C * pw (ap2 (sumF price) M y) d)) (u * (D * pw T d)) :=
    le_congr (by ipra_ring) ((congrMul (.eqRefl D) right).eqTrans (by ipra_ring)) comparison
  exact mul_le_cancel_at (pw_pos' (Common.one_le_succ r |> Common.pos_of_one_le) d) rearranged

theorem normalized_column_prices_closed (a : PTm 3) (price : PTm 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (equalRowSums a (succ (var 0)) (var 1) (var 2) (var 4) ⟶
      columnPriceBound a price (succ (var 0)) (var 1) (var 2) (var 3) (var 5) (var 6) ⟶
      le (var 5 * pw (ap2 (sumF price) (var 1) (var 3)) (succ (var 0)))
        (var 6 * pw (var 4) (succ (var 0)))) :=
  closeUniv 7 (.impI (.impI (normalized_column_prices a price _ _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

/-- The product of the original positive row totals bounds the power of the
sum of all certified minor prices, a cleared form of the finite height inequality. -/
theorem column_prices_le_product (a : PTm 3) (price : PTm 2) (r M x y : PTm n)
    (hRows : Γ ⊢[PRAAx] rowTotalsPositive a (succ r) M x)
    (hPrices : Γ ⊢[PRAAx] columnPriceBound a price (succ r) M x y one one) :
    Γ ⊢[PRAAx] le (pw (ap2 (sumF price) M y) (succ r)) (totalProduct a (succ r) M x) := by
  let d := succ r
  let T := totalProduct a d M x
  let z := scaledData d M x
  have equal : Γ ⊢[PRAAx] equalRowSums (scaledBody a) d M z T := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
    have rows : Δ ⊢[PRAAx] rowTotalsPositive a (Syn.shift d) (Syn.shift M) (Syn.shift x) := by
      simpa only [Δ, Fm.shift, Syn.shift, subst_rowTotalsPositive] using hRows.shift.wk
    have sum := scaled_row_sum a rows Prf.hyp0
    have e := (oB_at (Γ := Δ) (scaledBody a) (var 0) (Syn.shift M)
      (scaledData (Syn.shift d) (Syn.shift M) (Syn.shift x))).eqTrans sum
    simpa only [Δ, T, z, Syn.shift, subst_totalProduct, subst_scaledData] using e
  have scaledPrice : Γ ⊢[PRAAx] columnPriceBound (scaledBody a) price d M z y (pw T d) T := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    let d' := Syn.shift d
    let M' := Syn.shift M
    let x' := Syn.shift x
    let T' := totalProduct a d' M' x'
    have rows : Δ ⊢[PRAAx] rowTotalsPositive a d' M' x' := by
      simpa only [Δ, d', M', x', Fm.shift, Syn.shift, subst_rowTotalsPositive] using hRows.shift.wk
    have prices : Δ ⊢[PRAAx] columnPriceBound a price d' M' x' (Syn.shift y) one one := by
      simpa only [Δ, d', d, M', x', Fm.shift, Syn.shift, subst_columnPriceBound, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hPrices.shift.wk
    have current := price_at a price d' M' x' (Syn.shift y) one one (var 0) prices Prf.hyp0
    have lhs := mul_le_mul_left (pw T' d') (le_congr (one_mul _) (one_mul _) current)
    have rhs := scaled_column_product (Γ := Δ) a d' M' (var 0) x' rows
    simpa only [Δ, d', M', x', T', T, z, Syn.shift, pw, subst_ap2, subst_totalProduct, subst_scaledData] using
      (le_congr (.eqRefl _) rhs.eqSymm lhs)
  have compare := normalized_column_prices (scaledBody a) price r M z y T (pw T d) T equal scaledPrice
  have pos := Common.pos_of_one_le (total_product_positive a d M x hRows)
  exact mul_le_cancel_at (pw_pos' pos d) (le_congr (.eqRefl _) (mul_comm _ _) compare)

theorem column_prices_le_product_closed (a : PTm 3) (price : PTm 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (rowTotalsPositive a (succ (var 0)) (var 1) (var 2) ⟶
      columnPriceBound a price (succ (var 0)) (var 1) (var 2) (var 3) one one ⟶
      le (pw (ap2 (sumF price) (var 1) (var 3)) (succ (var 0)))
        (totalProduct a (succ (var 0)) (var 1) (var 2))) :=
  closeUniv 4 (.impI (.impI (column_prices_le_product a price _ _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHeightMean
