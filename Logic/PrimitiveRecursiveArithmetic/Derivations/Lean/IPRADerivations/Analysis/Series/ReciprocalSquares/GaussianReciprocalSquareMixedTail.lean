import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquareInterval

/-! Sum an inverse-square error and a fixed per-term error on finite support. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.Analysis.GaussianReciprocalSquareMixedTail

open_ipra
open GaussianMonicResidualRadius (zero_bounded)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bounded_sum bound_congr)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianReciprocalSquareInterval (denominator denominator_positive subst_denominator)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rowNumerator (C D E F k : PTm n) : PTm n := C*F+E*(D*(k*k))
private def rowDenominator (D F k : PTm n) : PTm n := D*(k*k)*F
private def prefixNumerator (N r C D E F : PTm n) : PTm n := C*r*F+E*r*(D*denominator N r)
private def prefixDenominator (N r D F : PTm n) : PTm n := D*denominator N r*F

ipra_subst rowNumerator
ipra_subst rowDenominator
ipra_subst prefixNumerator
ipra_subst prefixDenominator

/-- For the row with positive index k, keep the two errors
C/(D*k²) and E/F in the same finite comparison. -/
def rowsBounded (t : PTm 2) (N r C D E F x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift r) ⟶
    bounded (inst2 t (var 0) (Syn.shift x))
      (rowNumerator (Syn.shift C) (Syn.shift D) (Syn.shift E) (Syn.shift F) (succ (Syn.shift N+var 0)))
      (rowDenominator (Syn.shift D) (Syn.shift F) (succ (Syn.shift N+var 0))))

ipra_subst rowsBounded [Syn.subst_shift,Syn.shift_subst]

private theorem row_at (t : PTm 2) (N r C D E F x i : PTm n)
    (h : Γ ⊢[PRAAx] rowsBounded t N r C D E F x) (hi : Γ ⊢[PRAAx] lt i r) :
    let k := succ (N+i)
    Γ ⊢[PRAAx] bounded (inst2 t i x) (rowNumerator C D E F k) (rowDenominator D F k) := by
  have at_i := h.allE i
  simp only [Fm.subst_imp,subst_lt,subst_bounded,subst_inst2,subst_rowNumerator,subst_rowDenominator,
    PTm.subst_succ,PTm.subst_add,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at at_i
  exact .impE at_i hi

private theorem prefix_positive (N r D F : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] le one (prefixDenominator N r D F) :=
  positive_product _ _ (positive_product _ _ hD (denominator_positive N r hN)) hF

private theorem prefix_zero (t : PTm 2) (N C D E F x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] bounded (sum t zero x) (prefixNumerator N zero C D E F) (prefixDenominator N zero D F) :=
  bound_congr (GaussianRationalFiniteSum.sum_zero t x).eqSymm (by unfold prefixNumerator; ipra_ring) (.eqRefl _)
    (zero_bounded zero _ (prefix_positive N zero D F hN hD hF))

private theorem prefix_step (t : PTm 2) (N r C D E F x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (row : let k := succ (N+r)
      Γ ⊢[PRAAx] bounded (inst2 t r x) (rowNumerator C D E F k) (rowDenominator D F k))
    (ih : Γ ⊢[PRAAx] bounded (sum t r x) (prefixNumerator N r C D E F) (prefixDenominator N r D F)) :
    Γ ⊢[PRAAx] bounded (sum t (succ r) x) (prefixNumerator N (succ r) C D E F)
      (prefixDenominator N (succ r) D F) := by
  let k := succ (N+r)
  let A := prefixDenominator N r D F
  let B := rowDenominator D F k
  let P := prefixDenominator N (succ r) D F
  have hk : Γ ⊢[PRAAx] le one k := Common.one_le_succ (N+r)
  have hA : Γ ⊢[PRAAx] le one A := prefix_positive N r D F hN hD hF
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (positive_product _ _ hD (positive_product _ _ hk hk)) hF
  have hP : Γ ⊢[PRAAx] le one P := prefix_positive N (succ r) D F hN hD hF
  have budget : Γ ⊢[PRAAx] le ((prefixNumerator N r C D E F*B+rowNumerator C D E F k*A)*P)
      (prefixNumerator N (succ r) C D E F*(A*B)) := by
    apply le_of_eq_add (d := C*D*D*N*N*k*F*F*F)
    dsimp only [A,B,P,k,prefixNumerator,prefixDenominator,rowNumerator,rowDenominator,denominator]
    ipra_ring
  exact bound_congr (GaussianRationalFiniteSum.sum_succ t r x).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (positive_product _ _ hA hB) hP budget
      (bounded_sum _ _ _ _ _ _ hA hB ih row))

private theorem prefix_bound (t : PTm 2) (N r C D E F x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (rows : Γ ⊢[PRAAx] rowsBounded t N r C D E F x) :
    Γ ⊢[PRAAx] bounded (sum t r x) (prefixNumerator N r C D E F) (prefixDenominator N r D F) := by
  let sh (u : PTm n) := Syn.shift u
  have all : Γ ⊢[PRAAx] .all (le (var 0) (sh r) ⟶
      bounded (sum t (var 0) (sh x))
        (prefixNumerator (sh N) (var 0) (sh C) (sh D) (sh E) (sh F))
        (prefixDenominator (sh N) (var 0) (sh D) (sh F))) := by
    refine PRA.qfInd _ ⟨le_QF _ _,trivial⟩ ?_ ?_
    · simpa only [Fm.subst_imp,subst_le,subst_bounded,subst_sum,subst_prefixNumerator,subst_prefixDenominator,
        Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,sh] using
        (Prf.impI (prefix_zero t N C D E F x hN hD hF).wk : Γ ⊢[PRAAx] le zero r ⟶ _)
    · let i : PTm (n+1) := var 0
      let prev := le i (sh r) ⟶ bounded (sum t i (sh x))
        (prefixNumerator (sh N) i (sh C) (sh D) (sh E) (sh F)) (prefixDenominator (sh N) i (sh D) (sh F))
      let Δ := prev :: Γ.map Fm.shift
      let Δ' := le (succ i) (sh r) :: Δ
      have rows' : Γ.map Fm.shift ⊢[PRAAx] rowsBounded t (sh N) (sh r) (sh C) (sh D) (sh E) (sh F) (sh x) :=
        by simpa only [Fm.shift,Syn.shift,sh,subst_rowsBounded] using rows.shift
      have hi : Δ' ⊢[PRAAx] lt i (sh r) := Prf.hyp0
      have pr : Δ' ⊢[PRAAx] prev := (Prf.hyp0 : Δ ⊢[PRAAx] prev).wk
      have ih := Prf.impE pr (le_trans (le_succ_self i) hi)
      have step : Δ ⊢[PRAAx] le (succ i) (sh r) ⟶ bounded (sum t (succ i) (sh x))
          (prefixNumerator (sh N) (succ i) (sh C) (sh D) (sh E) (sh F))
          (prefixDenominator (sh N) (succ i) (sh D) (sh F)) :=
        .impI (prefix_step t (sh N) i (sh C) (sh D) (sh E) (sh F) (sh x)
          (Order.shift_one_le hN).wk.wk (Order.shift_one_le hD).wk.wk (Order.shift_one_le hF).wk.wk
          (row_at t _ _ _ _ _ _ _ i rows'.wk.wk hi) ih)
      simpa only [Fm.subst_imp,subst_le,subst_bounded,subst_sum,subst_prefixNumerator,subst_prefixDenominator,
        Syn.subst_var,Syn.repl_zero,subst_repl_shift,sh,i,Δ,prev] using step
  have at_r := all.allE r
  simp only [Fm.subst_imp,subst_le,subst_bounded,subst_sum,subst_prefixNumerator,subst_prefixDenominator,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,sh] at at_r
  exact .impE at_r (le_refl r)

/-- The inverse-square part costs C/(D*N), and only the fixed error
cost is multiplied by the number of retained terms. -/
theorem mixed_tail_bound (t : PTm 2) (N r C D E F x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (rows : Γ ⊢[PRAAx] rowsBounded t N r C D E F x) :
    Γ ⊢[PRAAx] bounded (sum t r x) (C*F+E*r*(D*N)) (D*N*F) :=
  bounded_radius_mono _ _ _ _ _ (prefix_positive N r D F hN hD hF)
    (positive_product _ _ (positive_product _ _ hD hN) hF)
    (le_of_eq_add (d := C*D*N*N*F*F) (by unfold prefixNumerator prefixDenominator denominator; ipra_ring))
    (prefix_bound t N r C D E F x hN hD hF rows)

end LeanProofs.IPRA.Analysis.GaussianReciprocalSquareMixedTail
