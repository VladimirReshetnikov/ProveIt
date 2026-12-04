import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Core.Reindex
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianScaledReciprocalSquareInterval

/-! Reciprocal-square bounds on a bounded set of original Gaussian rows.
The padding gives the existing telescope its all-row input. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedBoundedSquareSummation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product qzero)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr)
open GaussianRationalMonicReconstruction (active active_off active_on subst_active)
open GaussianRationalFiniteProduct (offset_at)
open GaussianMonicResidualRadius (zero_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def squareRows (t : PTm 2) (N L C D x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift L) ⟶ bounded (inst2 t (var 0) (Syn.shift x)) (Syn.shift C)
    (Syn.shift D*(succ (Syn.shift N+var 0)*succ (Syn.shift N+var 0))))

ipra_subst squareRows [subst_bounded,subst_inst2,Syn.subst_shift,Syn.shift_subst,
  ConciseIPRA.PTm.subst_succ]

theorem square_row_at (t : PTm 2) (N L C D x i : PTm n)
    (h : Γ ⊢[PRAAx] squareRows t N L C D x) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] bounded (inst2 t i x) C (D*(succ (N+i)*succ (N+i))) := by
  apply Prf.impE ?_ hi
  ipra_simpa_inst [squareRows,Fm.subst_imp,subst_lt,subst_bounded,subst_inst2,
    LeanProofs.IPRA.PTm.subst_mul,LeanProofs.IPRA.PTm.subst_add,ConciseIPRA.PTm.subst_succ] using h.allE i

private def paddedBody (t : PTm 2) : PTm 2 :=
  active (var 0) (inst2 t (var 0) (sndT (var 1))) (fstT (var 1))

private theorem padded_body_at (t : PTm 2) (L x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (paddedBody t) i (pairT L x) ≐ active i (inst2 t i x) L := by
  simp only [paddedBody,inst2,subst_active,subst_reindex2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (active (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl _,congrInst2 t (.eqRefl _) (snd_pair L x),fst_pair L x] using [subst_active,inst2]

private theorem padded_sum (t : PTm 2) (L x : PTm n) :
    Γ ⊢[PRAAx] sum (paddedBody t) L (pairT L x) ≐ sum t L x := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift,subst_pairT]
  exact (padded_body_at t (Syn.shift L) (Syn.shift x) (var 0)).eqTrans
    (active_on _ _ _ Prf.hyp0)

private theorem padded_rows (t : PTm 2) (N L C D x : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hrows : Γ ⊢[PRAAx] squareRows t N L C D x) :
    Γ ⊢[PRAAx] GaussianScaledReciprocalSquareInterval.rows (paddedBody t) N C D (pairT L x) := by
  refine .allI ?_
  simp only [Syn.shift,subst_pairT]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := Γ.map Fm.shift
  have h : Δ ⊢[PRAAx] squareRows t (sh N) (sh L) (sh C) (sh D) (sh x) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_squareRows] using hrows.shift
  have read := padded_body_at (Γ := Δ) t (sh L) (sh x) i
  refine .orE (lt_or_le i (sh L)) ?_ ?_
  · exact bound_congr (read.wk.eqTrans (active_on _ _ _ Prf.hyp0)).eqSymm (.eqRefl _) (.eqRefl _)
      (square_row_at t (sh N) (sh L) (sh C) (sh D) (sh x) i h.wk Prf.hyp0)
  · let k := succ (sh N+i)
    have hk := Common.one_le_succ (Γ := Δ) (sh N+i)
    have hd := positive_product _ _ (Order.shift_one_le hD) (positive_product k k hk hk)
    exact bound_congr (read.wk.eqTrans (active_off _ _ _ Prf.hyp0)).eqSymm (.eqRefl _) (.eqRefl _)
      (zero_bounded (sh C) _ hd.wk)

/-- The finite suffix after N has bound C/(D*N) using only its L rows. -/
theorem window_bound (t : PTm 2) (N L C D x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hrows : Γ ⊢[PRAAx] squareRows t N L C D x) :
    Γ ⊢[PRAAx] bounded (sum t L x) C (D*N) :=
  bound_congr (padded_sum t L x) (.eqRefl _) (.eqRefl _)
    (GaussianScaledReciprocalSquareInterval.tail_bound (paddedBody t) N L C D (pairT L x)
      hN hD (padded_rows t N L C D x hD hrows))

/-- The finite head including the first positive row has bound 2*C/D. -/
theorem prefix_bound (t : PTm 2) (L C D x : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (hD : Γ ⊢[PRAAx] le one D) (hrows : Γ ⊢[PRAAx] squareRows t zero L C D x) :
    Γ ⊢[PRAAx] bounded (sum t L x) (two*C) D :=
  bound_congr ((sum_index_congr (paddedBody t) (Common.pos_of_one_le hL).eqSymm (.eqRefl _)).eqTrans
    (padded_sum t L x)) (.eqRefl _) (.eqRefl _)
    (GaussianScaledReciprocalSquareInterval.full_prefix_bound (paddedBody t) (pred L) C D (pairT L x)
      hD (padded_rows t zero L C D x hD hrows))

/-- A finite prefix difference has the original reciprocal-square
bound using only the row certificate through the larger cutoff. -/
theorem prefix_gap (t : PTm 2) (A X C D x : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hAX : Γ ⊢[PRAAx] le A X) (hD : Γ ⊢[PRAAx] le one D)
    (hrows : Γ ⊢[PRAAx] squareRows t zero X C D x) :
    Γ ⊢[PRAAx] distanceBounded (sum t X x) (sum t A x) C (D*A) := by
  let R := monus X A
  let y := pairT A x
  have shape : Γ ⊢[PRAAx] squareRows (offB t) A R C D y := by
    refine .allI (.impI ?_)
    simp only [R,y,Syn.shift,subst_pairT,LeanProofs.IPRA.PTm.subst_monus]
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := Γ.map Fm.shift
    let Κ := lt i (monus (sh X) (sh A)) :: Δ
    have hb : Κ ⊢[PRAAx] lt i (monus (sh X) (sh A)) := Prf.hyp0
    have live : Κ ⊢[PRAAx] lt (sh A+i) (sh X) :=
      le_congr (add_succ (sh A) i) (eq_add_of_le (Order.shift_le hAX).wk).eqSymm (add_le_add_left _ hb)
    have h : Δ ⊢[PRAAx] squareRows t zero (sh X) (sh C) (sh D) (sh x) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_squareRows,ConciseIPRA.PTm.subst_zero] using hrows.shift
    have read := offset_at (Γ := Κ) t (sh A) i (sh x)
    have index := congrSucc (zero_add (Γ := Κ) (sh A+i))
    exact bound_congr read.eqSymm (.eqRefl _) (congrMul (.eqRefl _) (congrMul index index))
      (square_row_at t zero (sh X) (sh C) (sh D) (sh x) (sh A+i) h.wk live)
  have tail := window_bound (offB t) A R C D y hA hD shape
  have split := (sum_index_congr t (eq_add_of_le hAX) (.eqRefl x)).eqTrans
    (GaussianRationalMatrixFiniteSums.sum_split t A R x)
  exact bound_congr ((qsub_congr split (.eqRefl _)).eqTrans
    (qadd_sub_cancel _ _ (sum_canonical (offB t) R y))).eqSymm (.eqRefl _) (.eqRefl _) tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedBoundedSquareSummation
