import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.Powers
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.CongruenceTactic

/-!
# Finite dyadic bounds on natural cost mass

Truncate each cost at the current dyadic threshold. Doubling the threshold
increases the truncated cost by at most the old threshold, and only for
an entry strictly greater than it. Summing the increments gives the total
cost bound by the weighted cardinalities of these strict exceedance sets.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.NaturalDyadicCostLayers

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.Common (congrSg congrPairT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threshold (W j : PTm n) : PTm n := W*pw two j
def mark (T c : PTm n) : PTm n := sg (monus c T)

private def clipped (T c : PTm n) : PTm n := monus c (monus c T)

ipra_subst threshold [pw, PTm.subst_succ, PTm.subst_zero]
ipra_subst mark [sg, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero]
ipra_subst clipped [PTm.subst_monus]

theorem mark_zero {T c : PTm n} (h : Γ ⊢[PRAAx] le c T) : Γ ⊢[PRAAx] mark T c ≐ zero :=
  (congrSg h).eqTrans sg_zero

theorem mark_one {T c : PTm n} (h : Γ ⊢[PRAAx] lt T c) : Γ ⊢[PRAAx] mark T c ≐ one :=
  Common.sg_of_one_le (Common.one_le_monus_of_lt T c h)

private theorem clipped_at_cost {T c : PTm n} (h : Γ ⊢[PRAAx] le c T) : Γ ⊢[PRAAx] clipped T c ≐ c :=
  (congrMonus (.eqRefl c) h).eqTrans (monus_zero c)

private theorem clipped_at_threshold {T c : PTm n} (h : Γ ⊢[PRAAx] le T c) :
    Γ ⊢[PRAAx] clipped T c ≐ T :=
  (congrMonus (eq_add_of_le h) (.eqRefl _)).eqTrans (add_monus T (monus c T))

private theorem clipped_le_threshold (T c : PTm n) : Γ ⊢[PRAAx] le (clipped T c) T := by
  refine .orE (le_total c T) ?_ ?_
  · exact le_congr (clipped_at_cost Prf.hyp0).eqSymm (.eqRefl _) Prf.hyp0
  · exact le_congr (clipped_at_threshold Prf.hyp0).eqSymm (.eqRefl _) (le_refl _)

private theorem clipped_step (T c : PTm n) :
    Γ ⊢[PRAAx] le (clipped (T+T) c) (clipped T c+T*mark T c) := by
  refine .orE (lt_or_le T c) ?_ ?_
  · have ht : lt T c :: Γ ⊢[PRAAx] lt T c := Prf.hyp0
    have rhs := congrAdd (clipped_at_threshold (le_of_lt ht))
      ((congrMul (.eqRefl T) (mark_one ht)).eqTrans (Common.mul_one_right T))
    exact le_congr (.eqRefl _) rhs.eqSymm (clipped_le_threshold (T+T) c)
  · have hc : le c T :: Γ ⊢[PRAAx] le c T := Prf.hyp0
    have rhs := (congrAdd (clipped_at_cost hc)
      ((congrMul (.eqRefl T) (mark_zero hc)).eqTrans (mul_zero T))).eqTrans (add_zero c)
    exact le_congr (.eqRefl _) rhs.eqSymm (Common.monus_le_self _ _)

private theorem threshold_zero (W : PTm n) : Γ ⊢[PRAAx] threshold W zero ≐ W :=
  (congrMul (.eqRefl W) (pw_zero two)).eqTrans (Common.mul_one_right W)

private theorem threshold_succ (W j : PTm n) :
    Γ ⊢[PRAAx] threshold W (succ j) ≐ threshold W j+threshold W j := by
  exact (congrMul (.eqRefl W) (pw_succ two j)).eqTrans (by unfold threshold; ipra_ring)

/-- Sum a finite bound on successive increases, retaining the original initial cap. -/
private theorem le_of_increments (V L : PTm 2) (K x y initial : PTm n)
    (base : Γ ⊢[PRAAx] le (inst2 V zero x) initial)
    (step : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      le (inst2 V (succ (var 0)) (Syn.shift x))
        (inst2 V (var 0) (Syn.shift x)+inst2 L (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (inst2 V K x) (initial+ap2 (sumF L) K y) := by
  let P : Fm PTm (n+1) := le (inst2 V (var 0) (Syn.shift x))
    (Syn.shift initial+ap2 (sumF L) (var 0) (Syn.shift y))
  have result : Γ ⊢[PRAAx] P.subst (Syn.inst K) := by
    refine qfIndUpTo K (le_QF _ _) ?_ ?_
    · simpa only [P, subst_le, subst_ap2, subst_inst2, PTm.subst_add, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift] using le_congr (.eqRefl _)
        ((congrAdd (.eqRefl initial) (sum_zero L y)).eqTrans (add_zero initial)).eqSymm base
    · simp only [P, subst_le, subst_ap2, subst_inst2, PTm.subst_add, Syn.subst_var,
        Syn.repl_zero, LeanProofs.IPRA.subst_repl_shift]
      refine .impI ?_
      let Δ := lt (var 0) (Syn.shift K) :: P :: Γ.map Fm.shift
      have range : Δ ⊢[PRAAx] lt (var 0) (Syn.shift K) := Prf.hyp0
      have bound := Prf.impE step.allOpen.wk.wk range
      have sumRead := (congrAdd (.eqRefl (Syn.shift initial))
        (sum_succ' (Γ := Δ) L (var 0) (Syn.shift y))).eqTrans (add_assoc _ _ _).eqSymm
      exact le_congr (.eqRefl _) sumRead.eqSymm
        (le_trans bound (add_le_add_right (inst2 L (var 0) (Syn.shift y)) Prf.hyp1))
  simpa only [P, subst_le, subst_ap2, subst_inst2, PTm.subst_add, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] using result

private def pointThreshold : PTm 2 := threshold (fstT (var 1)) (var 0)

private def clippedPointBody : PTm 2 := clipped pointThreshold (sndT (var 1))

/-- The weight of the strict exceedance of one cost at the current layer.
The body data are `pairT W c`. -/
def pointLayerBody : PTm 2 := pointThreshold*mark pointThreshold (sndT (var 1))

private theorem point_threshold_at (W c j : PTm n) :
    Γ ⊢[PRAAx] inst2 pointThreshold j (pairT W c) ≐ threshold W j := by
  simp only [pointThreshold, inst2, subst_threshold, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (fst_pair _ _) (.eqRefl _)

private theorem clipped_point_at (W c j : PTm n) :
    Γ ⊢[PRAAx] inst2 clippedPointBody j (pairT W c) ≐ clipped (threshold W j) c := by
  simp only [clippedPointBody, inst2, subst_clipped, subst_sndT, Syn.subst_var, Matrix.cons_val_one]
  change Γ ⊢[PRAAx] clipped (inst2 pointThreshold j (pairT W c)) (sndT (pairT W c)) ≐ clipped (threshold W j) c
  ipra_congr (clipped (var 0) (var 1) : PTm 2)
    with [point_threshold_at W c j, snd_pair W c] using [subst_clipped]

theorem point_layer_at (W c j : PTm n) :
    Γ ⊢[PRAAx] inst2 pointLayerBody j (pairT W c) ≐ threshold W j*mark (threshold W j) c := by
  simp only [pointLayerBody, inst2, subst_mark, subst_sndT, PTm.subst_mul, Syn.subst_var, Matrix.cons_val_one]
  let T := inst2 pointThreshold j (pairT W c)
  change Γ ⊢[PRAAx] T*mark T (sndT (pairT W c)) ≐ threshold W j*mark (threshold W j) c
  have same := point_threshold_at (Γ := Γ) W c j
  refine congrMul same ?_
  ipra_congr (mark (var 0) (var 1) : PTm 2) with [same, snd_pair W c] using [subst_mark]

/-- One cost bounded by `W*G`, with `G ≤ 2^K`, is at most the base
threshold plus the sum of its strict dyadic exceedance weights. -/
theorem dyadic_cost_le (c W G K : PTm n) (hc : Γ ⊢[PRAAx] le c (W*G)) (hG : Γ ⊢[PRAAx] le G (pw two K)) :
    Γ ⊢[PRAAx] le c (W+ap2 (sumF pointLayerBody) K (pairT W c)) := by
  let x := pairT W c
  have read : Γ ⊢[PRAAx] inst2 clippedPointBody K x ≐ c :=
    (clipped_point_at W c K).eqTrans (clipped_at_cost (le_trans hc (mul_le_mul_left W hG)))
  have baseRead := threshold_zero (Γ := Γ) W
  have baseCap : Γ ⊢[PRAAx] clipped (threshold W zero) c ≐ clipped W c := by
    ipra_congr (clipped (var 0) (var 1) : PTm 2) with [baseRead, .eqRefl c] using [subst_clipped]
  have base := le_congr ((clipped_point_at W c zero).eqTrans baseCap).eqSymm (.eqRefl _)
    (clipped_le_threshold W c)
  refine le_congr read (.eqRefl _) (le_of_increments clippedPointBody pointLayerBody K x x W base (.allI (.impI ?_)))
  let j : PTm (n+1) := var 0
  let W' := Syn.shift W
  let c' := Syn.shift c
  let Δ := lt j (Syn.shift K) :: Γ.map Fm.shift
  have next : Δ ⊢[PRAAx] clipped (threshold W' (succ j)) c' ≐ clipped (threshold W' j+threshold W' j) c' := by
    ipra_congr (clipped (var 0) (var 1) : PTm 2) with [threshold_succ W' j, .eqRefl c'] using [subst_clipped]
  simpa only [Δ, x, j, W', c', Syn.shift, subst_pairT] using
    le_congr ((clipped_point_at W' c' (succ j)).eqTrans next).eqSymm
      (congrAdd (clipped_point_at W' c' j).eqSymm (point_layer_at W' c' j).eqSymm)
      (clipped_step (threshold W' j) c')

private def clippedBody (A : PTm 2) : PTm 2 :=
  clipped (fstT (var 1)) (inst2 A (var 0) (sndT (var 1)))

/-- Read a strict exceedance bit from the threshold and the original cost data. -/
def markBody (A : PTm 2) : PTm 2 :=
  mark (fstT (var 1)) (inst2 A (var 0) (sndT (var 1)))

/-- The number of literal cost entries strictly above the threshold. -/
def tailCount (A : PTm 2) (N T x : PTm n) : PTm n :=
  ap2 (sumF (markBody A)) N (pairT T x)

ipra_subst tailCount [subst_ap2, subst_pairT]

def layerData (W N x : PTm n) : PTm n := pairT (pairT W N) x

/-- The threshold times the number of costs strictly above it. -/
def massLayerBody (A : PTm 2) : PTm 2 :=
  let T := threshold (fstT (fstT (var 1))) (var 0)
  T*tailCount A (sndT (fstT (var 1))) T (sndT (var 1))

private def massCapBody (A : PTm 2) : PTm 2 :=
  let T := threshold (fstT (fstT (var 1))) (var 0)
  ap2 (sumF (clippedBody A)) (sndT (fstT (var 1))) (pairT T (sndT (var 1)))

ipra_subst layerData [subst_pairT]

private theorem clipped_at (A : PTm 2) (T i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (clippedBody A) i (pairT T x) ≐ clipped T (inst2 A i x) := by
  simp only [clippedBody, inst2, subst_clipped, subst_fstT, subst_sndT, Syn.subst_subst, Syn.subst_var,
    subst_vecCons, subst_vecEmpty, Matrix.cons_val_zero, Matrix.cons_val_one]
  change Γ ⊢[PRAAx] clipped (fstT (pairT T x)) (inst2 A i (sndT (pairT T x))) ≐ clipped T (inst2 A i x)
  ipra_congr (clipped (var 0) (inst2 A (var 1) (var 2)) : PTm 3)
    with [fst_pair _ _, .eqRefl i, snd_pair _ _] using [subst_clipped, subst_inst2]

theorem mark_at (A : PTm 2) (T i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (markBody A) i (pairT T x) ≐ mark T (inst2 A i x) := by
  simp only [markBody, inst2, subst_mark, subst_fstT, subst_sndT, Syn.subst_subst, Syn.subst_var,
    subst_vecCons, subst_vecEmpty, Matrix.cons_val_zero, Matrix.cons_val_one]
  change Γ ⊢[PRAAx] mark (fstT (pairT T x)) (inst2 A i (sndT (pairT T x))) ≐ mark T (inst2 A i x)
  ipra_congr (mark (var 0) (inst2 A (var 1) (var 2)) : PTm 3)
    with [fst_pair _ _, .eqRefl i, snd_pair _ _] using [subst_mark, subst_inst2]

private def cappedMass (A : PTm 2) (N T x : PTm n) : PTm n :=
  ap2 (sumF (clippedBody A)) N (pairT T x)

ipra_subst cappedMass [subst_ap2, subst_pairT]

private theorem mass_cap_at (A : PTm 2) (W N x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (massCapBody A) j (layerData W N x) ≐ cappedMass A N (threshold W j) x := by
  let u := fst_pair (Γ := Γ) (pairT W N) x
  simp only [massCapBody, inst2, subst_ap2, subst_pairT, subst_threshold, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let d := pairT (pairT W N) x
  change Γ ⊢[PRAAx] cappedMass A (sndT (fstT d)) (threshold (fstT (fstT d)) j) (sndT d) ≐
    cappedMass A N (threshold W j) x
  ipra_congr (cappedMass A (var 0) (threshold (var 1) (var 2)) (var 3) : PTm 4)
    with [u.sndE, u.fstE, .eqRefl j, snd_pair (pairT W N) x] using [subst_cappedMass, subst_threshold]

theorem mass_layer_at (A : PTm 2) (W N x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (massLayerBody A) j (layerData W N x) ≐
      threshold W j*tailCount A N (threshold W j) x := by
  let u := fst_pair (Γ := Γ) (pairT W N) x
  simp only [massLayerBody, inst2, subst_tailCount, subst_threshold, subst_fstT, subst_sndT, PTm.subst_mul,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let d := pairT (pairT W N) x
  let T := threshold (fstT (fstT d)) j
  change Γ ⊢[PRAAx] T*tailCount A (sndT (fstT d)) T (sndT d) ≐
    threshold W j*tailCount A N (threshold W j) x
  have same : Γ ⊢[PRAAx] T ≐ threshold W j := congrMul u.fstE (.eqRefl _)
  refine congrMul same ?_
  ipra_congr (tailCount A (var 0) (var 1) (var 2) : PTm 3)
    with [u.sndE, same, snd_pair (pairT W N) x] using [subst_tailCount]

private theorem mass_cap_step (A : PTm 2) (N T x : PTm n) :
    Γ ⊢[PRAAx] le (cappedMass A N (T+T) x) (cappedMass A N T x+T*tailCount A N T x) := by
  let y := pairT (T+T) x
  let z := pairT T x
  refine le_congr (one_mul _) (congrAdd (one_mul _) (.eqRefl _))
    (sum_scaled_le_weighted_pair (clippedBody A) (clippedBody A) (markBody A)
      one one T y z z N (.allI (.impI ?_)))
  let i : PTm (n+1) := var 0
  let T' := Syn.shift T
  let x' := Syn.shift x
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  have l := clipped_at (Γ := Δ) A (T'+T') i x'
  have u := clipped_at (Γ := Δ) A T' i x'
  have hit := mark_at (Γ := Δ) A T' i x'
  simpa only [Δ, y, z, T', x', i, Syn.shift, subst_pairT, PTm.subst_add, PTm.subst_succ, PTm.subst_zero] using
    le_congr ((congrMul (.eqRefl one) l).eqTrans (one_mul _)).eqSymm
      (congrAdd ((congrMul (.eqRefl one) u).eqTrans (one_mul _)).eqSymm (congrMul (.eqRefl T') hit).eqSymm)
      (clipped_step T' (inst2 A i x'))

/-- Bound total cost by the base rectangle plus each dyadic layer's exact
threshold times its strict exceedance count. -/
theorem cost_mass_le_dyadic_layers (A : PTm 2) (N W G K x : PTm n)
    (hG : Γ ⊢[PRAAx] le G (pw two K))
    (cost : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 A (var 0) (Syn.shift x)) (Syn.shift (W*G)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF A) N x)
      (N*W+ap2 (sumF (massLayerBody A)) K (layerData W N x)) := by
  let z := layerData W N x
  let T := threshold W K
  have top : Γ ⊢[PRAAx] cappedMass A N T x ≐ ap2 (sumF A) N x := by
    refine sum_congr_bounded (clippedBody A) A (pairT T x) x N (.allI (.impI ?_))
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    have h := cost.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift N))
    have limit : Δ ⊢[PRAAx] le (Syn.shift (W*G)) (Syn.shift T) :=
      (Order.shift_le (mul_le_mul_left W hG)).wk
    simpa only [Δ, T, i, Syn.shift, subst_pairT] using
      (clipped_at A (Syn.shift T) i (Syn.shift x)).eqTrans (clipped_at_cost (le_trans h limit))
  have baseEq : Γ ⊢[PRAAx] inst2 (massCapBody A) zero z ≐ cappedMass A N W x :=
    (mass_cap_at A W N x zero).eqTrans (congrAp2 _ (.eqRefl _) (congrPairT (threshold_zero W) (.eqRefl _)))
  have base : Γ ⊢[PRAAx] le (inst2 (massCapBody A) zero z) (N*W) := by
    refine le_congr baseEq.eqSymm (.eqRefl _) (sum_le_uniform_bound (clippedBody A) (.allI (.impI ?_)))
    simpa only [Syn.shift, subst_pairT] using le_congr
      (clipped_at A (Syn.shift W) (var 0) (Syn.shift x)).eqSymm (.eqRefl _)
      (clipped_le_threshold (Syn.shift W) (inst2 A (var 0) (Syn.shift x)))
  refine le_congr ((mass_cap_at A W N x K).eqTrans top) (.eqRefl _)
    (le_of_increments (massCapBody A) (massLayerBody A) K z z (N*W) base (.allI (.impI ?_)))
  let j : PTm (n+1) := var 0
  let W' := Syn.shift W
  let N' := Syn.shift N
  let x' := Syn.shift x
  let T' := threshold W' j
  let Δ := lt j (Syn.shift K) :: Γ.map Fm.shift
  have next : Δ ⊢[PRAAx] inst2 (massCapBody A) (succ j) (layerData W' N' x') ≐ cappedMass A N' (T'+T') x' :=
    (mass_cap_at A W' N' x' (succ j)).eqTrans (congrAp2 _ (.eqRefl _) (congrPairT (threshold_succ W' j) (.eqRefl _)))
  simpa only [Δ, z, j, W', N', x', T', Syn.shift, subst_layerData] using
    le_congr next.eqSymm
      (congrAdd (mass_cap_at A W' N' x' j).eqSymm (mass_layer_at A W' N' x' j).eqSymm)
      (mass_cap_step A N' T' x')

end LeanProofs.IPRA.Analysis.NaturalDyadicCostLayers
