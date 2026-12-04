import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostDiskMask
import IPRADerivations.DiophantineNumberTheory.MinkowskiPigeonhole
import IPRADerivations.AnalyticNumberTheory.GoldbachEuler.CanonicalDecomposition

/-!
# Select the actual radius without a boundary root

Each returned occurrence can lie on at most one disk boundary. The bounded
inner search finds a boundary occurrence for one radius, or returns the
root count. The outer search tests exactly the original radius candidates.
A failure would give a repeated root index among the first n+1 candidates,
contradicting distinctness of their squared radii.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 1800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRadiusMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.AnalyticNumberTheory.CanonicalDecomposition (ad_zero)
open LeanProofs.IPRA.Foundations.EigenvalueBound (ad_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.MinkowskiPigeonhole (prefixRange bounded_collision first second)
open RetainedHorizontalCostDiskMask (center physicalCenter radiusNumerator clearedDistanceSquare
  clearedRadiusSquare subst_clearedDistanceSquare subst_clearedRadiusSquare read_disk_boundary
  diskBit disk_bit_cases disk_bit_lt_iff)
open GaussianRationalMetric (qsub)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalHorner (positive_product)
open OneSidedRadiusChoice (radiusChoice)
open RetainedRectangleRootSelection (physicalRoot)
open StandardArithmetic (holds_le)
open StandardGaussianFiniteFolds (eval_numeral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rootData (J R a : PTm n) : PTm n := pairT (pairT J R) a

private def rootBody (top : Bool) : PTm 2 :=
  let s := fstT (var 1)
  let J := fstT s
  let R := sndT s
  let r := entry R (var 0)
  ad (clearedDistanceSquare J R r top) (clearedRadiusSquare J R (sndT (var 1)) r top)

/-- First occurrence on this boundary, or the root count if there is none. -/
def boundaryIndex (J R a : PTm n) (top : Bool) : PTm n :=
  Search.mu (rootBody top) (length R) (rootData J R a)

ipra_subst rootData

@[simp] theorem subst_boundaryIndex {m : ℕ} (σ : Fin n → PTm m) (J R a : PTm n) (top : Bool) :
    Syn.subst σ (boundaryIndex J R a top) =
      boundaryIndex (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ a) top := by
  simp only [boundaryIndex, Search.mu, subst_ap2, subst_length, subst_rootData]

private theorem root_body_at (J R a i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (rootBody top) i (rootData J R a) ≐
      ad (clearedDistanceSquare J R (entry R i) top) (clearedRadiusSquare J R a (entry R i) top) := by
  simp only [rootBody, inst2, subst_clearedDistanceSquare, subst_clearedRadiusSquare,
    subst_entry, subst_fstT, subst_sndT, PTm.subst_add, PTm.subst_monus, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) (pairT J R) a
  ipra_congr (ad (clearedDistanceSquare (var 0) (var 1) (entry (var 1) (var 3)) top)
    (clearedRadiusSquare (var 0) (var 1) (var 2) (entry (var 1) (var 3)) top) : PTm 4)
    with [p.fstE, p.sndE, snd_pair _ _, .eqRefl i]
    using [rootData, subst_clearedDistanceSquare, subst_clearedRadiusSquare, subst_entry]

private theorem boundary_index_le (J R a : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] le (boundaryIndex J R a top) (length R) :=
  (Search.search_spec (Γ := Γ) (f := rootBody top) (length R) zero (rootData J R a)).andE₁

private theorem boundary_index_hit (J R a : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] lt (boundaryIndex J R a top) (length R)) :
    let r := entry R (boundaryIndex J R a top)
    Γ ⊢[PRAAx] clearedDistanceSquare J R r top ≐ clearedRadiusSquare J R a r top := by
  have spec := Search.search_spec (Γ := Γ) (f := rootBody top) (length R) zero (rootData J R a)
  exact ad_zero ((root_body_at J R a (boundaryIndex J R a top) top).eqSymm.eqTrans
    (spec.andE₂.andE₁.impE h))

private def selectBody (top : Bool) : PTm 2 :=
  monus one (eqb (boundaryIndex (fstT (var 1)) (sndT (var 1)) (var 0) top) (length (sndT (var 1))))

/-- Search the original marks from zero through the number of returned roots. -/
def radiusMark (J R : PTm n) (top : Bool) : PTm n :=
  Search.mu (selectBody top) (succ (length R)) (pairT J R)

private theorem select_body_at (J R a : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (selectBody top) a (pairT J R) ≐
      monus one (eqb (boundaryIndex J R a top) (length R)) := by
  simp only [selectBody, inst2, eqb, subst_boundaryIndex, subst_fstT, subst_sndT, subst_length,
    PTm.subst_monus, PTm.subst_add, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (monus one (eqb (boundaryIndex (var 0) (var 1) (var 2) top) (length (var 1))) : PTm 3)
    with [fst_pair J R, snd_pair J R, .eqRefl a]
    using [eqb, subst_boundaryIndex, subst_length]

private theorem boundary_before_mark (J R a : PTm n) (top : Bool)
    (below : Γ ⊢[PRAAx] lt a (radiusMark J R top)) :
    Γ ⊢[PRAAx] lt (boundaryIndex J R a top) (length R) := by
  have spec := Search.search_spec (Γ := Γ) (f := selectBody top) (succ (length R)) a (pairT J R)
  have rejected := spec.andE₂.andE₂.impE below
  refine .orE (lt_or_eq_of_le (boundary_index_le J R a top)) Prf.hyp0 ?_
  have equal : (boundaryIndex J R a top ≐ length R) :: Γ ⊢[PRAAx]
      boundaryIndex J R a top ≐ length R := Prf.hyp0
  have zeroTest := (congrMonus (.eqRefl one) (eqb_of_eq equal)).eqTrans (monus_self one)
  exact .botE _ (rejected.wk.impE ((select_body_at J R a top).wk.eqTrans zeroTest))

private theorem boundary_of_failed_search (J R a : PTm n) (top : Bool)
    (hf : Γ ⊢[PRAAx] radiusMark J R top ≐ succ (length R))
    (ha : Γ ⊢[PRAAx] le a (length R)) :
    Γ ⊢[PRAAx] lt (boundaryIndex J R a top) (length R) :=
  boundary_before_mark J R a top (lt_congr (.eqRefl _) hf.eqSymm (Order.lt_succ_of_le ha))

/-- A candidate that avoids all occurrences is at least the computed first mark. -/
theorem radius_mark_le_of_away (J R a : PTm n) (top : Bool)
    (away : ∀ i : PTm n, Γ ⊢[PRAAx] lt i (length R) ⟶
      neg (clearedDistanceSquare J R (entry R i) top ≐ clearedRadiusSquare J R a (entry R i) top)) :
    Γ ⊢[PRAAx] le (radiusMark J R top) a := by
  refine .orE (lt_or_le a (radiusMark J R top)) ?_ Prf.hyp0
  let E := lt a (radiusMark J R top)
  have i := boundary_before_mark J R a top (Prf.hyp0 : E :: Γ ⊢[PRAAx] E)
  have absent := (away (boundaryIndex J R a top)).wk.impE i
  exact .botE _ (absent.impE (boundary_index_hit J R a top i))


private def colorBody (top : Bool) : PTm 2 :=
  boundaryIndex (fstT (var 1)) (sndT (var 1)) (var 0) top

private def colorF (top : Bool) : PR 2 := PTm.toPR (colorBody top)

private theorem color_at (J R a : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] ap2 (colorF top) a (pairT J R) ≐ boundaryIndex J R a top := by
  refine (show Γ ⊢[PRAAx] ap2 (colorF top) a (pairT J R) ≐ inst2 (colorBody top) a (pairT J R) from by
    simpa only [colorF, ap2, inst2] using toPR_eq (Γ := Γ) (colorBody top) ![a,pairT J R]).eqTrans ?_
  simp only [colorBody, inst2, subst_boundaryIndex, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (boundaryIndex (var 0) (var 1) (var 2) top : PTm 3)
    with [fst_pair J R, snd_pair J R, .eqRefl a] using [subst_boundaryIndex]

private theorem bad_color_prefix (J R : PTm n) (top : Bool)
    (hf : Γ ⊢[PRAAx] radiusMark J R top ≐ succ (length R)) :
    Γ ⊢[PRAAx] prefixRange (colorF top) (length R) (pairT J R) := by
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := le i (Syn.shift (length R)) :: Γ.map Fm.shift
  have fail : Δ ⊢[PRAAx] radiusMark (sh J) (sh R) top ≐ succ (length (sh R)) := by
    simpa only [Δ, sh, Fm.shift, Fm.subst_eq, Syn.shift, radiusMark, Search.mu, subst_ap2, subst_pairT,
      subst_length, ConciseIPRA.PTm.subst_succ] using hf.shift.wk
  have bound : Δ ⊢[PRAAx] le i (length (sh R)) := by
    simpa only [Δ, sh, Syn.shift, subst_length] using (Prf.hyp0 : Δ ⊢[PRAAx] le i (Syn.shift (length R)))
  have within := boundary_of_failed_search (sh J) (sh R) i top fail bound
  simpa only [Δ, sh, i, Syn.shift, subst_length, subst_pairT] using
    lt_congr (color_at (sh J) (sh R) i top).eqSymm (.eqRefl _) within

private theorem cleared_radius_strict (J R i j r : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] lt i j) :
    Γ ⊢[PRAAx] lt (clearedRadiusSquare J R i r top) (clearedRadiusSquare J R j r top) := by
  let A := radiusNumerator R i
  let B := radiusNumerator R j
  let D := rawDen (qsub (center J top) r)
  let base := num 615*(length R+two)
  have step : Γ ⊢[PRAAx] succ A ≐ (base+succ i)+one := by
    dsimp only [A, radiusNumerator, base]
    ipra_ring
  have ab : Γ ⊢[PRAAx] lt A B :=
    le_congr step.eqSymm (.eqRefl B) (add_le_add_right one (add_le_add_left base h))
  have hb : Γ ⊢[PRAAx] le one B := le_trans (zero_lt_succ A) ab
  have square : Γ ⊢[PRAAx] lt (A*A) (B*B) :=
    lt_of_le_of_lt (mul_le_mul_left A (le_of_lt ab)) (Order.mul_lt_mul_right hb ab)
  have d : Γ ⊢[PRAAx] le one D := raw_den_positive _
  exact Order.mul_lt_mul_right (positive_product D D d d) square

private theorem boundary_collision_impossible (J R i j : PTm n) (top : Bool)
    (hi : Γ ⊢[PRAAx] lt (boundaryIndex J R i top) (length R))
    (hj : Γ ⊢[PRAAx] lt (boundaryIndex J R j top) (length R))
    (order : Γ ⊢[PRAAx] lt i j)
    (collision : Γ ⊢[PRAAx] boundaryIndex J R i top ≐ boundaryIndex J R j top) :
    Γ ⊢[PRAAx] Fm.bot := by
  let r := entry R (boundaryIndex J R j top)
  have roots := entry_congr (.eqRefl R) collision
  have left := boundary_index_hit J R i top hi
  have right := boundary_index_hit J R j top hj
  have eL : Γ ⊢[PRAAx] clearedDistanceSquare J R (entry R (boundaryIndex J R i top)) top ≐
      clearedDistanceSquare J R r top := by
    ipra_congr (clearedDistanceSquare (var 0) (var 1) (var 2) top : PTm 3)
      with [.eqRefl J, .eqRefl R, roots] using [subst_clearedDistanceSquare]
  have eR : Γ ⊢[PRAAx] clearedRadiusSquare J R i (entry R (boundaryIndex J R i top)) top ≐
      clearedRadiusSquare J R i r top := by
    ipra_congr (clearedRadiusSquare (var 0) (var 1) (var 2) (var 3) top : PTm 4)
      with [.eqRefl J, .eqRefl R, .eqRefl i, roots] using [subst_clearedRadiusSquare]
  have same := eR.eqSymm.eqTrans (left.eqSymm.eqTrans (eL.eqTrans right))
  exact lt_irrefl _ _ (lt_congr same (.eqRefl _) (cleared_radius_strict J R i j r top order))

/-- In iPRA one of the original n+1 candidates always avoids all n occurrences. -/
theorem radius_mark_in_range (J R : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] le (radiusMark J R top) (length R) := by
  have spec := Search.search_spec (Γ := Γ) (f := selectBody top) (succ (length R)) zero (pairT J R)
  refine .orE (lt_or_eq_of_le spec.andE₁) (Order.le_of_lt_succ Prf.hyp0) ?_
  let Δ := (radiusMark J R top ≐ succ (length R)) :: Γ
  have failure : Δ ⊢[PRAAx] radiusMark J R top ≐ succ (length R) := Prf.hyp0
  have firstBad := boundary_of_failed_search J R zero top failure (zero_le _)
  have positive : Δ ⊢[PRAAx] le one (length R) := le_trans (zero_lt_succ _) firstBad
  let f := colorF top
  let data := pairT J R
  let i := first f (length R) data
  let j := second f (length R) data
  have found := bounded_collision f (length R) data positive (bad_color_prefix J R top failure)
  have order : Δ ⊢[PRAAx] lt i j := found.andE₁
  have hj := found.andE₂.andE₁
  have hi := le_trans (le_of_lt order) hj
  have e := (color_at (Γ := Δ) J R i top).eqSymm.eqTrans
    (found.andE₂.andE₂.eqTrans (color_at J R j top))
  exact .botE _ (boundary_collision_impossible J R i j top
    (boundary_of_failed_search J R i top failure hi)
    (boundary_of_failed_search J R j top failure hj) order e)

/-- At the returned radius, no live occurrence lies on the boundary. -/
theorem radius_mark_away (J R i : PTm n) (top : Bool) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    let r := entry R i
    Γ ⊢[PRAAx] neg (clearedDistanceSquare J R r top ≐ clearedRadiusSquare J R (radiusMark J R top) r top) := by
  intro r
  let a := radiusMark J R top
  have outer := Search.search_spec (Γ := Γ) (f := selectBody top) (succ (length R)) zero (pairT J R)
  have zeroTest := outer.andE₂.andE₁.impE (Order.lt_succ_of_le (radius_mark_in_range J R top))
  have none := Common.eq_of_eqb_compl_zero ((select_body_at J R a top).eqSymm.eqTrans zeroTest)
  have inner := Search.search_spec (Γ := Γ) (f := rootBody top) (length R) i (rootData J R a)
  have noRoot := inner.andE₂.andE₂.impE (lt_congr (.eqRefl _) none.eqSymm hi)
  refine .impI (.impE noRoot.wk ?_)
  let E := clearedDistanceSquare J R r top ≐ clearedRadiusSquare J R a r top
  let L := clearedDistanceSquare J R r top
  have same := (ad_congr (.eqRefl L) (Prf.hyp0 : E :: Γ ⊢[PRAAx] E).eqSymm).eqTrans
    ((congrAdd (monus_self L) (monus_self L)).eqTrans (zero_add zero))
  exact (root_body_at J R a i top).wk.eqTrans same

/-- The mask at the computed radius is a strict partition inside iPRA. -/
theorem radius_mark_partition_at (J R i : PTm n) (top : Bool) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    let a := radiusMark J R top
    let r := entry R i
    let L := clearedDistanceSquare J R r top
    let U := clearedRadiusSquare J R a r top
    Γ ⊢[PRAAx] (diskBit J R a r top ≐ one ⋏ lt L U) ⋎ (diskBit J R a r top ≐ zero ⋏ lt U L) := by
  intro a r L U
  have reflect := disk_bit_lt_iff (Γ := Γ) J R a r top
  have noBoundary := radius_mark_away J R i top hi
  refine .orE (lt_or_le L U) (.orI₁ (.andI (reflect.wk.iffMpr Prf.hyp0) Prf.hyp0)) ?_
  let Δ := le U L :: Γ
  have neq : Δ ⊢[PRAAx] neg (U ≐ L) := .impI (noBoundary.wk.wk.impE Prf.hyp0.eqSymm)
  have outside := Order.lt_of_le_of_ne (Prf.hyp0 : Δ ⊢[PRAAx] le U L) neq
  refine .orE (disk_bit_cases J R a r top) (.orI₂ (.andI Prf.hyp0 outside.wk)) ?_
  have inside : (diskBit J R a r top ≐ one) :: Δ ⊢[PRAAx] lt L U := reflect.wk.wk.iffMp Prf.hyp0
  exact le_lt_absurd _ (le_of_lt inside) outside.wk

/-- Standard-model reading of the computed radius on the original signed disk. -/
theorem read_radius_mark (J R : PTm n) (top : Bool) (e : Fin n → ℕ) :
    let a := termValue (radiusMark J R top) e
    let n := termValue (length R) e
    a ≤ n ∧ ∀ i < n,
      ‖physicalCenter (termValue J e) top-physicalRoot (entry R (num i)) J e‖ ≠ radiusChoice n a := by
  intro a n
  have within := (holds_le _ _ e).1 (naturalTerms_sound (radius_mark_in_range (Γ := []) J R top) e (by simp))
  refine ⟨within, ?_⟩
  intro i hi equal
  let A := lt (num i) (length R)
  have hA : naturalTerms.Holds A e := (StandardArithmetic.holds_lt _ _ e).2 (by simpa only [eval_numeral] using hi)
  have away := naturalTerms_sound (radius_mark_away (Γ := [A]) J R (num i) top Prf.hyp0) e (by simp [hA])
  exact away ((read_disk_boundary J R (radiusMark J R top) (entry R (num i)) top e).2 equal)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRadiusMark
