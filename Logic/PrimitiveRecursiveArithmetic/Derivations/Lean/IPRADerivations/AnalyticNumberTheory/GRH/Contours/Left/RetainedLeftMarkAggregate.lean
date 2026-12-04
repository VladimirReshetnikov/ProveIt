import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftClearanceCount
import IPRADerivations.Core.Search
import IPRADerivations.Core.SumOrder

/-!
# Passing left mark from a score mass bound

Search the original left mesh, including both endpoints. The score body
and its budget are parameters, while clearance is the actual report bit.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 2400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftMarkAggregate

open_ipra
open RetainedLeftClearanceCount (badBody badData badCount bad_bit_cases guard_of_bad_bit_zero
  report_bad_count_scaled subst_badData)
open RetainedSelectedMeshSchedule (reportLeftDivisions reportHeightDivisions safetyDenominator)
open RetainedRectangleRootSelection (leftNumerator meshDenominator)
open RetainedVerticalContourClearance (realGuard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def scanData (x y B : PTm n) : PTm n := pairT y (pairT B x)

private def scanBody (score : PTm 2) : PTm 2 :=
  PairedSum.fstB badBody + monus (PairedSum.sndB (PairedSum.sndB score)) (fstT (sndT (var 1)))

private theorem scan_at (score : PTm 2) (x y B i : PTm n) :
    Γ ⊢[PRAAx] inst2 (scanBody score) i (scanData x y B) ≐
      inst2 badBody i y + monus (inst2 score i x) B := by
  let p := scanData x y B
  have e : inst2 (scanBody score) i p =
      inst2 (PairedSum.fstB badBody) i p +
        monus (inst2 (PairedSum.sndB (PairedSum.sndB score)) i p) (fstT (sndT p)) := by
    simp only [scanBody, inst2, PTm.subst_add, PTm.subst_monus, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [e, PairedSum.inst2_fstB, PairedSum.inst2_sndB, PairedSum.inst2_sndB]
  have tail : Γ ⊢[PRAAx] sndT p ≐ pairT B x := snd_pair _ _
  exact congrAdd (congrInst2 badBody (.eqRefl _) (fst_pair _ _))
    (congrMonus (congrInst2 score (.eqRefl _) tail.sndE) tail.fstE)

/-- The first mark with the original safety clearance and score at most the budget. -/
def findMark (score : PTm 2) (x J R N B : PTm n) : PTm n :=
  Search.mu (scanBody score) (succ N) (scanData x (badData J R N) B)

private theorem subst_findMark (score : PTm 2) (x J R N B : PTm n) {m : ℕ}
    (σ : Fin n → PTm m) :
    Syn.subst σ (findMark score x J R N B) =
      findMark score (Syn.subst σ x) (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ N) (Syn.subst σ B) := by
  simp only [findMark, Search.mu, subst_ap2, scanData, subst_pairT, subst_badData, PTm.subst_succ]

/-- Any passing mark bounds the result of the search from above. -/
theorem find_mark_le_of_pass (score : PTm 2) (x J R N B i : PTm n)
    (hi : Γ ⊢[PRAAx] le i N)
    (clear : Γ ⊢[PRAAx] inst2 badBody i (badData J R N) ≐ zero)
    (afford : Γ ⊢[PRAAx] le (inst2 score i x) B) :
    Γ ⊢[PRAAx] le (findMark score x J R N B) i :=
  (Search.search_found ((scan_at score x (badData J R N) B i).eqTrans
    ((congrAdd clear afford).eqTrans (zero_add _))) (Order.lt_succ_of_le hi)).andE₂.andE₂

/-- Sum the supplied score over every mark of the original left mesh. -/
def scoreMass (score : PTm 2) (x N : PTm n) : PTm n :=
  ap2 (sumF score) (succ N) x

private def weightedBadBody : PTm 2 := fstT (var 1)*PairedSum.sndB badBody

private theorem weighted_at (K y i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightedBadBody i (pairT K y) ≐ K*inst2 badBody i y := by
  have e : inst2 weightedBadBody i (pairT K y) =
      fstT (pairT K y)*inst2 (PairedSum.sndB badBody) i (pairT K y) := by
    simp only [weightedBadBody, inst2, PTm.subst_mul, subst_fstT, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [e, PairedSum.inst2_sndB]
  exact congrMul (fst_pair _ _) (congrInst2 badBody (.eqRefl _) (snd_pair _ _))

private theorem pointwise_at_failure (score : PTm 2) (x J R N B i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (succ N))
    (fail : Γ ⊢[PRAAx] lt N (findMark score x J R N B)) :
    Γ ⊢[PRAAx] le (succ B) (inst2 score i x + succ B*inst2 badBody i (badData J R N)) := by
  let A := inst2 badBody i (badData J R N)
  let C := inst2 score i x
  refine .orE (bad_bit_cases J R N i) ?_ ?_
  · let Δ := (A ≐ zero) :: Γ
    have expensive : Δ ⊢[PRAAx] lt B C := by
      refine .orE (lt_or_le B C) Prf.hyp0 ?_
      have h := find_mark_le_of_pass score x J R N B i (Order.le_of_lt_succ hi.wk.wk)
        (Prf.hyp1 : le C B :: Δ ⊢[PRAAx] A ≐ zero) Prf.hyp0
      exact le_lt_absurd _ (le_trans h (Order.le_of_lt_succ hi.wk.wk)) fail.wk.wk
    have e : Δ ⊢[PRAAx] C + succ B*A ≐ C :=
      (congrAdd (.eqRefl _) ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _))).eqTrans (add_zero _)
    exact le_congr (.eqRefl _) e.eqSymm expensive
  · have e : (A ≐ one) :: Γ ⊢[PRAAx] C+succ B*A ≐ C+succ B :=
      congrAdd (.eqRefl _) ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (Common.mul_one_right _))
    exact le_congr (.eqRefl _) e.eqSymm (le_add_left (succ B) C)

private theorem failure_mass (score : PTm 2) (x J R N B : PTm n)
    (fail : Γ ⊢[PRAAx] lt N (findMark score x J R N B)) :
    Γ ⊢[PRAAx] le (succ N*succ B) (scoreMass score x N + succ B*badCount J R N) := by
  let T := succ N
  let K := succ B
  let y := badData J R N
  let z := pairT x (pairT K y)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh T) :: Γ.map Fm.shift
  have scale : Γ ⊢[PRAAx] ap2 (sumF weightedBadBody) T (pairT K y) ≐ K*badCount J R N := by
    refine sum_scale_bounded weightedBadBody badBody T K y (pairT K y) (.allI (.impI ?_))
    rw [shift_pairT]
    exact weighted_at (Γ := Δ) (sh K) (sh y) i
  have pointwise : Γ ⊢[PRAAx] le (T*K) (ap2 (sumF (PairedSum.mixB score weightedBadBody)) T z) := by
    refine uniform_bound_le_sum (PairedSum.mixB score weightedBadBody) (.allI (.impI ?_))
    have now : Δ ⊢[PRAAx] lt (sh N) (findMark score (sh x) (sh J) (sh R) (sh N) (sh B)) := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_lt, subst_findMark] using fail.shift.wk
    have hi : Δ ⊢[PRAAx] lt i (succ (sh N)) := by
      rw [← show sh T = succ (sh N) by simp only [T, sh, Syn.shift, PTm.subst_succ]]
      exact Prf.hyp0
    have lower := pointwise_at_failure score (sh x) (sh J) (sh R) (sh N) (sh B) i hi now
    have ky : sh (pairT K y) = pairT (succ (sh B)) (badData (sh J) (sh R) (sh N)) := by
      simp only [K, y, sh, Syn.shift, subst_pairT, subst_badData, PTm.subst_succ]
    have mixed := (PairedSum.mix_at (Γ := Δ) score weightedBadBody i (sh x) (sh (pairT K y))).eqTrans
      (congrAdd (.eqRefl _) (by rw [ky]; exact weighted_at _ _ _))
    have bound := le_congr (.eqRefl _) mixed.eqSymm lower
    simpa only [Δ, i, z, K, sh, Syn.shift, subst_pairT, PTm.subst_succ] using bound
  exact le_congr (.eqRefl _) ((PairedSum.sum_mix score weightedBadBody T x (pairT K y)).eqTrans
    (congrAdd (.eqRefl _) scale)) pointwise

private theorem score_mass_contradiction (N B S A : PTm n)
    (hLower : Γ ⊢[PRAAx] le (succ N*succ B) (S+succ B*A))
    (hScore : Γ ⊢[PRAAx] le (num 64*S) (num 63*succ N*B))
    (hBad : Γ ⊢[PRAAx] le (num 64*A) N) : Γ ⊢[PRAAx] .bot := by
  let T := succ N
  let K := succ B
  let L := num 63*T
  have hScaled : Γ ⊢[PRAAx] le (L*K+K*T) (num 64*S+K*(num 64*A)) :=
    le_congr (by dsimp only [L, T, K]; ipra_ring) (by dsimp only [K]; ipra_ring)
      (mul_le_mul_left (num 64) hLower)
  have hAtMost := add_le_add₂ hScore (mul_le_mul_left K (le_trans hBad (le_succ_self N)))
  have canceled := le_of_add_le_add_right (le_trans hScaled hAtMost)
  have hPos : Γ ⊢[PRAAx] le one L :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 62)) (Common.one_le_succ N)
  exact le_lt_absurd _ canceled (Order.mul_lt_mul_left hPos (le_refl K))

/-- A score mass bounded by sixty-three sixty-fourths of the budget times
the number of marks guarantees an original safe mark within budget. -/
theorem find_mark_of_score_mass (score : PTm 2) (x J R y h B : PTm n)
    (hScore : Γ ⊢[PRAAx] le (num 64*scoreMass score x (reportLeftDivisions R J y h))
      (num 63*succ (reportLeftDivisions R J y h)*B)) :
    let N := reportLeftDivisions R J y h
    let a := findMark score x J R N B
    Γ ⊢[PRAAx] le a N ⋏ (realGuard R J (leftNumerator N (reportHeightDivisions R) a)
      (meshDenominator N (reportHeightDivisions R)) one (safetyDenominator R) ⋏ le (inst2 score a x) B) := by
  intro N a
  have ha : Γ ⊢[PRAAx] le a N := by
    refine .orE (lt_or_le N a) (.botE _ ?_) Prf.hyp0
    exact score_mass_contradiction N B _ _ (failure_mass score x J R N B Prf.hyp0) hScore.wk
      (report_bad_count_scaled J R y h).wk
  have spec := Search.search_spec (Γ := Γ) (f := scanBody score) (succ N) a (scanData x (badData J R N) B)
  have hz := (scan_at score x (badData J R N) B a).eqSymm.eqTrans
    (.impE spec.andE₂.andE₁ (Order.lt_succ_of_le ha))
  exact .andI ha (.andI (guard_of_bad_bit_zero J R N (reportHeightDivisions R) a (Common.add_eq_zero_left hz))
    (Common.add_eq_zero_right hz))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftMarkAggregate
