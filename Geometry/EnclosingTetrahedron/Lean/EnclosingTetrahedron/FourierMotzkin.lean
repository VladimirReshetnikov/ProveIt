import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-!
# Support functions, Fourier–Motzkin elimination, and H-polytopes

This module provides:
* Support functions `supportFun K u` and their basic properties (attainment, subadditivity,
  positive homogeneity, translation, and Hahn–Banach inclusion).
* 1-variable and `k`-variable Fourier–Motzkin elimination (`fourierMotzkin_elim`,
  `fourierMotzkin_elim_fin`).
* H-polytopes (`IsHPolytope`, `HasHRep`) closed under Minkowski sum, positive scaling,
  translation, and negation.
* Outer approximation of any compact convex body in `ℝ³` by a decreasing sequence of H-polytopes
  (`exists_decreasing_hPolytopes_approx`).
-/

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace Pointwise

namespace EnclosingTetrahedron

/-- `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable section

/-! ### Support functions -/

/-- Support function `h_K(u) = sup_{x ∈ K} ⟪u, x⟫`. -/
def supportFun {d : ℕ} (K : Set (Rd d)) (u : Rd d) : ℝ :=
  sSup ((fun x : Rd d => ⟪u, x⟫) '' K)

theorem exists_mem_inner_eq_supportFun {d : ℕ} {K : Set (Rd d)}
    (hcomp : IsCompact K) (hne : K.Nonempty) (u : Rd d) :
    ∃ x ∈ K, ⟪u, x⟫ = supportFun K u := by
  have hcont : ContinuousOn (fun x : Rd d => ⟪u, x⟫) K :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨x, hxK, hxMax⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨x, hxK, le_antisymm ?_ ?_⟩
  · exact le_csSup (hcomp.image_of_continuousOn hcont).bddAbove ⟨x, hxK, rfl⟩
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hyK, rfl⟩
    exact hxMax hyK

theorem inner_le_supportFun {d : ℕ} {K : Set (Rd d)}
    (hcomp : IsCompact K) {x : Rd d} (hx : x ∈ K) (u : Rd d) :
    ⟪u, x⟫ ≤ supportFun K u := by
  have hcont : ContinuousOn (fun y : Rd d => ⟪u, y⟫) K :=
    (continuous_const.inner continuous_id).continuousOn
  exact le_csSup (hcomp.image_of_continuousOn hcont).bddAbove ⟨x, hx, rfl⟩

theorem supportFun_le_iff {d : ℕ} {K : Set (Rd d)}
    (hcomp : IsCompact K) (hne : K.Nonempty) (u : Rd d) (c : ℝ) :
    supportFun K u ≤ c ↔ ∀ x ∈ K, ⟪u, x⟫ ≤ c := by
  constructor
  · intro h x hx
    exact (inner_le_supportFun hcomp hx u).trans h
  · intro h
    obtain ⟨x, hxK, hxEq⟩ := exists_mem_inner_eq_supportFun hcomp hne u
    rw [← hxEq]
    exact h x hxK

theorem supportFun_mono {d : ℕ} {A B : Set (Rd d)}
    (hB : IsCompact B) (hAne : A.Nonempty) (hsub : A ⊆ B) (u : Rd d) :
    supportFun A u ≤ supportFun B u := by
  have hcont : ContinuousOn (fun y : Rd d => ⟪u, y⟫) B :=
    (continuous_const.inner continuous_id).continuousOn
  exact csSup_le_csSup (hB.image_of_continuousOn hcont).bddAbove (hAne.image _)
    (image_mono hsub)

theorem supportFun_add {d : ℕ} {A B : Set (Rd d)}
    (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty) (u : Rd d) :
    supportFun (A + B) u = supportFun A u + supportFun B u := by
  have hAB : IsCompact (A + B) := hA.add hB
  have hABne : (A + B).Nonempty := hAne.add hBne
  obtain ⟨a, haA, haEq⟩ := exists_mem_inner_eq_supportFun hA hAne u
  obtain ⟨b, hbB, hbEq⟩ := exists_mem_inner_eq_supportFun hB hBne u
  refine le_antisymm ?_ ?_
  · rw [supportFun_le_iff hAB hABne]
    rintro _ ⟨x, hxA, y, hyB, rfl⟩
    rw [inner_add_right]
    exact add_le_add (inner_le_supportFun hA hxA u) (inner_le_supportFun hB hyB u)
  · rw [← haEq, ← hbEq, ← inner_add_right]
    exact inner_le_supportFun hAB (Set.add_mem_add haA hbB) u

theorem supportFun_smul {d : ℕ} {A : Set (Rd d)}
    (hA : IsCompact A) (hAne : A.Nonempty) {c : ℝ} (hc : 0 ≤ c) (u : Rd d) :
    supportFun (c • A) u = c * supportFun A u := by
  have hcA : IsCompact (c • A) := hA.image (continuous_const_smul c)
  have hcAne : (c • A).Nonempty := hAne.smul_set
  obtain ⟨a, haA, haEq⟩ := exists_mem_inner_eq_supportFun hA hAne u
  refine le_antisymm ?_ ?_
  · rw [supportFun_le_iff hcA hcAne]
    rintro _ ⟨x, hxA, rfl⟩
    rw [inner_smul_right]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFun hA hxA u) hc
  · rw [← haEq, ← inner_smul_right]
    exact inner_le_supportFun hcA (Set.smul_mem_smul_set haA) u

theorem supportFun_vadd {d : ℕ} {A : Set (Rd d)}
    (hA : IsCompact A) (hAne : A.Nonempty) (t : Rd d) (u : Rd d) :
    supportFun (t +ᵥ A) u = ⟪u, t⟫ + supportFun A u := by
  have htA : IsCompact (t +ᵥ A) := hA.image (continuous_const_vadd t)
  have htAne : (t +ᵥ A).Nonempty := hAne.vadd_set
  obtain ⟨a, haA, haEq⟩ := exists_mem_inner_eq_supportFun hA hAne u
  refine le_antisymm ?_ ?_
  · rw [supportFun_le_iff htA htAne]
    rintro _ ⟨x, hxA, rfl⟩
    change ⟪u, t + x⟫ ≤ ⟪u, t⟫ + supportFun A u
    rw [inner_add_right]
    exact add_le_add_right (inner_le_supportFun hA hxA u) _
  · rw [← haEq, ← inner_add_right]
    exact inner_le_supportFun htA (Set.vadd_mem_vadd_set haA) u

theorem supportFun_neg {d : ℕ} {A : Set (Rd d)}
    (hA : IsCompact A) (hAne : A.Nonempty) (u : Rd d) :
    supportFun (-A) u = supportFun A (-u) := by
  have hnA : IsCompact (-A) := hA.neg
  have hnAne : (-A).Nonempty := hAne.neg
  obtain ⟨a, haA, haEq⟩ := exists_mem_inner_eq_supportFun hA hAne (-u)
  refine le_antisymm ?_ ?_
  · rw [supportFun_le_iff hnA hnAne]
    rintro x hx
    have hnx : -x ∈ A := Set.mem_neg.mp hx
    have hle := inner_le_supportFun hA hnx (-u)
    simpa [inner_neg_left, inner_neg_right] using hle
  · rw [← haEq]
    have hmem : -a ∈ -A := Set.neg_mem_neg.mpr haA
    have hle := inner_le_supportFun hnA hmem u
    simpa [inner_neg_left, inner_neg_right] using hle

theorem supportFun_smul_dir {d : ℕ} {A : Set (Rd d)}
    (hA : IsCompact A) (hAne : A.Nonempty) {c : ℝ} (hc : 0 ≤ c) (u : Rd d) :
    supportFun A (c • u) = c * supportFun A u := by
  obtain ⟨a, haA, haEq⟩ := exists_mem_inner_eq_supportFun hA hAne u
  refine le_antisymm ?_ ?_
  · rw [supportFun_le_iff hA hAne]
    intro x hx
    rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFun hA hx u) hc
  · have hsmul : c * ⟪u, a⟫ = ⟪c • u, a⟫ := by rw [inner_smul_left, RCLike.conj_to_real]
    rw [← haEq, hsmul]
    exact inner_le_supportFun hA haA (c • u)

theorem supportFun_subadd_dir {d : ℕ} {A : Set (Rd d)}
    (hA : IsCompact A) (hAne : A.Nonempty) (u v : Rd d) :
    supportFun A (u + v) ≤ supportFun A u + supportFun A v := by
  rw [supportFun_le_iff hA hAne]
  intro x hx
  rw [inner_add_left]
  exact add_le_add (inner_le_supportFun hA hx u) (inner_le_supportFun hA hx v)

theorem subset_of_supportFun_le {d : ℕ} {A B : Set (Rd d)}
    (hA : IsCompact A) (hBcomp : IsCompact B) (hBne : B.Nonempty) (hBconv : Convex ℝ B)
    (hle : ∀ u : Rd d, supportFun A u ≤ supportFun B u) :
    A ⊆ B := by
  intro x hxA
  by_contra hxB
  obtain ⟨f, s, hfx, hfB⟩ := geometric_hahn_banach_point_closed hBconv hBcomp.isClosed hxB
  let u : Rd d := -((InnerProductSpace.toDual ℝ (Rd d)).symm f)
  have hfu : ∀ y : Rd d, ⟪u, y⟫ = -f y := fun y => by
    simp [u, inner_neg_left]
  have hBs : supportFun B u ≤ -s := by
    rw [supportFun_le_iff hBcomp hBne]
    intro y hy
    rw [hfu y]
    linarith [hfB y hy]
  have hAx : -s < supportFun A u := by
    have h1 : -s < ⟪u, x⟫ := by rw [hfu x]; linarith
    exact h1.trans_le (inner_le_supportFun hA hxA u)
  linarith [hle u]

/-! ### Fourier–Motzkin elimination -/

/-- One-variable Fourier–Motzkin elimination for a finite list of real linear inequalities. -/
theorem fourierMotzkin_elim {α : Type*} (L : List ((α → ℝ) × ℝ × ℝ)) (x : α) :
    (∃ t : ℝ, ∀ p ∈ L, p.1 x + p.2.1 * t ≤ p.2.2) ↔
      (∀ p ∈ L, p.2.1 = 0 → p.1 x ≤ p.2.2) ∧
      (∀ p ∈ L, p.2.1 < 0 → ∀ q ∈ L, 0 < q.2.1 →
        q.2.1 * p.1 x + (-p.2.1) * q.1 x ≤ q.2.1 * p.2.2 + (-p.2.1) * q.2.2) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun p hp h0 => ?_, fun p hp hneg q hq hpos => ?_⟩
    · have := ht p hp
      rw [h0, zero_mul, add_zero] at this
      exact this
    · have h1 := ht p hp
      have h2 := ht q hq
      nlinarith
  · classical
    rintro ⟨hzero, hpair⟩
    let Lneg : Finset _ := L.toFinset.filter (fun p => p.2.1 < 0)
    let Lpos : Finset _ := L.toFinset.filter (fun q => 0 < q.2.1)
    by_cases hneg_ne : Lneg.Nonempty
    · let t : ℝ := Lneg.sup' hneg_ne (fun p => (p.1 x - p.2.2) / (-p.2.1))
      refine ⟨t, fun r hr => ?_⟩
      rcases lt_trichotomy r.2.1 0 with hr_neg | hr_zero | hr_pos
      · have hr_mem : r ∈ Lneg := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr, hr_neg⟩
        have hle : (r.1 x - r.2.2) / (-r.2.1) ≤ t :=
          Finset.le_sup' (fun p => (p.1 x - p.2.2) / (-p.2.1)) hr_mem
        have hpos' : 0 < -r.2.1 := neg_pos.mpr hr_neg
        have := (div_le_iff₀ hpos').mp hle
        linarith
      · rw [hr_zero, zero_mul, add_zero]
        exact hzero r hr hr_zero
      · have hle : t ≤ (r.2.2 - r.1 x) / r.2.1 := by
          refine Finset.sup'_le _ _ fun p hp => ?_
          have hp' := Finset.mem_filter.mp hp
          have hp_neg : p.2.1 < 0 := hp'.2
          have hp_pos : 0 < -p.2.1 := neg_pos.mpr hp_neg
          rw [div_le_div_iff₀ hp_pos hr_pos]
          have h := hpair p (List.mem_toFinset.mp hp'.1) hp_neg r hr hr_pos
          linarith
        have := (le_div_iff₀ hr_pos).mp hle
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hneg_ne
      by_cases hpos_ne : Lpos.Nonempty
      · let t : ℝ := Lpos.inf' hpos_ne (fun q => (q.2.2 - q.1 x) / q.2.1)
        refine ⟨t, fun r hr => ?_⟩
        rcases lt_trichotomy r.2.1 0 with hr_neg | hr_zero | hr_pos
        · exfalso
          have : r ∈ Lneg := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr, hr_neg⟩
          rw [hneg_ne] at this
          exact Finset.notMem_empty _ this
        · rw [hr_zero, zero_mul, add_zero]
          exact hzero r hr hr_zero
        · have hr_mem : r ∈ Lpos := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr, hr_pos⟩
          have hle : t ≤ (r.2.2 - r.1 x) / r.2.1 :=
            Finset.inf'_le (fun q => (q.2.2 - q.1 x) / q.2.1) hr_mem
          have := (le_div_iff₀ hr_pos).mp hle
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hpos_ne
        refine ⟨0, fun r hr => ?_⟩
        rcases lt_trichotomy r.2.1 0 with hr_neg | hr_zero | hr_pos
        · exfalso
          have : r ∈ Lneg := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr, hr_neg⟩
          rw [hneg_ne] at this
          exact Finset.notMem_empty _ this
        · rw [hr_zero, mul_zero, add_zero]
          exact hzero r hr hr_zero
        · exfalso
          have : r ∈ Lpos := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr, hr_pos⟩
          rw [hpos_ne] at this
          exact Finset.notMem_empty _ this

/-- Eliminate `k` real scalar variables from a finite linear inequality system over `Rd d`. -/
theorem fourierMotzkin_elim_fin {d : ℕ} :
    ∀ (k : ℕ) (L : List (Rd d × (Fin k → ℝ) × ℝ)),
      ∃ L' : List (Rd d × ℝ),
        ∀ x : Rd d,
          (∃ y : Fin k → ℝ, ∀ p ∈ L, ⟪p.1, x⟫ + ∑ j : Fin k, p.2.1 j * y j ≤ p.2.2) ↔
            ∀ q ∈ L', ⟪q.1, x⟫ ≤ q.2
  | 0, L => by
    refine ⟨L.map (fun p => (p.1, p.2.2)), fun x => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩
  | k + 1, L => by
    let L0 : List (Rd d × (Fin k → ℝ) × ℝ) :=
      (L.filter (fun p => decide (p.2.1 0 = 0))).map
        (fun p => (p.1, fun j => p.2.1 j.succ, p.2.2))
    let Lneg : List (Rd d × (Fin (k + 1) → ℝ) × ℝ) :=
      L.filter (fun p => decide (p.2.1 0 < 0))
    let Lpos : List (Rd d × (Fin (k + 1) → ℝ) × ℝ) :=
      L.filter (fun q => decide (0 < q.2.1 0))
    let Lpair : List (Rd d × (Fin k → ℝ) × ℝ) :=
      Lneg.flatMap fun p => Lpos.map fun q =>
        (q.2.1 0 • p.1 + (-p.2.1 0) • q.1,
         fun j => q.2.1 0 * p.2.1 j.succ + (-p.2.1 0) * q.2.1 j.succ,
         q.2.1 0 * p.2.2 + (-p.2.1 0) * q.2.2)
    obtain ⟨L', hL'⟩ := fourierMotzkin_elim_fin k (L0 ++ Lpair)
    refine ⟨L', fun x => ?_⟩
    rw [← hL' x]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨fun j => y j.succ, fun r hr => ?_⟩
      have hstep : ∃ t : ℝ, ∀ p ∈ L,
          (⟪p.1, x⟫ + ∑ j : Fin k, p.2.1 j.succ * y j.succ) + p.2.1 0 * t ≤ p.2.2 := by
        refine ⟨y 0, fun p hp => ?_⟩
        have := hy p hp
        rw [Fin.sum_univ_succ] at this
        linarith
      have hfm := (fourierMotzkin_elim (L.map fun p =>
        (fun _ : Unit => ⟪p.1, x⟫ + ∑ j : Fin k, p.2.1 j.succ * y j.succ, p.2.1 0, p.2.2)) ()).mp
        (by
          obtain ⟨t, ht⟩ := hstep
          refine ⟨t, fun q hq => ?_⟩
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          exact ht p hp)
      rcases List.mem_append.mp hr with hr0 | hrp
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr0
        have hp' := List.mem_filter.mp hp
        have hp0 : p.2.1 0 = 0 := of_decide_eq_true hp'.2
        exact hfm.1 _ (List.mem_map.mpr ⟨p, hp'.1, rfl⟩) hp0
      · obtain ⟨p, hp, hqmem⟩ := List.mem_flatMap.mp hrp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hqmem
        have hp' := List.mem_filter.mp hp
        have hq' := List.mem_filter.mp hq
        have h1 := hfm.2 _ (List.mem_map.mpr ⟨p, hp'.1, rfl⟩) (of_decide_eq_true hp'.2)
          _ (List.mem_map.mpr ⟨q, hq'.1, rfl⟩) (of_decide_eq_true hq'.2)
        simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
        have hsum :
            ∑ j : Fin k, (q.2.1 0 * p.2.1 j.succ + -p.2.1 0 * q.2.1 j.succ) * y j.succ =
              q.2.1 0 * (∑ j : Fin k, p.2.1 j.succ * y j.succ) +
              (-p.2.1 0) * (∑ j : Fin k, q.2.1 j.succ * y j.succ) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum]
        linarith
    · rintro ⟨y', hy'⟩
      have hfm : ∃ t : ℝ, ∀ p ∈ L.map (fun p =>
          (fun _ : Unit => ⟪p.1, x⟫ + ∑ j : Fin k, p.2.1 j.succ * y' j, p.2.1 0, p.2.2)),
          p.1 () + p.2.1 * t ≤ p.2.2 := by
        rw [fourierMotzkin_elim]
        refine ⟨?_, ?_⟩
        · intro r hr hr0
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
          have hmem : (p.1, fun j => p.2.1 j.succ, p.2.2) ∈ L0 ++ Lpair :=
            List.mem_append_left _ (List.mem_map.mpr
              ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hr0⟩, rfl⟩)
          exact hy' _ hmem
        · intro r hr hr_neg s hs hs_pos
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
          have hp_mem : p ∈ Lneg := List.mem_filter.mpr ⟨hp, decide_eq_true hr_neg⟩
          have hq_mem : q ∈ Lpos := List.mem_filter.mpr ⟨hq, decide_eq_true hs_pos⟩
          have hmem :
              (q.2.1 0 • p.1 + (-p.2.1 0) • q.1,
               fun j => q.2.1 0 * p.2.1 j.succ + (-p.2.1 0) * q.2.1 j.succ,
               q.2.1 0 * p.2.2 + (-p.2.1 0) * q.2.2) ∈ L0 ++ Lpair :=
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp_mem,
              List.mem_map.mpr ⟨q, hq_mem, rfl⟩⟩)
          have h := hy' _ hmem
          simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at h
          have hsum :
              ∑ j : Fin k, (q.2.1 0 * p.2.1 j.succ + -p.2.1 0 * q.2.1 j.succ) * y' j =
                q.2.1 0 * (∑ j : Fin k, p.2.1 j.succ * y' j) +
                (-p.2.1 0) * (∑ j : Fin k, q.2.1 j.succ * y' j) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hsum] at h
          linarith
      obtain ⟨t, ht⟩ := hfm
      refine ⟨Fin.cons t y', fun p hp => ?_⟩
      have := ht _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      linarith

/-! ### H-polytopes -/

/-- `A` is an H-polytope defined by the finite set `U` of unit outward normals. -/
def IsHPolytope {d : ℕ} (U : Finset (Rd d)) (A : Set (Rd d)) : Prop :=
  A.Nonempty ∧ Bornology.IsBounded A ∧ (∀ u ∈ U, ‖u‖ = 1) ∧
    A = { x : Rd d | ∀ u ∈ U, ⟪u, x⟫ ≤ supportFun A u }

/-- `A` admits a finite half-space representation (is an H-polytope). -/
def HasHRep {d : ℕ} (A : Set (Rd d)) : Prop :=
  ∃ U : Finset (Rd d), IsHPolytope U A

theorem IsHPolytope.isClosed {d : ℕ} {U : Finset (Rd d)} {A : Set (Rd d)}
    (h : IsHPolytope U A) : IsClosed A := by
  rw [h.2.2.2]
  have heq : { x : Rd d | ∀ u ∈ U, ⟪u, x⟫ ≤ supportFun A u } =
      ⋂ u ∈ (U : Set (Rd d)), { x : Rd d | ⟪u, x⟫ ≤ supportFun A u } := by
    ext x; simp
  rw [heq]
  exact isClosed_biInter fun u _ =>
    isClosed_le (continuous_const.inner continuous_id) continuous_const

theorem IsHPolytope.isCompact {d : ℕ} {U : Finset (Rd d)} {A : Set (Rd d)}
    (h : IsHPolytope U A) : IsCompact A :=
  Metric.isCompact_of_isClosed_isBounded h.isClosed h.2.1

theorem IsHPolytope.convex {d : ℕ} {U : Finset (Rd d)} {A : Set (Rd d)}
    (h : IsHPolytope U A) : Convex ℝ A := by
  rw [h.2.2.2]
  intro x hx y hy a b ha hb hab u hu
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hx' := hx u hu
  have hy' := hy u hu
  calc a * ⟪u, x⟫ + b * ⟪u, y⟫
      ≤ a * supportFun A u + b * supportFun A u :=
        add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
    _ = (a + b) * supportFun A u := by ring
    _ = supportFun A u := by rw [hab, one_mul]

theorem hasHRep_of_list {d : ℕ} {A : Set (Rd d)}
    (hne : A.Nonempty) (hbdd : Bornology.IsBounded A) (L : List (Rd d × ℝ))
    (heq : A = { x : Rd d | ∀ p ∈ L, ⟪p.1, x⟫ ≤ p.2 }) :
    HasHRep A := by
  classical
  have hclosed : IsClosed A := by
    rw [heq]
    have hset : { x : Rd d | ∀ p ∈ L, ⟪p.1, x⟫ ≤ p.2 } =
        ⋂ p ∈ L.toFinset, { x : Rd d | ⟪p.1, x⟫ ≤ p.2 } := by
      ext x; simp
    rw [hset]
    exact isClosed_biInter fun p _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hcomp : IsCompact A := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  let Lnz := L.filter (fun p => decide (p.1 ≠ 0))
  let U : Finset (Rd d) := (Lnz.map (fun p => ‖p.1‖⁻¹ • p.1)).toFinset
  refine ⟨U, hne, hbdd, ?_, ?_⟩
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    have hpne : p.1 ≠ 0 := of_decide_eq_true (List.mem_filter.mp hp).2
    have hpos : 0 < ‖p.1‖ := norm_pos_iff.mpr hpne
    simp [norm_smul, inv_mul_cancel₀ hpos.ne']
  · ext x
    constructor
    · intro hx u _
      exact inner_le_supportFun hcomp hx u
    · intro hx
      rw [heq]
      intro p hp
      by_cases hp0 : p.1 = 0
      · obtain ⟨x₀, hx₀⟩ := hne
        rw [heq] at hx₀
        have := hx₀ p hp
        simpa [hp0] using this
      · have hpos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
        let u : Rd d := ‖p.1‖⁻¹ • p.1
        have hu_mem : u ∈ U :=
          List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true hp0⟩, rfl⟩)
        have hsup_le : supportFun A u ≤ p.2 / ‖p.1‖ := by
          rw [supportFun_le_iff hcomp hne]
          intro y hy
          rw [heq] at hy
          have hpy := hy p hp
          simp only [u, inner_smul_left, RCLike.conj_to_real]
          rw [inv_mul_eq_div]
          exact div_le_div_of_nonneg_right hpy hpos.le
        have hxu : ⟪u, x⟫ ≤ p.2 / ‖p.1‖ := (hx u hu_mem).trans hsup_le
        simp only [u, inner_smul_left, RCLike.conj_to_real, inv_mul_eq_div] at hxu
        exact (div_le_div_iff_of_pos_right hpos).mp hxu

theorem HasHRep.add {d : ℕ} {A B : Set (Rd d)} (hA : HasHRep A) (hB : HasHRep B) :
    HasHRep (A + B) := by
  obtain ⟨UA, hUA⟩ := hA
  obtain ⟨UB, hUB⟩ := hB
  let LA : List (Rd d × (Fin d → ℝ) × ℝ) :=
    UA.toList.map fun u => (0, fun j => u j, supportFun A u)
  let LB : List (Rd d × (Fin d → ℝ) × ℝ) :=
    UB.toList.map fun v => (v, fun j => -v j, supportFun B v)
  obtain ⟨L', hL'⟩ := fourierMotzkin_elim_fin d (LA ++ LB)
  refine hasHRep_of_list (hUA.1.add hUB.1) (hUA.isCompact.add hUB.isCompact).isBounded L' ?_
  ext x
  change x ∈ A + B ↔ ∀ q ∈ L', ⟪q.1, x⟫ ≤ q.2
  rw [← hL' x]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨fun j => a j, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hpA | hpB
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hpA
      have hu' : u ∈ UA := Finset.mem_toList.mp hu
      have hle : ⟪u, a⟫ ≤ supportFun A u := (hUA.2.2.2 ▸ ha) u hu'
      simp only [inner_zero_left, zero_add]
      have hinner : ⟪u, a⟫ = ∑ j : Fin d, u j * a j := by
        simp [PiLp.inner_apply, mul_comm]
      linarith
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hpB
      have hv' : v ∈ UB := Finset.mem_toList.mp hv
      have hle : ⟪v, b⟫ ≤ supportFun B v := (hUB.2.2.2 ▸ hb) v hv'
      have hinner : ⟪v, a + b⟫ + ∑ j : Fin d, (-v j) * a j = ⟪v, b⟫ := by
        rw [inner_add_right]
        have ha_in : ⟪v, a⟫ = ∑ j : Fin d, v j * a j := by
          simp [PiLp.inner_apply, mul_comm]
        have hneg : ∑ j : Fin d, (-v j) * a j = -(∑ j : Fin d, v j * a j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      linarith
  · rintro ⟨y, hy⟩
    let a : Rd d := WithLp.toLp 2 y
    let b : Rd d := x - a
    refine ⟨a, ?_, b, ?_, add_sub_cancel a x⟩
    · rw [hUA.2.2.2]
      intro u hu
      have hmem : (0, fun j => u j, supportFun A u) ∈ LA ++ LB :=
        List.mem_append_left _ (List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩)
      have h := hy _ hmem
      simp only [inner_zero_left, zero_add] at h
      have hinner : ⟪u, a⟫ = ∑ j : Fin d, u j * y j := by
        simp [a, PiLp.inner_apply, mul_comm]
      linarith
    · rw [hUB.2.2.2]
      intro v hv
      have hmem : (v, fun j => -v j, supportFun B v) ∈ LA ++ LB :=
        List.mem_append_right _ (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩)
      have h := hy _ hmem
      have hinner : ⟪v, b⟫ = ⟪v, x⟫ + ∑ j : Fin d, (-v j) * y j := by
        simp only [b, inner_sub_right]
        have ha_in : ⟪v, a⟫ = ∑ j : Fin d, v j * y j := by
          simp [a, PiLp.inner_apply, mul_comm]
        have hneg : ∑ j : Fin d, (-v j) * y j = -(∑ j : Fin d, v j * y j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      linarith

theorem IsHPolytope.smul {d : ℕ} {U : Finset (Rd d)} {A : Set (Rd d)}
    (hA : IsHPolytope U A) {c : ℝ} (hc : 0 < c) :
    IsHPolytope U (c • A) := by
  refine ⟨hA.1.smul_set, (hA.isCompact.image (continuous_const_smul c)).isBounded, hA.2.2.1, ?_⟩
  ext x
  constructor
  · intro hx u _
    exact inner_le_supportFun (hA.isCompact.image (continuous_const_smul c)) hx u
  · intro hx
    refine ⟨c⁻¹ • x, ?_, smul_inv_smul₀ hc.ne' x⟩
    rw [hA.2.2.2]
    intro u hu
    have h1 := hx u hu
    rw [supportFun_smul hA.isCompact hA.1 hc.le] at h1
    rw [inner_smul_right]
    exact (inv_mul_le_iff₀ hc).mpr h1

theorem HasHRep.smul {d : ℕ} {A : Set (Rd d)} (hA : HasHRep A) {c : ℝ} (hc : 0 < c) :
    HasHRep (c • A) :=
  let ⟨U, hU⟩ := hA; ⟨U, hU.smul hc⟩

theorem IsHPolytope.vadd {d : ℕ} {U : Finset (Rd d)} {A : Set (Rd d)}
    (hA : IsHPolytope U A) (t : Rd d) :
    IsHPolytope U (t +ᵥ A) := by
  refine ⟨hA.1.vadd_set, (hA.isCompact.image (continuous_const_vadd t)).isBounded, hA.2.2.1, ?_⟩
  ext x
  constructor
  · intro hx u _
    exact inner_le_supportFun (hA.isCompact.image (continuous_const_vadd t)) hx u
  · intro hx
    refine ⟨x - t, ?_, by change t + (x - t) = x; abel⟩
    rw [hA.2.2.2]
    intro u hu
    have h1 := hx u hu
    rw [supportFun_vadd hA.isCompact hA.1] at h1
    rw [inner_sub_right]
    linarith

theorem HasHRep.vadd {d : ℕ} {A : Set (Rd d)} (hA : HasHRep A) (t : Rd d) :
    HasHRep (t +ᵥ A) :=
  let ⟨U, hU⟩ := hA; ⟨U, hU.vadd t⟩

theorem IsHPolytope.neg {d : ℕ} {U : Finset (Rd d)} {A : Set (Rd d)}
    (hA : IsHPolytope U A) :
    IsHPolytope (U.image Neg.neg) (-A) := by
  classical
  refine ⟨hA.1.neg, hA.isCompact.neg.isBounded, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    simp [hA.2.2.1 v hv]
  · ext x
    constructor
    · intro hx u _
      exact inner_le_supportFun hA.isCompact.neg hx u
    · intro hx
      change -x ∈ A
      rw [hA.2.2.2]
      intro v hv
      have h1 := hx (-v) (Finset.mem_image_of_mem _ hv)
      rw [supportFun_neg hA.isCompact hA.1, neg_neg, inner_neg_left] at h1
      simpa [inner_neg_right] using h1

theorem HasHRep.neg {d : ℕ} {A : Set (Rd d)} (hA : HasHRep A) : HasHRep (-A) :=
  let ⟨U, hU⟩ := hA; ⟨U.image Neg.neg, hU.neg⟩

/-! ### Outer H-polytope approximation of compact convex bodies in `ℝ³` -/

private def coordUnitSet : Finset (Rd 3) :=
  { !₂[(1 : ℝ), 0, 0], !₂[(-1 : ℝ), 0, 0],
    !₂[(0 : ℝ), 1, 0], !₂[(0 : ℝ), -1, 0],
    !₂[(0 : ℝ), 0, 1], !₂[(0 : ℝ), 0, -1] }

private theorem coordUnitSet_norm {u : Rd 3} (hu : u ∈ coordUnitSet) : ‖u‖ = 1 := by
  simp only [coordUnitSet, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- Every compact convex nonempty set `K ⊆ ℝ³` is the intersection of a decreasing sequence of
H-polytopes `Q n`, with `volume (Q n) → volume K` and `supportFun (Q n) u → supportFun K u`. -/
theorem exists_decreasing_hPolytopes_approx {K : Set (Rd 3)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty) :
    ∃ (U : ℕ → Finset (Rd 3)) (Q : ℕ → Set (Rd 3)),
      (∀ n, IsHPolytope (U n) (Q n)) ∧
      (∀ n, K ⊆ Q n) ∧
      (∀ n, Q (n + 1) ⊆ Q n) ∧
      (⋂ n, Q n) = K ∧
      Tendsto (fun n => (volume (Q n)).toReal) atTop (𝓝 (volume K).toReal) ∧
      (∀ u : Rd 3, Tendsto (fun n => supportFun (Q n) u) atTop (𝓝 (supportFun K u))) := by
  classical
  have hnet : ∀ n : ℕ, ∃ F : Finset (Rd 3),
      (∀ u ∈ F, ‖u‖ = 1) ∧
      ∀ v : Rd 3, ‖v‖ = 1 → ∃ u ∈ F, dist v u < 1 / ((n : ℝ) + 1) := by
    intro n
    have hsph : IsCompact (Metric.sphere (0 : Rd 3) 1) := isCompact_sphere 0 1
    have hrad : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t, ht_mem, ht_cov⟩ :=
      hsph.elim_nhds_subcover (fun v => Metric.ball v (1 / ((n : ℝ) + 1)))
        (fun v _ => Metric.ball_mem_nhds v hrad)
    refine ⟨t, fun u hu => ?_, fun v hv => ?_⟩
    · simpa [Metric.mem_sphere] using ht_mem u hu
    · have hv_mem : v ∈ Metric.sphere (0 : Rd 3) 1 := by simpa [Metric.mem_sphere] using hv
      obtain ⟨u, hu_t, hvu⟩ := Set.mem_iUnion₂.mp (ht_cov hv_mem)
      exact ⟨u, hu_t, Metric.mem_ball.mp hvu⟩
  choose F hF_norm hF_cov using hnet
  let U : ℕ → Finset (Rd 3) := fun n =>
    coordUnitSet ∪ (Finset.range (n + 1)).biUnion F
  let Q : ℕ → Set (Rd 3) := fun n => { x : Rd 3 | ∀ u ∈ U n, ⟪u, x⟫ ≤ supportFun K u }
  have hU_norm : ∀ n, ∀ u ∈ U n, ‖u‖ = 1 := by
    intro n u hu
    rcases Finset.mem_union.mp hu with hc | hf
    · exact coordUnitSet_norm hc
    · obtain ⟨k, _, huk⟩ := Finset.mem_biUnion.mp hf
      exact hF_norm k u huk
  have hK_sub : ∀ n, K ⊆ Q n := fun n x hx u _ => inner_le_supportFun hcomp hx u
  have hQ_anti : ∀ n, Q (n + 1) ⊆ Q n := by
    intro n x hx u hu
    refine hx u ?_
    rcases Finset.mem_union.mp hu with hc | hf
    · exact Finset.mem_union_left _ hc
    · obtain ⟨k, hk, huk⟩ := Finset.mem_biUnion.mp hf
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), huk⟩)
  have hQ_bdd : ∀ n, Bornology.IsBounded (Q n) := by
    intro n
    let M : ℝ :=
      max (max (max |supportFun K !₂[1, 0, 0]| |supportFun K !₂[-1, 0, 0]|)
               (max |supportFun K !₂[0, 1, 0]| |supportFun K !₂[0, -1, 0]|))
          (max |supportFun K !₂[0, 0, 1]| |supportFun K !₂[0, 0, -1]|)
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt 3 * M, fun x hx => ?_⟩
    rw [mem_closedBall_zero_iff]
    have hM0 : 0 ≤ M := by
      have : 0 ≤ |supportFun K !₂[0, 0, -1]| := abs_nonneg _
      exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
    have hx0 : |x 0| ≤ M := by
      have hp := hx !₂[1, 0, 0] (Finset.mem_union_left _ (by simp [coordUnitSet]))
      have hn := hx !₂[-1, 0, 0] (Finset.mem_union_left _ (by simp [coordUnitSet]))
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hp hn
      rw [abs_le]
      have h1 : supportFun K !₂[1, 0, 0] ≤ M :=
        (le_abs_self _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
      have h2 : supportFun K !₂[-1, 0, 0] ≤ M :=
        (le_abs_self _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
      constructor <;> linarith
    have hx1 : |x 1| ≤ M := by
      have hp := hx !₂[0, 1, 0] (Finset.mem_union_left _ (by simp [coordUnitSet]))
      have hn := hx !₂[0, -1, 0] (Finset.mem_union_left _ (by simp [coordUnitSet]))
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hp hn
      rw [abs_le]
      have h1 : supportFun K !₂[0, 1, 0] ≤ M :=
        (le_abs_self _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      have h2 : supportFun K !₂[0, -1, 0] ≤ M :=
        (le_abs_self _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      constructor <;> linarith
    have hx2 : |x 2| ≤ M := by
      have hp := hx !₂[0, 0, 1] (Finset.mem_union_left _ (by simp [coordUnitSet]))
      have hn := hx !₂[0, 0, -1] (Finset.mem_union_left _ (by simp [coordUnitSet]))
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hp hn
      rw [abs_le]
      have h1 : supportFun K !₂[0, 0, 1] ≤ M :=
        (le_abs_self _).trans ((le_max_left _ _).trans (le_max_right _ _))
      have h2 : supportFun K !₂[0, 0, -1] ≤ M :=
        (le_abs_self _).trans ((le_max_right _ _).trans (le_max_right _ _))
      constructor <;> linarith
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * M) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by norm_num)]
      have s0 : x 0 ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hx0]
      have s1 : x 1 ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hx1]
      have s2 : x 2 ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hx2]
      linarith
    nlinarith [norm_nonneg x, mul_nonneg (Real.sqrt_nonneg 3) hM0]
  have hQ_poly : ∀ n, IsHPolytope (U n) (Q n) := by
    intro n
    have hQ_closed : IsClosed (Q n) := by
      have heq : Q n = ⋂ u ∈ (U n : Set (Rd 3)), { x : Rd 3 | ⟪u, x⟫ ≤ supportFun K u } := by
        ext x; simp [Q]
      rw [heq]
      exact isClosed_biInter fun u _ =>
        isClosed_le (continuous_const.inner continuous_id) continuous_const
    have hQ_comp : IsCompact (Q n) := Metric.isCompact_of_isClosed_isBounded hQ_closed (hQ_bdd n)
    refine ⟨hne.mono (hK_sub n), hQ_bdd n, hU_norm n, ?_⟩
    ext x
    constructor
    · intro hx u _
      exact inner_le_supportFun hQ_comp hx u
    · intro hx u hu
      have hsup : supportFun (Q n) u ≤ supportFun K u := by
        rw [supportFun_le_iff hQ_comp (hne.mono (hK_sub n))]
        intro y hy
        exact hy u hu
      exact (hx u hu).trans hsup
  have hiInter : (⋂ n, Q n) = K := by
    refine subset_antisymm ?_ (subset_iInter hK_sub)
    intro x hx
    by_contra hxK
    obtain ⟨f, s, hfx, hfK⟩ := geometric_hahn_banach_point_closed hconv hcomp.isClosed hxK
    let u₀ : Rd 3 := -((InnerProductSpace.toDual ℝ (Rd 3)).symm f)
    have hfu : ∀ y : Rd 3, ⟪u₀, y⟫ = -f y := fun y => by
      simp [u₀, inner_neg_left]
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      obtain ⟨y₀, hy₀⟩ := hne
      have h1 := hfK y₀ hy₀
      have h2 : -f y₀ = 0 := by rw [← hfu y₀, h0, inner_zero_left]
      have h3 : -f x = 0 := by rw [← hfu x, h0, inner_zero_left]
      linarith
    have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
    let v : Rd 3 := ‖u₀‖⁻¹ • u₀
    have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hu₀_pos.ne']
    have hv_gap : supportFun K v < ⟪v, x⟫ := by
      have hs_le : supportFun K u₀ ≤ -s := by
        rw [supportFun_le_iff hcomp hne]
        intro y hy
        rw [hfu y]; linarith [hfK y hy]
      have hux : -s < ⟪u₀, x⟫ := by rw [hfu x]; linarith
      have hlt : supportFun K u₀ < ⟪u₀, x⟫ := hs_le.trans_lt hux
      rw [show supportFun K v = ‖u₀‖⁻¹ * supportFun K u₀ from
        supportFun_smul_dir hcomp hne (inv_nonneg.mpr hu₀_pos.le) u₀]
      simp only [v, inner_smul_left, RCLike.conj_to_real]
      exact mul_lt_mul_of_pos_left hlt (inv_pos.mpr hu₀_pos)
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : Rd 3)
    let C : ℝ := max R 0 + ‖x‖ + 1
    have hC_pos : 0 < C := by dsimp [C]; positivity
    let gap : ℝ := ⟪v, x⟫ - supportFun K v
    have hgap_pos : 0 < gap := sub_pos.mpr hv_gap
    obtain ⟨n, hn⟩ := exists_nat_gt (C / gap)
    obtain ⟨u, huF, hvu⟩ := hF_cov n v hv_norm
    have hvu_lt : ‖v - u‖ * C < gap := by
      rw [dist_eq_norm] at hvu
      have h1 : 1 / ((n : ℝ) + 1) < gap / C := by
        rw [div_lt_div_iff₀ (by positivity) hC_pos, one_mul]
        have : C / gap < (n : ℝ) + 1 := hn.trans (by linarith)
        linarith [(div_lt_iff₀ hgap_pos).mp this]
      have h2 : ‖v - u‖ < gap / C := hvu.trans h1
      exact (lt_div_iff₀ hC_pos).mp h2
    have hx_in : x ∈ Q n := Set.mem_iInter.mp hx n
    have hu_in : u ∈ U n := Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), huF⟩)
    have hxu : ⟪u, x⟫ ≤ supportFun K u := hx_in u hu_in
    obtain ⟨y, hyK, hyEq⟩ := exists_mem_inner_eq_supportFun hcomp hne u
    have hy_norm : ‖y‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hyK)).trans (le_max_left R 0)
    have hdiff : ⟪v, x⟫ - ⟪v, y⟫ ≤ ⟪v - u, x - y⟫ := by
      have : ⟪v, x⟫ - ⟪v, y⟫ = ⟪u, x⟫ - ⟪u, y⟫ + ⟪v - u, x - y⟫ := by
        simp only [inner_sub_left, inner_sub_right]; ring
      linarith [hxu, hyEq]
    have hcs : ⟪v - u, x - y⟫ ≤ ‖v - u‖ * ‖x - y‖ := real_inner_le_norm _ _
    have hxy : ‖x - y‖ ≤ C := by
      have : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      dsimp [C]; linarith
    have hvy : ⟪v, y⟫ ≤ supportFun K v := inner_le_supportFun hcomp hyK v
    have : gap ≤ ‖v - u‖ * C := by
      calc gap = ⟪v, x⟫ - supportFun K v := rfl
        _ ≤ ⟪v, x⟫ - ⟪v, y⟫ := by linarith
        _ ≤ ⟪v - u, x - y⟫ := hdiff
        _ ≤ ‖v - u‖ * ‖x - y‖ := hcs
        _ ≤ ‖v - u‖ * C := mul_le_mul_of_nonneg_left hxy (norm_nonneg _)
    linarith
  have hvol_lim : Tendsto (fun n => (volume (Q n)).toReal) atTop (𝓝 (volume K).toReal) := by
    have hent : Tendsto (fun n => volume (Q n)) atTop (𝓝 (volume (⋂ n, Q n))) :=
      tendsto_measure_iInter_atTop
        (fun n => (hQ_poly n).isClosed.measurableSet.nullMeasurableSet)
        (antitone_nat_of_succ_le hQ_anti)
        ⟨0, (hQ_poly 0).isCompact.measure_lt_top.ne⟩
    rw [hiInter] at hent
    exact (ENNReal.continuousAt_toReal hcomp.measure_lt_top.ne).tendsto.comp hent
  have hsup_lim : ∀ u : Rd 3, Tendsto (fun n => supportFun (Q n) u) atTop (𝓝 (supportFun K u)) := by
    intro u
    have hanti : Antitone (fun n => supportFun (Q n) u) :=
      antitone_nat_of_succ_le fun n =>
        supportFun_mono (hQ_poly n).isCompact (hne.mono (hK_sub (n + 1))) (hQ_anti n) u
    have hbdd : BddBelow (Set.range fun n => supportFun (Q n) u) :=
      ⟨supportFun K u, by rintro _ ⟨n, rfl⟩; exact supportFun_mono (hQ_poly n).isCompact hne (hK_sub n) u⟩
    have hlim_inf := tendsto_atTop_ciInf hanti hbdd
    suffices hEq : (⨅ n, supportFun (Q n) u) = supportFun K u by rwa [hEq] at hlim_inf
    refine le_antisymm ?_ (le_ciInf fun n => supportFun_mono (hQ_poly n).isCompact hne (hK_sub n) u)
    have hpick : ∀ n, ∃ x ∈ Q n, ⟪u, x⟫ = supportFun (Q n) u := fun n =>
      exists_mem_inner_eq_supportFun (hQ_poly n).isCompact (hne.mono (hK_sub n)) u
    choose x hxQ hxEq using hpick
    have hx0 : ∀ n, x n ∈ Q 0 := fun n => (antitone_nat_of_succ_le hQ_anti (Nat.zero_le n)) (hxQ n)
    obtain ⟨x₀, _, φ, hφ_mono, hφ_lim⟩ := (hQ_poly 0).isCompact.tendsto_subseq hx0
    have hx₀_K : x₀ ∈ K := by
      rw [← hiInter, Set.mem_iInter]
      intro m
      refine (hQ_poly m).isClosed.mem_of_tendsto hφ_lim ?_
      rw [Filter.eventually_atTop]
      refine ⟨m, fun k hk => ?_⟩
      exact antitone_nat_of_succ_le hQ_anti (hk.trans (hφ_mono.id_le k)) (hxQ (φ k))
    have hsub_lim : Tendsto (fun k => supportFun (Q (φ k)) u) atTop (𝓝 ⟪u, x₀⟫) := by
      have hcont : Continuous (fun z : Rd 3 => ⟪u, z⟫) := continuous_const.inner continuous_id
      have := hcont.continuousAt.tendsto.comp hφ_lim
      simpa only [Function.comp_def, hxEq] using this
    have huniq : (⨅ n, supportFun (Q n) u) = ⟪u, x₀⟫ :=
      tendsto_nhds_unique (hlim_inf.comp hφ_mono.tendsto_atTop) hsub_lim
    rw [huniq]
    exact inner_le_supportFun hcomp hx₀_K u
  exact ⟨U, Q, hQ_poly, hK_sub, hQ_anti, hiInter, hvol_lim, hsup_lim⟩

end

end EnclosingTetrahedron
