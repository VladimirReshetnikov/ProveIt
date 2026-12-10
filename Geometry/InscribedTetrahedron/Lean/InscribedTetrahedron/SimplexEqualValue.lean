import InscribedTetrahedron.Sperner2D
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Equal-value theorem on the standard 2-simplex (2D KKM consequence)

Using `sperner2D`, we prove that if three continuous functions `g 0, g 1, g 2` on the standard
2-simplex `stdSimplex2` vanish on their respective opposite faces and are never simultaneously
non-positive, then there is a point where all three take the same positive value.
-/

open Filter Set Topology

namespace InscribedTetrahedron

/-- The standard 2-simplex in `Fin 3 → ℝ`. -/
def stdSimplex2 : Set (Fin 3 → ℝ) :=
  { t | (∀ i, 0 ≤ t i) ∧ t 0 + t 1 + t 2 = 1 }

theorem isCompact_stdSimplex2 : IsCompact stdSimplex2 := by
  have hsub : stdSimplex2 ⊆ Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) := by
    intro t ht i _
    refine ⟨ht.1 i, ?_⟩
    have h0 := ht.1 0
    have h1 := ht.1 1
    have h2 := ht.1 2
    have hs := ht.2
    fin_cases i <;> dsimp <;> linarith
  have hclosed : IsClosed stdSimplex2 := by
    have h1 : IsClosed { t : Fin 3 → ℝ | ∀ i, 0 ≤ t i } := by
      simpa only [Set.setOf_forall] using
        isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { t : Fin 3 → ℝ | t 0 + t 1 + t 2 = 1 } :=
      isClosed_eq
        (((continuous_apply (0 : Fin 3)).add (continuous_apply (1 : Fin 3))).add
          (continuous_apply (2 : Fin 3)))
        continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

private noncomputable def gridPt (N : ℕ) (p : ℕ × ℕ) : Fin 3 → ℝ :=
  ![(p.1 : ℝ) / (N : ℝ), (p.2 : ℝ) / (N : ℝ), ((N - p.1 - p.2 : ℕ) : ℝ) / (N : ℝ)]

private theorem gridPt_mem {N : ℕ} (hN : 0 < N) {p : ℕ × ℕ} (hp : p.1 + p.2 ≤ N) :
    gridPt N p ∈ stdSimplex2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [gridPt] <;> positivity
  · simp only [gridPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hsum_nat : p.1 + p.2 + (N - p.1 - p.2) = N := by omega
    have hsum_real : (p.1 : ℝ) + (p.2 : ℝ) + ((N - p.1 - p.2 : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast hsum_nat
    field_simp [hNpos.ne']
    linarith

private theorem nat_div_dist_le {N a b : ℕ} (hN : 0 < N) (hab : a ≤ b + 1) (hba : b ≤ a + 1) :
    dist ((a : ℝ) / (N : ℝ)) ((b : ℝ) / (N : ℝ)) ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hNpos]
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  rw [abs_le]
  have hab' : (a : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast hab
  have hba' : (b : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast hba
  constructor <;> linarith

private theorem gridPt_dist_le {N : ℕ} (hN : 0 < N) {p q : ℕ × ℕ}
    (hpq1 : p.1 ≤ q.1 + 1) (hqp1 : q.1 ≤ p.1 + 1)
    (hpq2 : p.2 ≤ q.2 + 1) (hqp2 : q.2 ≤ p.2 + 1)
    (hpq3 : N - p.1 - p.2 ≤ N - q.1 - q.2 + 1)
    (hqp3 : N - q.1 - q.2 ≤ N - p.1 - p.2 + 1) :
    dist (gridPt N p) (gridPt N q) ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [dist_pi_le_iff (by positivity)]
  intro i
  fin_cases i
  · exact nat_div_dist_le hN hpq1 hqp1
  · exact nat_div_dist_le hN hpq2 hqp2
  · exact nat_div_dist_le hN hpq3 hqp3

/-- If three continuous functions on `stdSimplex2` vanish on their respective opposite faces and
at every point at least one is strictly positive, then there is a point in `stdSimplex2` where
all three take the same strictly positive value. -/
theorem exists_equal_on_stdSimplex2 (g : Fin 3 → (Fin 3 → ℝ) → ℝ)
    (hcont : ∀ i, ContinuousOn (g i) stdSimplex2)
    (hzero : ∀ t ∈ stdSimplex2, ∀ i, t i = 0 → g i t = 0)
    (hpos : ∀ t ∈ stdSimplex2, ∃ i, 0 < g i t) :
    ∃ t ∈ stdSimplex2, g 0 t = g 1 t ∧ g 1 t = g 2 t ∧ 0 < g 0 t := by
  classical
  let color : (Fin 3 → ℝ) → Fin 3 := fun t =>
    if g 1 t ≤ g 0 t ∧ g 2 t ≤ g 0 t then 0
    else if g 2 t ≤ g 1 t then 1
    else 2
  have hcolor_max : ∀ t j, g j t ≤ g (color t) t := by
    intro t j
    dsimp only [color]
    split_ifs with h1 h2
    · fin_cases j <;> dsimp <;> linarith [h1.1, h1.2]
    · fin_cases j
      · by_contra hlt
        push Not at hlt
        exact h1 ⟨hlt.le, h2.trans hlt.le⟩
      · exact le_rfl
      · exact h2
    · fin_cases j
      · by_contra hlt
        push Not at hlt
        push Not at h2
        exact h1 ⟨h2.le.trans hlt.le, hlt.le⟩
      · push Not at h2; exact h2.le
      · exact le_rfl
  have hcolor_ne : ∀ t ∈ stdSimplex2, ∀ i, t i = 0 → color t ≠ i := by
    intro t ht i hti hEq
    obtain ⟨j, hj⟩ := hpos t ht
    have hle := hcolor_max t j
    rw [hEq, hzero t ht i hti] at hle
    linarith
  have hstep : ∀ n : ℕ, ∃ x : Fin 3 → (Fin 3 → ℝ),
      (∀ a, x a ∈ stdSimplex2) ∧
      (∀ a, color (x a) = a) ∧
      (∀ a, dist (x a) (x 0) ≤ 1 / ((n + 1 : ℕ) : ℝ)) := by
    intro n
    let N := n + 1
    have hN : 0 < N := Nat.succ_pos n
    have hc0 : ∀ i j, i + j ≤ N → i = 0 → color (gridPt N (i, j)) ≠ 0 := by
      intro i j hij hi
      apply hcolor_ne _ (gridPt_mem hN hij) 0
      simp [gridPt, hi]
    have hc1 : ∀ i j, i + j ≤ N → j = 0 → color (gridPt N (i, j)) ≠ 1 := by
      intro i j hij hj
      apply hcolor_ne _ (gridPt_mem hN hij) 1
      simp [gridPt, hj]
    have hc2 : ∀ i j, i + j = N → color (gridPt N (i, j)) ≠ 2 := by
      intro i j hij
      apply hcolor_ne _ (gridPt_mem hN hij.le) 2
      have hsub : N - i - j = 0 := by omega
      simp [gridPt, hsub]
    obtain ⟨v, hv_le, hv_col, hv_adj⟩ := sperner2D hN (fun p => color (gridPt N p)) hc0 hc1 hc2
    refine ⟨fun a => gridPt N (v a), fun a => gridPt_mem hN (hv_le a), hv_col, fun a => ?_⟩
    exact gridPt_dist_le hN (hv_adj a 0).1 (hv_adj 0 a).1 (hv_adj a 0).2.1 (hv_adj 0 a).2.1
      (hv_adj a 0).2.2 (hv_adj 0 a).2.2
  choose x hx_mem hx_col hx_dist using hstep
  obtain ⟨t, ht_mem, φ, hφ_mono, hφ_lim0⟩ :=
    isCompact_stdSimplex2.tendsto_subseq (fun n => hx_mem n 0)
  have hφ_lim : ∀ a : Fin 3, Tendsto (fun k => x (φ k) a) atTop (𝓝 t) := by
    intro a
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim_inv : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hnat : Tendsto (fun k : ℕ => ((φ k + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
      exact tendsto_const_nhds.div_atTop hnat
    have hlim0_dist : Tendsto (fun k => dist (x (φ k) 0) t) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hφ_lim0
    have hsum : Tendsto (fun k => 1 / ((φ k + 1 : ℕ) : ℝ) + dist (x (φ k) 0) t) atTop (𝓝 0) := by
      simpa using hlim_inv.add hlim0_dist
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hsum
    exact (dist_triangle (x (φ k) a) (x (φ k) 0) t).trans
      (add_le_add (hx_dist (φ k) a) le_rfl)
  have hle : ∀ a b : Fin 3, g b t ≤ g a t := by
    intro a b
    have hga : Tendsto (fun k => g a (x (φ k) a)) atTop (𝓝 (g a t)) :=
      (hcont a t ht_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hφ_lim a)
          (Eventually.of_forall fun k => hx_mem (φ k) a))
    have hgb : Tendsto (fun k => g b (x (φ k) a)) atTop (𝓝 (g b t)) :=
      (hcont b t ht_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hφ_lim a)
          (Eventually.of_forall fun k => hx_mem (φ k) a))
    refine le_of_tendsto_of_tendsto hgb hga (Eventually.of_forall fun k => ?_)
    have := hcolor_max (x (φ k) a) b
    rwa [hx_col (φ k) a] at this
  have h01 : g 0 t = g 1 t := le_antisymm (hle 1 0) (hle 0 1)
  have h12 : g 1 t = g 2 t := le_antisymm (hle 2 1) (hle 1 2)
  obtain ⟨j, hj⟩ := hpos t ht_mem
  have h0pos : 0 < g 0 t := hj.trans_le (hle 0 j)
  exact ⟨t, ht_mem, h01, h12, h0pos⟩

end InscribedTetrahedron
