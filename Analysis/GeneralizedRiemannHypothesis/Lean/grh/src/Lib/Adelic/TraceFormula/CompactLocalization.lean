import Lib.Adelic.TraceFormula.InvariantDistribution

/-!
# Compact localization of invariant distributions

A compact radical mean vanishes on a fibre where cuspidal translates are conjugate.
A clopen cut of that mean extends to an ambient test function. When a compact group
acts transitively on the relevant parameters, finitely many translated cuts recover the
original test function up to a positive integer factor.
-/

noncomputable section
namespace New

/-! ### Cancellation under a compact group -/

section
open Finset Set
open New.TestFunction
variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [WeaklyLocallyCompactSpace G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (j : Γ →ₜ* G) {H : Subgroup Γ} [CompactSpace H]

/-- On a stable fibre, smooth compact averaging kills a cuspidal test when the right
translates on its support are conjugates under this compact subgroup. -/
lemma compactMean_zero_on_cuspidal_fibre {ι : Type} [Fintype ι] [Nonempty ι] {r : ι → Γ}
    {f : TestFunction G} (hcomm : ∀ h ∈ H, ∀ i, Commute h (r i))
    (hsum : ∀ x, ∑ i, f.1 (x * j (r i)) = 0)
    {Y : Set G} (hY : ∀ h ∈ H, ∀ y ∈ Y, (j h)⁻¹ * y * j h ∈ Y)
    (hconj : ∀ y ∈ Y, f.1 y ≠ 0 → ∀ i, ∃ h ∈ H, (j h)⁻¹ * y * j h = y * j (r i))
    {y : G} (hy : y ∈ Y) : (compactMean (conjugate j) H f).1 y = 0 := by
  let F := compactMean (conjugate j) H f
  have hF (h : Γ) (hh : h ∈ H) (x : G) : F.1 ((j h)⁻¹ * x * j h) = F.1 x := by
    exact congrFun (congrArg Subtype.val (apply_compactMean (ρ := conjugate j) hh f)) x
  by_cases hn : ∃ h ∈ H, f.1 ((j h)⁻¹ * y * j h) ≠ 0
  · obtain ⟨h, hh, hhf⟩ := hn
    let x := (j h)⁻¹ * y * j h
    have hi (i : ι) : F.1 (x * j (r i)) = F.1 x := by
      obtain ⟨k, hk, he⟩ := hconj x (hY h hh y hy) hhf i
      rw [← he, hF k hk]
    have hz : ∑ i, F.1 (x * j (r i)) = 0 := by
      apply sum_compactMean_conjugate_eq_zero
      intro k hk
      ext z
      change (∑ i, translate (1, j (r i * k)) f).1 z = 0
      simp only [Finset.sum_apply, Submodule.coe_sum, New.TestFunction.translate_apply, inv_one, one_mul]
      simpa only [(hcomm k hk _).eq.symm, map_mul, ← mul_assoc] using hsum (z * j k)
    simpa [hi, x, hF h hh, Fintype.card_ne_zero] using hz
  · apply map_compactMean_of_const (eval y)
    intro h hh
    exact not_ne_iff.1 (fun hz ↦ hn ⟨h, hh, hz⟩)

end

/-! ### Open patches for a group action -/

section
open Set Filter Topology Pointwise
variable {Γ X : Type} [Group Γ] [TopologicalSpace Γ] [NonarchimedeanGroup Γ] [T2Space Γ]
  [MulAction Γ X] {H K : Subgroup Γ} {P : X}

omit [T2Space Γ] in
/-- The compact open thickening HJ of H gives an H-stable orbit patch. An open subgroup
stabilizes this patch on the left; no normality assumption on the two compact groups is needed. -/
lemma exists_plane_patch {V : Set Γ} (hV : IsOpen V) (hHV : (H : Set Γ) ⊆ V)
    (hH : IsCompact (H : Set Γ)) (hK : IsCompact (K : Set Γ)) (hKo : IsOpen (K : Set Γ)) :
    ∃ U : Set X, P ∈ U ∧ U ⊆ (fun k : Γ ↦ k • P) '' V ∧ H ≤ MulAction.stabilizer Γ U ∧
      IsOpen (MulAction.stabilizer Γ U : Set Γ) := by
  obtain ⟨V₀, hV₀, hmul⟩ := compact_open_separated_mul_right hH hV hHV
  obtain ⟨J, hJ⟩ := NonarchimedeanGroup.is_nonarchimedean _ (inter_mem hV₀ (hKo.mem_nhds K.one_mem))
  have hJK : J.toSubgroup ≤ K := fun k hk ↦ (hJ hk).2
  have hJc : IsCompact (J : Set Γ) := hK.of_isClosed_subset J.isClosed hJK
  let S := (H : Set Γ) * (J : Set Γ)
  let U := (fun k : Γ ↦ k • P) '' S
  have hb {g : Γ} (hg : ∀ k ∈ S, g * k ∈ S) : g • U ⊆ U := by
    rintro z ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨g * k, hg k hk, mul_smul _ _ _⟩
  have hstable (L : Subgroup Γ) (hL : ∀ h ∈ L, ∀ k ∈ S, h * k ∈ S) :
      L ≤ MulAction.stabilizer Γ U := by
    intro h hh
    apply Set.Subset.antisymm (hb (hL h hh))
    intro x hx
    exact ⟨h⁻¹ • x, hb (hL h⁻¹ (L.inv_mem hh)) (Set.smul_mem_smul_set hx), smul_inv_smul _ _⟩
  refine ⟨U, ⟨1, ?_, one_smul _ _⟩, Set.image_mono (?_ : S ⊆ V), hstable H ?_, ?_⟩
  · exact ⟨1, H.one_mem, 1, J.one_mem, mul_one 1⟩
  · exact (Set.mul_subset_mul_left (fun k hk ↦ (hJ hk).1)).trans hmul
  · rintro h hh _ ⟨k, hk, z, hz, rfl⟩
    exact ⟨h * k, H.mul_mem hh hk, z, hz, mul_assoc _ _ _⟩
  · obtain ⟨N, hN, hNS⟩ := compact_open_separated_mul_left (hH.mul hJc)
      (J.isOpen.mul_left) (Subset.rfl : S ⊆ S)
    obtain ⟨B, hB⟩ := NonarchimedeanGroup.is_nonarchimedean _ hN
    exact (MulAction.stabilizer Γ U).isOpen_of_mem_nhds
      (mem_of_superset (B.isOpen.mem_nhds B.one_mem) (hstable B.toSubgroup
        fun k hk z hz ↦ hNS (Set.mul_mem_mul (hB hk) hz)))

end

/-! ### Clopen cutoffs and finite averages -/

section
open scoped Classical
open Filter Topology Pointwise Set Function
open New.TestFunction
variable {G Γ X : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G]
  [WeaklyLocallyCompactSpace G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (j : Γ →ₜ* G) [MulAction Γ X] {C : Set G} {K H : Subgroup Γ} [CompactSpace K] [CompactSpace H]

private lemma exists_test_cut {S : Set C} (hS : IsClopen S) (hC : IsClosed C) (f : TestFunction G) :
    ∃ g : TestFunction G, ∀ y : C, g.1 y = if y ∈ S then f.1 y else 0 := by
  classical
  let a : LocallyConstant C ℂ := ⟨f.1 ∘ Subtype.val, (isLocallyConstant f).comp_continuous continuous_subtype_val⟩
  let b := LocallyConstant.charFn ℂ hS
  let g : TestFunction C := ⟨(b * a : LocallyConstant C ℂ),
    (b * a).isLocallyConstant, ((hasCompactSupport f).comp_isClosedEmbedding
      hC.isClosedEmbedding_subtypeVal).mul_left, Set.subset_univ _⟩
  obtain ⟨g', h⟩ := exists_extension hC g
  refine ⟨g', fun y ↦ ?_⟩
  rw [h]
  simp [g, a, b, LocallyConstant.coe_charFn, Set.indicator_apply, ite_mul, Function.comp_def]

variable {I : TestFunction G →ₗ[ℂ] ℂ}
omit [WeaklyLocallyCompactSpace G] [IsTopologicalGroup Γ] in
private lemma IsInvariantDistribution.eq_on_support (hI : IsInvariantDistribution j C I)
    {f g : TestFunction G} (h : ∀ y ∈ C, f.1 y = g.1 y) : I f = I g := by
  rw [← sub_eq_zero, ← map_sub]
  exact hI.eq_zero _ (fun y hy ↦ sub_eq_zero.2 (h y hy))

/-- If a restricted cut is H-invariant and the H-mean vanishes on it, the cut test has
zero value under the original invariant linear functional. -/
lemma IsInvariantDistribution.zero_of_mask (hI : IsInvariantDistribution j C I)
    (hC : IsClosed C) {U : Set C} (hu : IsClopen U) {f : TestFunction G}
    (hCact : ∀ h ∈ H, ∀ y ∈ C, (j h)⁻¹ * y * j h ∈ C)
    (hU : ∀ h hh (y : C), (⟨(j h)⁻¹ * y.1 * j h, hCact h hh y y.2⟩ : C) ∈ U ↔ y ∈ U)
    (hF : ∀ y : C, y ∈ U → (compactMean (conjugate j) H f).1 y = 0) :
    ∃ g : TestFunction G, I g = 0 ∧ ∀ y : C, g.1 y = if y ∈ U then f.1 y else 0 := by
  classical
  obtain ⟨g, hg⟩ := exists_test_cut hu hC f
  refine ⟨g, ?_, hg⟩
  rw [← hI.map_compactMean (L := H)]
  refine hI.eq_zero _ (fun x hx ↦ ?_)
  let y : C := ⟨x, hx⟩
  by_cases hy : y ∈ U
  · have hsub : eval x (compactMean (conjugate j) H (g-f)) = 0 := by
      apply map_compactMean_of_const
      intro h hh
      change g.1 ((j h)⁻¹ * x * j h) - f.1 ((j h)⁻¹ * x * j h) = 0
      rw [hg (⟨_, hCact h hh x hx⟩ : C), ite_eq_left ((hU h hh y).2 hy), sub_self]
    have ha : (compactMean (conjugate j) H f).1 x = 0 := hF y hy
    simpa [map_sub, TestFunction.eval_apply, ha] using hsub
  · apply map_compactMean_of_const (eval x)
    intro h hh
    change g.1 ((j h)⁻¹ * x * j h) = 0
    rw [hg (⟨_, hCact h hh x hx⟩ : C), ite_eq_right (fun h' ↦ hy ((hU h hh y).1 h'))]

omit [WeaklyLocallyCompactSpace G] in
/-- A finite orbit of masks covers all primary planes with the same positive multiplicity. -/
lemma IsInvariantDistribution.eq_zero_of_plane_cut (hI : IsInvariantDistribution j C I)
    {f g : TestFunction G} (hg : I g = 0) {W : G → X} {P : X} {U : Set X} (hp : P ∈ U)
    (htrans : ∀ x ∈ C, ∃ k : K, W x = k • P)
    (hstab : IsOpen (MulAction.stabilizer K U : Set K))
    (hfix : ∀ k : K, ∀ x, f.1 ((j k)⁻¹ * x * j k) = f.1 x)
    (hCact : ∀ k : K, ∀ x ∈ C, (j k)⁻¹ * x * j k ∈ C)
    (hW : ∀ k : K, ∀ x ∈ C, W ((j k)⁻¹ * x * j k) = k⁻¹ • W x)
    (hcut : ∀ x ∈ C, g.1 x = if W x ∈ U then f.1 x else 0) : I f = 0 := by
  classical
  let T := MulAction.orbit K U
  let : Finite (K ⧸ MulAction.stabilizer K U) :=
    (MulAction.stabilizer K U).quotient_finite_of_isOpen hstab
  let : Finite T := Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer K U).symm
  let : Fintype T := Fintype.ofFinite T
  choose k hk using (fun t : T ↦ (MulAction.mem_orbit_iff.mp t.2))
  let F : TestFunction G := ∑ t : T, conjugate j (k t) g
  have hIF : I F = 0 := by simp [F, hI.map_conjugate, hg]
  let count (p : X) := Nat.card {t : T // p ∈ t.1}
  have hpos : 0 < count P := by
    let : Nonempty {t : T // P ∈ t.1} := ⟨⟨⟨U, MulAction.mem_orbit_self _⟩, hp⟩⟩
    exact Nat.card_pos
  have hc (q : K) : count (q • P) = count P := by
    apply Nat.card_congr
    exact (Equiv.subtypeEquiv (MulAction.toPerm q : Equiv.Perm T) (fun t ↦ by
      change P ∈ t.1 ↔ q • P ∈ q • t.1
      simp)).symm
  have hscalar : I F = I ((count P : ℂ) • f) := by
    apply hI.eq_on_support j
    intro x hx
    obtain ⟨q, hq⟩ := htrans x hx
    have he (t : T) : (conjugate j (k t) g).1 x = if W x ∈ t.1 then f.1 x else 0 := by
      rw [conjugate_apply, hcut _ (hCact _ _ hx), hW _ _ hx, hfix]
      congr 1
      rw [← hk t, Set.mem_smul_set_iff_inv_smul_mem]
    simp only [F, Submodule.coe_sum, Finset.sum_apply, he, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul]
    have hcard : (Finset.univ.filter fun t : T ↦ W x ∈ t.1).card = count P := by
      rw [← hc q, ← hq]
      simp [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [← hcard, Finset.sum_ite]
  simpa [hIF, Nat.ne_of_gt hpos] using hscalar.symm

end

end New
