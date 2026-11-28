import Lib.Adelic.TraceFormula.TestFunction

/-!
# Test functions on closed subsets and invariant distributions

Restriction to a closed subset admits compactly supported locally constant extensions.
An invariant linear form takes the same value on a test function and its smooth compact mean.
-/

open Set Topology Filter MeasureTheory Pointwise

namespace New
/-! ### Conjugation of test functions -/

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group Γ] [TopologicalSpace Γ]

/-- The action of `Γ` on the test functions on `G` by conjugation through `j : Γ → G`. -/
def TestFunction.conjugate (j : Γ →ₜ* G) : Representation ℂ Γ (TestFunction G) :=
  TestFunction.translate.comp (j.toMonoidHom.prod j.toMonoidHom)

/-- The conjugate of the test function `f` by `g ∈ Γ` through `j : Γ → G` takes the value
`f ((j g)⁻¹ * x * j g)` at `x`. -/
lemma TestFunction.conjugate_apply (j : Γ →ₜ* G) (g : Γ) (f : TestFunction G) (x : G) :
    (conjugate j g f).1 x = f.1 ((j g)⁻¹ * x * j g) := rfl

/-- The action of `Γ` on the test functions on `G` by conjugation through `j` is smooth: every test
function is fixed by the elements of a neighbourhood of `1`. -/
instance TestFunction.isSmoothRep_conjugate [WeaklyLocallyCompactSpace G] (j : Γ →ₜ* G) :
    IsSmoothRep (conjugate j) where
  eventually_fixed f :=
    ((j.continuous.prodMk j.continuous).tendsto' 1 1 (Prod.ext (map_one j) (map_one j))).eventually
      (IsSmoothRep.eventually_fixed (ρ := TestFunction.translate) f)

/-! ### Test functions on products and on closed subsets -/

section Space

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The value of a test function at a point, as a linear form. -/
def TestFunction.eval (x : Y) : TestFunction Y →ₗ[ℂ] ℂ :=
  (LinearMap.proj x).comp (TestFunction Y).subtype

lemma TestFunction.eval_apply (x : Y) (f : TestFunction Y) : eval x f = f.1 x := rfl
lemma TestFunction.isLocallyConstant (f : TestFunction Y) : IsLocallyConstant f.1 :=
  f.2.1

lemma TestFunction.hasCompactSupport (f : TestFunction Y) : HasCompactSupport f.1 :=
  f.2.2.1

/-- A test function is integrable for every measure that is finite on compact sets. -/
lemma TestFunction.integrable [MeasurableSpace Y] [OpensMeasurableSpace Y] (f : TestFunction Y)
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] : Integrable f.1 μ :=
  (isLocallyConstant f).continuous.integrable_of_hasCompactSupport (hasCompactSupport f)

variable [T2Space Y] [T2Space Z]

/-- The product `(y, z) ↦ a y * b z` of two test functions. -/
def TestFunction.tensor (a : TestFunction Y) (b : TestFunction Z) : TestFunction (Y × Z) :=
  ⟨fun p : Y × Z ↦ a.1 p.1 * b.1 p.2,
    ((isLocallyConstant a).comp_continuous continuous_fst).mul
      ((isLocallyConstant b).comp_continuous continuous_snd),
    HasCompactSupport.intro ((hasCompactSupport a).isCompact.prod (hasCompactSupport b).isCompact)
      fun p hp ↦ by
      rcases not_and_or.1 hp with ha | hb
      · rw [image_eq_zero_of_notMem_tsupport ha, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hb, mul_zero],
    subset_univ _⟩

/-- The product of the test functions `a` and `b` takes the value `a y * b z` at `(y, z)`. -/
lemma TestFunction.tensor_apply (a : TestFunction Y) (b : TestFunction Z) (y : Y) (z : Z) :
    (tensor a b).1 (y, z) = a.1 y * b.1 z := rfl

/-- The test function `z ↦ Ψ (y, z)`. -/
def TestFunction.partialApply (Ψ : TestFunction (Y × Z)) (y : Y) : TestFunction Z :=
  ⟨fun z : Z ↦ Ψ.1 (y, z),
    schwartzBruhat.comp Ψ.2 Prod.snd (fun _ ↦ rfl) (mapsTo_univ _ _) (by fun_prop) continuous_snd⟩

/-- For a test function `Ψ` on `Y × Z`, the function `y ↦ Ψ (y, z)` is integrable for every measure
that is finite on compact sets. -/
lemma TestFunction.integrable_prodMk_left [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (Ψ : TestFunction (Y × Z)) (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] (z : Z) :
    Integrable (fun y : Y ↦ Ψ.1 (y, z)) μ :=
  TestFunction.integrable ⟨fun y : Y ↦ Ψ.1 (y, z),
    schwartzBruhat.comp Ψ.2 Prod.fst (fun _ ↦ rfl) (mapsTo_univ _ _) (by fun_prop) continuous_fst⟩ μ

/-- The characteristic function of a compact open set. -/
noncomputable def TestFunction.setIndicator {V : Set Y} (hV_open : IsOpen V)
    (hV_compact : IsCompact V) : TestFunction Y :=
  ⟨V.indicator 1,
    (LocallyConstant.indicator 1 ⟨hV_compact.isClosed, hV_open⟩).isLocallyConstant,
    HasCompactSupport.intro hV_compact fun _ hy ↦ indicator_of_notMem hy _, subset_univ _⟩

/-- The characteristic function of `V`, as a test function, is `V.indicator 1`. -/
lemma TestFunction.setIndicator_apply {V : Set Y} (hV_open : IsOpen V) (hV_compact : IsCompact V)
    (y : Y) : (setIndicator hV_open hV_compact).1 y = V.indicator 1 y := rfl

end Space

section Extension

/-- In a locally compact non-archimedean group, a compact open set lies between any compact set and
any open set containing it. -/
lemma exists_isCompact_isOpen_superset_subset {G : Type} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] {S U : Set G} (hS : IsCompact S)
    (hU : IsOpen U) (hSU : S ⊆ U) : ∃ V : Set G, IsOpen V ∧ IsCompact V ∧ S ⊆ V ∧ V ⊆ U := by
  -- Take `V = S M` for a small compact open subgroup `M`.
  obtain ⟨N, hN, hSN⟩ := compact_open_separated_mul_right hS hU hSU
  obtain ⟨N', hN'_compact, hN'⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨M, hM⟩ : ∃ M : OpenSubgroup G, (M : Set G) ⊆ N ∩ N' :=
    NonarchimedeanGroup.is_nonarchimedean (N ∩ N') (inter_mem hN hN')
  have hM_compact : IsCompact (M : Set G) :=
    hN'_compact.of_isClosed_subset M.isClosed (hM.trans inter_subset_right)
  exact ⟨S * (M : Set G), M.isOpen.mul_left, hS.mul hM_compact, subset_mul_left S M.one_mem,
    (mul_subset_mul_left (hM.trans inter_subset_left)).trans hSN⟩

/-- A compact open subset of a closed subset `C` of a locally compact Hausdorff non-archimedean
group is cut out by a compact open subset of the group. -/
lemma exists_isCompact_isOpen_preimage_eq {G : Type} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [T2Space G] [WeaklyLocallyCompactSpace G] {C : Set G} (hC : IsClosed C)
    {A : Set C} (hA_open : IsOpen A) (hA_compact : IsCompact A) :
    ∃ V : Set G, IsOpen V ∧ IsCompact V ∧ ∀ x : C, (x : G) ∈ V ↔ x ∈ A := by
  have h_rest : IsClosed (Subtype.val '' Aᶜ) := hC.isClosedMap_subtype_val _ hA_open.isClosed_compl
  have h_disjoint : Disjoint (Subtype.val '' A) (Subtype.val '' Aᶜ) :=
    disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  obtain ⟨V, hV_open, hV_compact, h_subset_V, hV_subset⟩ :=
    exists_isCompact_isOpen_superset_subset (hA_compact.image continuous_subtype_val)
      h_rest.isOpen_compl h_disjoint.subset_compl_right
  exact ⟨V, hV_open, hV_compact, fun x ↦
    ⟨fun hx ↦ by_contra fun h_notMem ↦ hV_subset hx ⟨x, h_notMem, rfl⟩,
      fun hx ↦ h_subset_V ⟨x, hx, rfl⟩⟩⟩

/-- A test function on a closed subset `C` of a locally compact Hausdorff non-archimedean group is
the restriction of a test function on the group. -/
theorem TestFunction.exists_extension {G : Type} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [T2Space G] [WeaklyLocallyCompactSpace G] {C : Set G} (hC : IsClosed C)
    (F : TestFunction C) : ∃ f : TestFunction G, ∀ x : C, f.1 x = F.1 x := by
  classical
  -- `F` takes finitely many values; extend its part on each level set and add up.
  obtain ⟨hF_const, hF_compact, -⟩ := F.2
  have h_part (c : ℂ) : ∃ a : TestFunction G, ∀ x : C, a.1 x = if F.1 x = c then c else 0 := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨0, fun x ↦ (ite_self 0).symm⟩
    have h_level : IsCompact {x : C | F.1 x = c} :=
      hF_compact.isCompact.of_isClosed_subset (hF_const.isClosed_fiber c) fun x hx ↦
        subset_tsupport _ (ne_of_eq_of_ne hx hc)
    obtain ⟨V, hV_open, hV_compact, hV⟩ :=
      exists_isCompact_isOpen_preimage_eq hC (hF_const.isOpen_fiber c) h_level
    exact ⟨c • setIndicator hV_open hV_compact, fun x ↦ by
      simp [setIndicator_apply, indicator_apply, hV x]⟩
  choose a ha using h_part
  obtain ⟨values, h_values⟩ := hF_compact.isCompact.elim_finite_subcover _ hF_const.isOpen_fiber
    fun x _ ↦ mem_iUnion.2 ⟨F.1 x, rfl⟩
  refine ⟨∑ c ∈ values, a c, fun x ↦ ?_⟩
  suffices F.1 x ∉ values → F.1 x = 0 by simpa [ha, ite_eq_left_iff, eq_comm]
  exact fun h_notMem ↦ image_eq_zero_of_notMem_tsupport fun hx ↦
    h_notMem (by simpa using h_values hx)

end Extension

/-! ### Invariant distributions -/
open New.TestFunction

/-- `I` is an invariant distribution on `C`: a linear form on the test functions on `G` that is
invariant under conjugation by `Γ` and depends only on the restriction to `C`. -/
structure IsInvariantDistribution (j : Γ →ₜ* G) (C : Set G) (I : TestFunction G →ₗ[ℂ] ℂ) :
    Prop where
  /-- `I` is invariant under conjugation by `Γ`. -/
  map_conjugate : ∀ (g : Γ) (f : TestFunction G), I (conjugate j g f) = I f
  /-- `I` kills the test functions that vanish on `C`. -/
  eq_zero : ∀ f : TestFunction G, (∀ y ∈ C, f.1 y = 0) → I f = 0

section Mean

variable {j : Γ →ₜ* G} {C : Set G} {I : TestFunction G →ₗ[ℂ] ℂ} [WeaklyLocallyCompactSpace G]
  {K L : Subgroup Γ} [CompactSpace K] [CompactSpace L]

/-- An invariant distribution `I` on `C`, for conjugation by `Γ` through `j`, takes the same value
at a test function and at the mean of its conjugates over a compact subgroup `L` of `Γ`. -/
lemma IsInvariantDistribution.map_compactMean [IsTopologicalGroup Γ]
    (hI : IsInvariantDistribution j C I)
    (f : TestFunction G) : I (compactMean (conjugate j) L f) = I f :=
  map_compactMean_of_const I fun l _ ↦ hI.map_conjugate l f

/-- Let `κ` be a finite family in `Γ` and `φ` a test function on `G`. Suppose that, for each `k` in
the compact subgroup `K`, the right translates of `φ` by the elements `j (κ i * k)` sum to zero.
Then the mean `ψ` of the conjugates of `φ` over `K` satisfies `∑ i, ψ (x * j (κ i)) = 0`. -/
lemma TestFunction.sum_compactMean_conjugate_eq_zero [IsTopologicalGroup Γ]
    {ι : Type} [Fintype ι] {κ : ι → Γ}
    {φ : TestFunction G} (h_sum : ∀ k ∈ K, ∑ i : ι, translate (1, j (κ i * k)) φ = 0) (x : G) :
    ∑ i : ι, (compactMean (conjugate j) K φ).1 (x * j (κ i)) = 0 := by
  -- The sum of the values at the points `x * j (κ i)` kills every conjugate of `φ` under `K`.
  have h_mean : (∑ i : ι, eval (x * j (κ i))) (compactMean (conjugate j) K φ) = 0 := by
    refine map_compactMean_of_const _ fun k hk ↦ ?_
    have h_eval : ∑ i : ι, eval ((j k)⁻¹ * x) (translate (1, j (κ i * k)) φ) = 0 := by
      rw [← map_sum, h_sum k hk, map_zero]
    rw [LinearMap.sum_apply, ← h_eval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [eval_apply, conjugate_apply, translate_apply, inv_one, one_mul, map_mul, mul_assoc]
  simpa only [LinearMap.sum_apply, eval_apply] using h_mean

end Mean

end New
