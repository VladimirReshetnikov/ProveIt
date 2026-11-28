import Lib.Adelic.TraceFormula.CompactLocalization
import Lib.General.LinearAlgebra.Eigenvalues
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Coprime factors

An invariant distribution supported on a characteristic polynomial with two coprime nonunit
factors at a split place vanishes on tests cuspidal there. The polynomial projector selects
a primary plane. The integral general linear group acts transitively on planes of this rank.
On the coordinate fibre, a compact subgroup of the unipotent radical conjugates cuspidal
translations on the support. Compact localization then extends the cancellation to all planes.
-/

open NumberField Polynomial Matrix Topology Filter Pointwise Multiplicative MeasureTheory

noncomputable section

namespace New
/-! ### Primary projectors and integral orbits -/

section ColumnSpace

variable {n k : Type} [Fintype n] [DecidableEq n] [CommRing k] {a b : Matrix n n k}

/-- The matrices whose columns lie in the image of `a`. This set stands for the image of `a`, and
`GL n k` acts on such sets by left multiplication. -/
def columnSpace (a : Matrix n n k) : Set (Matrix n n k) := Set.range fun M : Matrix n n k ↦ a * M

/-- If `a u = g b` with `u` and `g` invertible, then `g` moves the image of `b` onto that of `a`. -/
lemma columnSpace_eq_smul (g u : GL n k) (h_eq : a * u.1 = g.1 * b) :
    columnSpace a = g • columnSpace b := by
  ext M
  constructor
  · rintro ⟨N, rfl⟩
    exact ⟨b * (u⁻¹.1 * N), Set.mem_range_self _, by simp [← mul_assoc, ← h_eq]⟩
  · rintro ⟨M', ⟨N, rfl⟩, rfl⟩
    exact ⟨u.1 * N, by simp [← mul_assoc, h_eq]⟩

/-- An idempotent fixes the columns of every matrix with the same image. -/
lemma mul_eq_of_columnSpace_eq (ha : IsIdempotentElem a) (h_col : columnSpace b = columnSpace a) :
    a * b = b := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix n n k, a * M = b := h_col.subset ⟨1, mul_one b⟩
  rw [← hM, ← mul_assoc, ha.eq]

/-- The permutation matrix of `σ` moves the coordinate subspace of `T` onto that of `σ T`. -/
lemma columnSpace_coordProjector_map (T : Finset n) (σ : Equiv.Perm n) :
    columnSpace (coordProjector (k := k) (T.map σ.toEmbedding)) =
      permGL (R := k) σ • columnSpace (coordProjector T) := by
  have h_comm : coordProjector (T.map σ.toEmbedding) * (permGL (R := k) σ).1 =
      (permGL (R := k) σ).1 * coordProjector T := by
    ext i j
    obtain rfl | hij := eq_or_ne (σ.symm i) j <;>
      simp [coordProjector, permMatrixHom, PEquiv.toMatrix_apply, Equiv.Perm.inv_def, *]
  exact columnSpace_eq_smul (permGL σ) (permGL σ) h_comm

/-- Two idempotents have the same image exactly when each fixes the image of the other. -/
private lemma columnSpace_eq_iff_products (ha : IsIdempotentElem a)
    (hb : IsIdempotentElem b) : columnSpace a = columnSpace b ↔ b * a = a ∧ a * b = b := by
  refine ⟨fun h ↦ ⟨mul_eq_of_columnSpace_eq hb h, mul_eq_of_columnSpace_eq ha h.symm⟩, ?_⟩
  rintro ⟨hba, hab⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩; exact ⟨a * x, by simp only [← mul_assoc, hba]⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨b * x, by simp only [← mul_assoc, hab]⟩

/-- The unipotent radical of an idempotent fixes its image. -/
lemma columnSpace_radical_fixed {ε : Matrix n n k} (hε : IsIdempotentElem ε) {h : GL n k}
    (hh : h ∈ (radicalHom hε).range) : h • columnSpace ε = columnSpace ε := by
  obtain ⟨Z, rfl⟩ := hh
  exact (columnSpace_eq_smul (radicalHom hε Z) 1 (by simp [coe_radicalHom_mul_idempotent])).symm

end ColumnSpace

section Projector

variable {n F : Type} [Fintype n] [DecidableEq n] [Field F]

/-- The image of a diagonal matrix is the coordinate subspace of its non-zero entries. -/
lemma columnSpace_diagonal {d : n → F} {T : Finset n} (hT : ∀ i : n, i ∈ T ↔ d i ≠ 0) :
    columnSpace (diagonal d) = columnSpace (coordProjector T) := by
  classical
  let t : n → Fˣ := fun i ↦ if h : d i = 0 then 1 else Units.mk0 (d i) h
  have h_factor : coordProjector T * (diagGL t).1 = (1 : GL n F).1 * diagonal d := by
    rw [Units.val_one, one_mul, coordProjector, coe_diagGL, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i ↦ ?_)
    by_cases hi : d i = 0 <;> simp [t, hT, hi]
  rw [columnSpace_eq_smul 1 (diagGL t) h_factor, one_smul]

/-- **Iwasawa decomposition, for subspaces.** Let `O` be a subring of `F` with `IsValuationPair O`
(of any two elements of `F` one is a multiple of the other by an element of `O`, for instance a
valuation subring), and let `T` be a set of coordinates with as many elements as the rank
of `e`. Then some element of `GL_n(O)`, the group `intGL n O`, moves the coordinate subspace of `T`,
the image of `coordProjector T`, onto the image of `e`, given by `columnSpace e`. -/
lemma exists_columnSpace_eq_smul_coordProjector {O : Subring F} (hO : IsValuationPair O)
    (e : Matrix n n F) {T : Finset n} (hT : T.card = e.rank) :
    ∃ a ∈ intGL n O, columnSpace e = a • columnSpace (coordProjector T) := by
  classical
  -- Write `e = a d b` in Smith normal form and permute `T` onto the support of `d`.
  obtain ⟨a, ha, b, -, d, h_smith⟩ := hO.smith_normal_form e
  have h_rank : T.card = (Finset.univ.filter fun i : n ↦ d i ≠ 0).card := by
    rw [hT, h_smith, rank_mul_eq_left_of_isUnit_det _ _ (isUnits_det_units b),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnits_det_units a), rank_diagonal,
      Fintype.card_subtype]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq _ _ h_rank
  refine ⟨a * permGL σ, mul_mem ha (permGL_mem_intGL σ), ?_⟩
  calc columnSpace e = a • columnSpace (diagonal d) :=
        columnSpace_eq_smul a b⁻¹ (by simp [h_smith])
    _ = a • columnSpace (coordProjector (T.map σ.toEmbedding)) := by
        rw [hσ, columnSpace_diagonal Finset.mem_filter_univ]
    _ = (a * permGL σ) • columnSpace (coordProjector T) := by
        rw [columnSpace_coordProjector_map, mul_smul]

lemma rank_coordProjector (T : Finset n) : (coordProjector T : Matrix n n F).rank = T.card := by
  classical
  simp [coordProjector, rank_diagonal]

variable {A B u v : F[X]} {y : Matrix n n F}

/-- If `u A + v B = 1` and `y` has characteristic polynomial `A B`, then `(v B)(y)` is
idempotent (it is the projection onto the kernel of `A(y)` along the kernel of `B(y)`). -/
lemma isIdempotentElem_aeval_of_charpoly_eq (huv : u * A + v * B = 1) (hy : y.charpoly = A * B) :
    IsIdempotentElem (aeval y (v * B)) := by
  have h_poly : v * B * (v * B) = v * B - u * v * y.charpoly := by
    linear_combination (v * B) * huv + u * v * hy
  simp only [IsIdempotentElem, ← map_mul, h_poly]
  simp [aeval_self_charpoly]

/-- If `u A + v B = 1` and `y` has characteristic polynomial `A B`, then the projection `(v B)(y)`
onto the kernel of `A(y)` has trace `deg A`. -/
lemma trace_aeval_eq_natDegree (huv : u * A + v * B = 1) (hy : y.charpoly = A * B) :
    (aeval y (v * B)).trace = A.natDegree := by
  -- Over an algebraic closure, `v B` is `1` at the roots of `A` and `0` at the roots of `B`.
  let f : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  have hAB : A.map f * B.map f ≠ 0 := by simpa [hy] using (y.charpoly_monic.map f).ne_zero
  have hA (x : AlgebraicClosure F) (hx : x ∈ (A.map f).roots) : ((v * B).map f).eval x = 1 := by
    simp [eq_sub_of_add_eq' huv, (isRoot_of_mem_roots hx).eq_zero, -eval_map_algebraMap]
  have hB (x : AlgebraicClosure F) (hx : x ∈ (B.map f).roots) : ((v * B).map f).eval x = 0 := by
    simp [(isRoot_of_mem_roots hx).eq_zero]
  apply f.injective
  calc f (aeval y (v * B)).trace
      = ((A.map f * B.map f).roots.map ((v * B).map f).eval).sum := by
        rw [AddMonoidHom.map_trace, map_aeval_matrix, trace_aeval_eq_sum_roots, charpoly_map, hy,
          Polynomial.map_mul (p := A)]
    _ = ((A.map f).roots.map fun _ ↦ 1).sum + ((B.map f).roots.map fun _ ↦ 0).sum := by
        rw [roots_mul hAB, Multiset.map_add, Multiset.sum_add, Multiset.map_congr rfl hA,
          Multiset.map_congr rfl hB]
    _ = f A.natDegree := by simp [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]

/-- In characteristic zero, if `u A + v B = 1` and `y` has characteristic polynomial `A B`, then the
projection `(v B)(y)` onto the kernel of `A(y)` has rank `deg A`. -/
lemma rank_aeval_eq_natDegree [CharZero F] (huv : u * A + v * B = 1) (hy : y.charpoly = A * B) :
    (aeval y (v * B)).rank = A.natDegree := by
  rw [← Nat.cast_inj (R := F), ← trace_eq_rank_of_isIdempotentElem
    (isIdempotentElem_aeval_of_charpoly_eq huv hy), trace_aeval_eq_natDegree huv hy]

/-- If `A B` is a characteristic polynomial and neither factor is a unit, some proper non-empty set
of coordinates has `deg A` elements. -/
lemma exists_finset_card_eq_natDegree (hA : ¬IsUnit A) (hB : ¬IsUnit B) (hy : y.charpoly = A * B) :
    ∃ T : Finset n, T ≠ ∅ ∧ T ≠ Finset.univ ∧ T.card = A.natDegree := by
  obtain ⟨hA_ne, hB_ne⟩ : A ≠ 0 ∧ B ≠ 0 := by simpa [hy] using y.charpoly_monic.ne_zero
  have hA_pos : 0 < A.natDegree := natDegree_pos_iff_degree_pos.2 <|
    degree_pos_of_ne_zero_of_nonunit hA_ne hA
  have hB_pos : 0 < B.natDegree := natDegree_pos_iff_degree_pos.2 <|
    degree_pos_of_ne_zero_of_nonunit hB_ne hB
  have h_sum : A.natDegree + B.natDegree = (Finset.univ : Finset n).card := by
    rw [← natDegree_mul hA_ne hB_ne, ← hy, charpoly_natDegree_eq_dim, Finset.card_univ]
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (Nat.le.intro h_sum)
  exact ⟨T, by grind, by grind, hT⟩

end Projector

section Topology

variable {n F : Type} [Fintype n] [DecidableEq n]

/-- Over a Hausdorff topological ring the matrices with a given characteristic polynomial form a
closed set. -/
lemma isClosed_setOf_charpoly_eq [CommRing F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    (P : F[X]) : IsClosed {M : Matrix n n F | M.charpoly = P} := by
  -- Each coefficient of the characteristic polynomial is a polynomial in the entries.
  have h_eval (i : ℕ) (M : Matrix n n F) :
      MvPolynomial.eval (fun p : n × n ↦ M p.1 p.2) ((charpoly.univ F n).coeff i) =
        M.charpoly.coeff i :=
    charpoly.univ_coeff_eval₂Hom n (RingHom.id F) (fun p : n × n ↦ M p.1 p.2) i
  have h_coeff (i : ℕ) : Continuous fun M : Matrix n n F ↦ M.charpoly.coeff i :=
    ((MvPolynomial.continuous_eval _).comp (by fun_prop)).congr (h_eval i)
  simp only [Polynomial.ext_iff, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_eq (h_coeff i) continuous_const

variable [NormedField F]

open scoped Matrix.Norms.Operator in
/-- Over a complete normed field `GL_n` is open in the space of matrices. -/
lemma isOpenEmbedding_coe_generalLinearGroup [CompleteSpace F] :
    IsOpenEmbedding fun g : GL n F ↦ g.1 := by
  -- `Units.isOpenEmbedding_val` asks for completeness in the uniform structure of the norm.
  let _ : UniformSpace (Matrix n n F) := PseudoMetricSpace.toUniformSpace
  have : CompleteSpace (Matrix n n F) := Pi.complete _
  exact Units.isOpenEmbedding_val

/-- Over a complete normed field, let the idempotent matrices `e y` tend to the idempotent `e₀`
along a filter, and let `O` be a neighbourhood of `1` in `GL_n(F)`. Then eventually `e y` is
`g e₀ g⁻¹` for some `g ∈ O`. -/
lemma eventually_exists_semiconjBy_of_isIdempotentElem [CompleteSpace F] {Y : Type} {l : Filter Y}
    {e : Y → Matrix n n F} {e₀ : Matrix n n F} (h_lim : Tendsto e l (𝓝 e₀))
    (h_idem₀ : IsIdempotentElem e₀) (h_idem : ∀ᶠ y : Y in l, IsIdempotentElem (e y))
    {O : Set (GL n F)} (hO : O ∈ 𝓝 (1 : GL n F)) :
    ∀ᶠ y : Y in l, ∃ g ∈ O, SemiconjBy g.1 e₀ (e y) := by
  -- The matrix `e e₀ + (1 - e) (1 - e₀)` intertwines `e₀` and `e`, and tends to `1` as `e → e₀`.
  have h_tendsto : Tendsto (fun y : Y ↦ e y * e₀ + (1 - e y) * (1 - e₀)) l (𝓝 (1 : GL n F).1) := by
    simpa [h_idem₀.eq, h_idem₀.one_sub.eq] using
      (h_lim.mul_const e₀).add ((h_lim.const_sub 1).mul_const (1 - e₀))
  filter_upwards [h_idem, h_tendsto.eventually
    (isOpenEmbedding_coe_generalLinearGroup.image_mem_nhds.2 hO)] with y hy ⟨g, hg, hg_val⟩
  refine ⟨g, hg, ?_⟩
  calc g.1 * e₀ = e y * e₀ := by
        simp [hg_val, add_mul, mul_assoc, h_idem₀.eq, h_idem₀.one_sub_mul_self]
    _ = e y * g.1 := by simp [hg_val, mul_add, ← mul_assoc, hy.eq, hy.mul_one_sub_self]

end Topology

/-! ### Compact conjugators at the split place -/

section
open Matrix Multiplicative Set Metric
variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] (w : FinPlace E)

lemma exists_compact_radical_container {ε : Matrix n n (LocField w)} (hε : IsIdempotentElem ε)
    {S : Set (n → n → LocField w)} (hS : IsCompact S) :
    ∃ H : Subgroup (GL n (LocField w)), IsCompact (H : Set (GL n (LocField w))) ∧ H ≤ (radicalHom hε).range ∧
      ∀ A ∈ S, radicalHom hε (ofAdd A) ∈ H := by
  obtain ⟨R, hR, hball⟩ := hS.isBounded.subset_closedBall_lt 0 0
  let D := (IsUltrametricDist.closedBall_openAddSubgroup (n → n → LocField w) hR).toAddSubgroup
  let H := D.toSubgroup.map (radicalHom hε)
  refine ⟨H, ?_, Subgroup.map_le_range _ _, fun A hA ↦ ⟨ofAdd A, hball hA, rfl⟩⟩
  change IsCompact ((fun A : n → n → LocField w ↦ radicalHom hε (ofAdd A)) ''
    Metric.closedBall (0 : n → n → LocField w) R)
  exact (isCompact_closedBall (0 : n → n → LocField w) R).image ((continuous_radicalHom hε).comp continuous_ofAdd)

end

section Place

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : FinPlace E} (hw : w.IsSplit)

open New.TestFunction

/-- The embedding of `GL_n(E_w)` into `Gf E n` at the split place `w`, as a continuous
homomorphism. -/
noncomputable def atSplitContinuous : GL n (LocField w) →ₜ* Gf E n :=
  ⟨ofSplitPlace hw, continuous_ofSplitPlace hw⟩

lemma atSplitContinuous_apply (g : GL n (LocField w)) :
  atSplitContinuous hw g = ofSplitPlace hw g := rfl

/-- Let `y_w` be the component of `y` at the split place `w`. If `a⁻¹ y_w a = y_w b` in
`GL_n(E_w)`, then `a⁻¹ y a = y b` with `a` and `b` embedded at `w` (by `ofSplitPlace`). -/
lemma ofSplitPlace_conj_eq_mul {y : Gf E n} {a b : GL n (LocField w)}
    (h_semiconj : SemiconjBy a (y.atPlace w * b) (y.atPlace w)) :
    (ofSplitPlace hw a)⁻¹ * y * ofSplitPlace hw a = y * ofSplitPlace hw b := by
  set g : GL n (LocField w) := y.atPlace w with hg
  set c : Gf E n := y * (ofSplitPlace hw g)⁻¹ with hc
  have hc_trivial : c ∈ Gf.trivialOn n {w} :=
    Gf.mem_trivialOn.2 <| by simp [hc, hg, atPlace_ofSplitPlace]
  have h_comm : Commute (ofSplitPlace hw a⁻¹) c :=
    Gf.commute_supportedOn_trivialOn (ofSplitPlace_mem_supportedOn hw a⁻¹) hc_trivial
  have hy : y = c * ofSplitPlace hw g := (inv_mul_cancel_right y _).symm
  calc (ofSplitPlace hw a)⁻¹ * y * ofSplitPlace hw a = c * ofSplitPlace hw (a⁻¹ * (g * a)) := by
        rw [hy, ← map_inv, ← mul_assoc, h_comm.eq, map_mul, map_mul, mul_assoc, mul_assoc]
    _ = y * ofSplitPlace hw b := by
        rw [← h_semiconj.eq, inv_mul_cancel_left, map_mul, ← mul_assoc, ← hy]

variable (n) in
/-- The elements of `Gf E n` whose component at `w` has characteristic polynomial `P`. -/
def charpolyLocus (P : (LocField w)[X]) : Set (Gf E n) :=
  {y : Gf E n | (y.atPlace w : Matrix n n (LocField w)).charpoly = P}

/-- An element lies in `charpolyLocus n P` exactly if its component at `w` has the characteristic
polynomial `P`. -/
lemma mem_charpolyLocus {P : (LocField w)[X]} {y : Gf E n} :
    y ∈ charpolyLocus n P ↔ (y.atPlace w : Matrix n n (LocField w)).charpoly = P :=
  Iff.rfl

/-- For `g` embedded at `w` and a polynomial `p`, the matrix `g` conjugates `p((g⁻¹ x g)_w)` to
`p(x_w)`. -/
lemma semiconjBy_aeval_atPlace_conj (g : GL n (LocField w)) (x : Gf E n) (p : (LocField w)[X]) :
    SemiconjBy g.1 (aeval (((ofSplitPlace hw g)⁻¹ * x * ofSplitPlace hw g).atPlace w).1 p)
      (aeval (x.atPlace w).1 p) :=
  aeval_semiconj (by simp [atPlace_ofSplitPlace, ← mul_assoc]) p

lemma continuous_aeval_atPlace (p : (LocField w)[X]) :
    Continuous fun y : Gf E n ↦ aeval (y.atPlace w).1 p :=
  p.continuous_aeval.comp (Units.continuous_val.comp (Gf.continuous_atPlace w))

local notation "M" => Matrix n n (LocField w)
local notation "L" => GL n (LocField w)

open Set

/-- Conjugation carries the primary plane by the inverse group action. -/
lemma primary_plane_conj (p : (LocField w)[X]) (k : L) (y : Gf E n) :
    columnSpace (aeval ((((ofSplitPlace hw k)⁻¹ * y * ofSplitPlace hw k).atPlace w).1) p) =
      k⁻¹ • columnSpace (aeval (y.atPlace w).1 p) := by
  apply columnSpace_eq_smul k⁻¹ k⁻¹
  have h := (semiconjBy_aeval_atPlace_conj hw k y p).eq
  apply (Units.mul_right_inj k).mp
  simpa [mul_assoc] using congrArg (· * (↑k⁻¹ : M)) h

/-- One compact radical subgroup suffices for all cuspidal witnesses on the base fibre. -/
lemma exists_primary_fibre_mean {ε : M} (hε : IsIdempotentElem ε)
    {A B u v : (LocField w)[X]} (huv : u * A + v * B = 1) {ι : Type} [Fintype ι] [Nonempty ι]
    (κ : ι → Multiplicative M) (f : TestFunction (Gf E n))
    (hc : ∀ x, ∑ i, f.1 (x * ofSplitPlace hw (radicalHom hε (κ i))) = 0) :
    ∃ H : Subgroup L, ∃ _hH : CompactSpace H, H ≤ (radicalHom hε).range ∧
      ∀ y ∈ charpolyLocus n (A * B),
        columnSpace (aeval (y.atPlace w).1 (v * B)) = columnSpace ε →
        (compactMean (conjugate (atSplitContinuous hw)) H f).1 y = 0 := by
  let p := v * B
  let r (i : ι) := radicalHom hε (κ i)
  let D (i : ι) (y : Gf E n) := aeval ((y.atPlace w).1 * (r i).1) p - aeval (y.atPlace w).1 p
  have hD (i : ι) : Continuous (D i) :=
    (p.continuous_aeval.comp ((Units.continuous_val.comp (Gf.continuous_atPlace w)).mul
      continuous_const)).sub (continuous_aeval_atPlace p)
  let S : Set M := ⋃ i, D i '' tsupport f.1
  have hS : IsCompact S := isCompact_iUnion fun i ↦ (New.TestFunction.hasCompactSupport f).isCompact.image (hD i)
  obtain ⟨H, hH, hRad, hContains⟩ := exists_compact_radical_container w hε (S := S) hS
  let : CompactSpace H := isCompact_iff_compactSpace.1 hH
  refine ⟨H, inferInstance, hRad, fun y hy hplane ↦ ?_⟩
  let Y : Set (Gf E n) := {x | x ∈ charpolyLocus n (A * B) ∧
    columnSpace (aeval (x.atPlace w).1 p) = columnSpace ε}
  apply compactMean_zero_on_cuspidal_fibre (atSplitContinuous hw) (Y := Y) (r := r)
    (f := f) (H := H) _ hc _ _ ⟨hy, hplane⟩
  · intro h hh i
    obtain ⟨Z, rfl⟩ := hRad hh
    exact (Commute.all Z (κ i)).map (radicalHom hε)
  · rintro h hh x ⟨hpoly, hplane⟩
    refine ⟨?_, ?_⟩
    · simpa [mem_charpolyLocus, atSplitContinuous_apply, atPlace_ofSplitPlace, charpoly_units_conj'] using hpoly
    · rw [atSplitContinuous_apply, primary_plane_conj hw, hplane]
      exact columnSpace_radical_fixed hε (hRad (inv_mem hh))
  · rintro x ⟨hpoly, hplane⟩ hfx i
    let g : L := x.atPlace w
    change columnSpace (aeval g.1 p) = columnSpace ε at hplane
    have he : IsIdempotentElem (aeval g.1 p) := isIdempotentElem_aeval_of_charpoly_eq huv hpoly
    have hd := hContains (D i x) (mem_iUnion.2 ⟨i, x, subset_tsupport _ hfx, rfl⟩)
    refine ⟨_, hd, ofSplitPlace_conj_eq_mul hw ?_⟩
    exact semiconjBy_radicalHom_aeval_sub (g := g) (x := g * r i) (p := p) hε
      (mul_eq_of_columnSpace_eq hε hplane) (mul_eq_of_columnSpace_eq he hplane.symm)
      1 (κ i) (by rw [map_one, one_mul])

/-- A compact set away from the base fibre misses a radical-stable patch with open stabilizer. -/
lemma primary_patch (hw : w.IsSplit) {ε : M} (hε : IsIdempotentElem ε) {A B u v : (LocField w)[X]}
    (huv : u * A + v * B = 1) {H : Subgroup L} (hH : IsCompact (H : Set L)) (hRad : H ≤ (radicalHom hε).range)
    {D : Set (Gf E n)} (hD : IsCompact D) (hpoly : D ⊆ charpolyLocus n (A * B))
    (hbase : ∀ y ∈ D, columnSpace (aeval (y.atPlace w).1 (v * B)) ≠ columnSpace ε) :
    ∃ U : Set (Set M), columnSpace ε ∈ U ∧ H ≤ MulAction.stabilizer L U ∧
      IsOpen (MulAction.stabilizer L U : Set L) ∧
      ∀ y ∈ D, columnSpace (aeval (y.atPlace w).1 (v * B)) ∉ U := by
  let e (y : Gf E n) := aeval (y.atPlace w).1 (v * B)
  let b (k : L) := k.1 * ε * (k⁻¹).1
  have hb (k : L) : IsIdempotentElem (b k) := by
    show (k.1 * ε * (k⁻¹).1) * (k.1 * ε * (k⁻¹).1) = _
    simp [b, mul_assoc, ← mul_assoc ε ε, hε.eq]
  have hcol (k : L) : columnSpace (b k) = k • columnSpace ε :=
    columnSpace_eq_smul k k (by simp [b, mul_assoc])
  let R : Set (L × Gf E n) := {z | b z.1 * e z.2 = e z.2 ∧ e z.2 * b z.1 = b z.1}
  have he : Continuous e := continuous_aeval_atPlace _
  have hb_cont : Continuous b := by dsimp [b]; fun_prop
  have hclosed : IsClosed R := (isClosed_eq ((hb_cont.comp continuous_fst).mul (he.comp continuous_snd))
    (he.comp continuous_snd)).inter (isClosed_eq ((he.comp continuous_snd).mul (hb_cont.comp continuous_fst))
      (hb_cont.comp continuous_fst))
  have hiff (k : L) (y : Gf E n) (hy : y ∈ D) : (k, y) ∈ R ↔ columnSpace (e y) = k • columnSpace ε := by
    rw [← hcol k, columnSpace_eq_iff_products (isIdempotentElem_aeval_of_charpoly_eq huv (hpoly hy)) (hb k)]
    rfl
  obtain ⟨V, W, hV, _, hHV, hDW, hVW⟩ :=
    generalized_tube_lemma hH hD hclosed.isOpen_compl (show (H : Set L) ×ˢ D ⊆ Rᶜ by
      rintro ⟨k, y⟩ ⟨hk, hy⟩ hr
      exact hbase y hy (((hiff k y hy).1 hr).trans (columnSpace_radical_fixed hε (hRad hk))))
  let : NonarchimedeanGroup L := by
    refine { is_nonarchimedean := ?_ }
    intro V hV
    obtain ⟨J, hJ⟩ := NonarchimedeanGroup.is_nonarchimedean _
      (((Gf.continuous_atPlace (n := n) w).tendsto' 1 1 (map_one _)) hV)
    exact ⟨J.comap (ofSplitPlace hw) (continuous_ofSplitPlace hw), fun k hk ↦ by
      have hmem : ((ofSplitPlace hw k : Gf E n).atPlace w) ∈ V := hJ hk
      simpa only [atPlace_ofSplitPlace] using hmem⟩
  obtain ⟨U, hU, hUV, hHU, hstab⟩ := exists_plane_patch (P := columnSpace ε) hV hHV hH
    (isCompact_localIntGL w) (isOpen_localIntGL w)
  refine ⟨U, hU, hHU, hstab,?_⟩
  rintro y hy hu
  obtain ⟨k, hk, hky⟩ := hUV hu
  exact hVW ⟨hk, hDW hy⟩ ((hiff k y hy).2 hky.symm)

/-- A patch with open stabilizer pulls back to a clopen subset of the characteristic-polynomial locus. -/
lemma isClopen_primary_patch {A B u v : (LocField w)[X]} (huv : u * A + v * B = 1)
    {U : Set (Set M)} (hU : IsOpen (MulAction.stabilizer L U : Set L)) :
    IsClopen {y : charpolyLocus n (A * B) | columnSpace (aeval (y.1.atPlace w).1 (v * B)) ∈ U} := by
  let e (y : charpolyLocus n (A * B)) := aeval (y.1.atPlace w).1 (v * B)
  have he (y : charpolyLocus n (A * B)) := isIdempotentElem_aeval_of_charpoly_eq huv y.2
  have step (y : charpolyLocus n (A * B)) : ∀ᶠ z in 𝓝 y, columnSpace (e z) ∈ U ↔ columnSpace (e y) ∈ U := by
    have ht : Tendsto e (𝓝 y) (𝓝 (e y)) := ((continuous_aeval_atPlace (v * B)).comp continuous_subtype_val).tendsto y
    filter_upwards [eventually_exists_semiconjBy_of_isIdempotentElem ht (he y) (Eventually.of_forall he)
      (hU.mem_nhds (MulAction.stabilizer L U).one_mem)] with z ⟨k, hk, hcomm⟩
    rw [columnSpace_eq_smul k k hcomm.eq.symm]
    exact (MulAction.mem_stabilizer_set.1 hk _)
  constructor
  · apply isOpen_compl_iff.1
    exact isOpen_iff_mem_nhds.2 fun y hy ↦ (step y).mono fun z hz hm ↦ hy (hz.1 hm)
  · exact isOpen_iff_mem_nhds.2 fun y hy ↦ (step y).mono fun z hz ↦ hz.2 hy

variable {A B : (LocField w)[X]}

/-- **Coprime factors.** Let `A, B` be coprime non-units of `E_w[X]` for a split place `w`, and let
`I` be a linear form on the test functions on the finite adelic group `Gf E n` that is invariant
under conjugation (`translate (g, g) f` is `x ↦ f (g⁻¹ x g)`) and depends only on the restriction to
the set of elements with characteristic polynomial `A B` at `w`. Then `I` kills every `φ` that is
cuspidal at `w`, that is, whose sums of translates over the unipotent radicals of the proper
coordinate parabolic subgroups over the residue field at `w` vanish. -/
theorem eq_zero_of_coprime_factors (hAB : IsCoprime A B) (hA : ¬IsUnit A) (hB : ¬IsUnit B)
    (I : TestFunction (Gf E n) →ₗ[ℂ] ℂ)
    (h_conj : ∀ (g : Gf E n) (f : TestFunction (Gf E n)), I (translate (g, g) f) = I f)
    (h_supp : ∀ f : TestFunction (Gf E n),
      (∀ y : Gf E n, (y.atPlace w).1.charpoly = A * B → f.1 y = 0) → I f = 0)
    {φ : TestFunction (Gf E n)} (hφ : IsCuspidalAt hw φ) : I φ = 0 := by
  obtain ⟨u, v, huv⟩ := hAB
  have hI : IsInvariantDistribution (atSplitContinuous hw) (charpolyLocus n (A * B)) I :=
    { map_conjugate := fun g ↦ h_conj (ofSplitPlace hw g), eq_zero := h_supp }
  obtain h_empty | ⟨y₀, hy₀⟩ := (charpolyLocus n (A * B)).eq_empty_or_nonempty
  · exact hI.eq_zero φ (by simp [h_empty])
  obtain ⟨T, hT_empty, hT_univ, hT_card⟩ := exists_finset_card_eq_natDegree hA hB hy₀
  obtain ⟨ι, _, _, κ, hκ⟩ := hφ.exists_sum_translate_eq_zero hT_empty hT_univ
  -- Replace `φ` by the mean `ψ` of its conjugates under `GL_n(O_w)`.
  set ψ : TestFunction (Gf E n) := compactMean (conjugate (atSplitContinuous hw)) (localIntGL n w) φ
  have h_sum (x : Gf E n) :
      ∑ i : ι, ψ.1 (x * ofSplitPlace hw (radicalHom (isIdempotentElem_coordProjector T) (κ i))) =
        0 :=
    sum_compactMean_conjugate_eq_zero (j := atSplitContinuous hw) hκ x

  classical
  let C := charpolyLocus n (A * B)
  let ε : Matrix n n (LocField w) := coordProjector T
  let P := columnSpace ε
  let e (y : Gf E n) := aeval (y.atPlace w).1 (v * B)
  let W (y : Gf E n) := columnSpace (e y)
  have hε : IsIdempotentElem ε := isIdempotentElem_coordProjector T
  have hC : IsClosed C := (isClosed_setOf_charpoly_eq (A * B)).preimage
    (Units.continuous_val.comp (Gf.continuous_atPlace w))
  have hc (k : GL n (LocField w)) (x : Gf E n) (hx : x ∈ C) :
      (ofSplitPlace hw k)⁻¹ * x * ofSplitPlace hw k ∈ C := by
    simpa [C, mem_charpolyLocus, atPlace_ofSplitPlace, charpoly_units_conj'] using hx
  obtain ⟨H, hH, hRad, hzero⟩ := exists_primary_fibre_mean hw hε huv κ ψ h_sum
  let : CompactSpace H := hH
  let F := compactMean (conjugate (atSplitContinuous hw)) H ψ
  let D := C ∩ Function.support F.1
  have hD : IsCompact D :=
    ((hasCompactSupport F).isCompact.of_isClosed_subset
      ((isLocallyConstant F).isOpen_fiber 0).isClosed_compl (subset_tsupport _)).inter_left hC
  obtain ⟨U, hp, hHU, hu, hav⟩ := primary_patch hw hε huv (isCompact_iff_compactSpace.2 hH)
    hRad hD inter_subset_left (fun y hy hh ↦ hy.2 (hzero y hy.1 hh))
  have hrel := isClopen_primary_patch huv hu
  have hpres (k : H) (x : Gf E n) : W ((ofSplitPlace hw k)⁻¹ * x * ofSplitPlace hw k) ∈ U ↔ W x ∈ U := by
    rw [show W ((ofSplitPlace hw k)⁻¹ * x * ofSplitPlace hw k) = k.1⁻¹ • W x from
      primary_plane_conj hw _ _ _]
    exact MulAction.mem_stabilizer_set.1 (hHU (H.inv_mem k.2)) _
  obtain ⟨g, hg, hcut⟩ := hI.zero_of_mask (atSplitContinuous hw) hC hrel
    (H := H) (f := ψ) (fun k _ x hx ↦ hc k x hx) (fun k hk x ↦ hpres ⟨k, hk⟩ x)
    (fun y hy ↦ by_contra fun hn ↦ hav y ⟨y.2, hn⟩ hy)
  have hz : I ψ = 0 := by
    apply hI.eq_zero_of_plane_cut (atSplitContinuous hw) hg (K := localIntGL n w) (W := W) hp
    · intro x hx
      obtain ⟨k, hk, heq⟩ := exists_columnSpace_eq_smul_coordProjector (isValuationPair_valuationSubring (LocInt w))
        (e x) (hT_card.trans (rank_aeval_eq_natDegree huv hx).symm)
      exact ⟨⟨k, hk⟩, heq⟩
    · exact hu.preimage continuous_subtype_val
    · exact fun k x ↦ congrFun (congrArg Subtype.val
        (apply_compactMean (ρ := conjugate (atSplitContinuous hw)) k.2 φ)) x
    · exact fun k x hx ↦ hc k x hx
    · exact fun k x _ ↦ primary_plane_conj hw _ _ _
    · exact fun x hx ↦ hcut ⟨x, hx⟩
  rwa [hI.map_compactMean] at hz

end Place

end New
