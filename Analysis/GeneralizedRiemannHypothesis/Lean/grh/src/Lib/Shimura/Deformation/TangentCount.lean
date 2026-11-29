import Lib.Shimura.CongruenceRelation.KernelReduction

/-!
# Counting w-torsion points bounds a space of natural semilinear functions by n − 1

`x` is a `k`-point of a family of abelian schemes with `𝓞 E`-action (`New.ThetaObject`).
`x.groupScheme` is its abelian variety, `x.baseHom : 𝓞 E → k` is the structure map and `w` its
kernel. A morphism `specOver k C ⟶ x.groupScheme` is a `C`-point, and `placeTorsion x C` is the
`𝓞 E`-module of the `C`-points killed by `w`; `placeTorsionMap ψ` carries such points along
`ψ : C → C'`, composing with `specOver.map ψ`. The main result is
`New.Variety.finrank_le_of_placeTorsion`; there `n = Fintype.card D.Index`.

## Relation to the literature

Known; see `Lib.Shimura.Deformation.TangentBound` for sources.
-/

namespace New.Variety

open Algebra Polynomial AlgebraicGeometry CategoryTheory Fintype IsAlgClosed LinearMap minpoly
  specOver Module Submodule RingHom TrivSqZeroExt Ideal Quotient FiniteField IsLocalRing
  CartesianMonoidalCategory

variable {E : Type} [Field E] [CMBase E] {D : PEL E}
  {k : Type} [Field k] [IsAlgClosed k]
  {Z : Scheme} {σ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {Y : ThetaFamily D Z σ} {x : ThetaObject Y (Spec ⟨k⟩)}

attribute [local instance low] Fintype.ofFinite in
/-- If x ↦ x^i, for a natural number i, is F-linear on an algebraically closed extension k of a
finite field F, then i is a power of |F|. -/
lemma mem_powers_card_of_isLinearMap_pow (F : Type*) {i : ℕ} [Field F] [Finite F] [Algebra F k]
    (h_lin : IsLinearMap F fun a : k ↦ a ^ i) :
    i ∈ Submonoid.powers (Nat.card F) := by
  -- Let `q = card F`. The fixed points of the `F`-linear map `x ↦ x ^ (q * i)` are the `q * i`
  -- roots of a separable polynomial, and a finite `F`-space has a power of `q` elements.
  let P : F[X] := X ^ (Fintype.card F * i) - X
  have h_sep : P.Separable := galois_poly_separable _ _ (ringChar.dvd (by simp))
  -- `x ↦ x ^ i` sends `0` to `0`, so `i ≠ 0`, and `card F > 1`.
  have h_ne : Fintype.card F * i ≠ 0 ∧ Fintype.card F * i ≠ 1 := by
    simpa [one_lt_card.ne'] using h_lin.map_zero
  have h_two : 2 ≤ Fintype.card F * i := (Nat.two_le_iff _).mpr h_ne
  let Φ : k →ₗ[F] k := h_lin.mk' _ ∘ₗ frobeniusAlgHom F k
  -- the fixed points of `Φ` are the roots of `P`
  have h_roots : rootSet P k = (Φ.fixedSubmodule : Set k) := by
    simp [Φ, P, Set.ext_iff, mem_rootSet, h_sep.ne_zero, sub_eq_zero, ← pow_mul]
  let V : Submodule F k := Φ.fixedSubmodule.copy (rootSet P k) h_roots
  let V_fintype : Fintype V := rootSetFintype _ k
  have h_card : Fintype.card F * i = Fintype.card F ^ finrank F V := calc
    _ = P.natDegree := (X_pow_card_sub_X_natDegree_eq F h_two).symm
    _ = Fintype.card V := (card_rootSet_eq_natDegree h_sep (splits _)).symm
    _ = _ := card_eq_pow_finrank
  -- The exponent is not `0`, so one factor `q` cancels.
  have h_pos : finrank F V ≠ 0 := fun h_zero ↦ by simp [h_card, h_zero] at h_two
  have h_pow : Fintype.card F * Fintype.card F ^ (finrank F V - 1) = Fintype.card F * i :=
    (mul_pow_sub_one h_pos _).trans h_card.symm
  exact ⟨finrank F V - 1, by simpa using h_pow⟩

/-- Suppose that the kernel of `x.baseHom` contains some `p ≠ 0`. Then `placeTorsion x k` is finite,
and there is a local ring `B` (that of the finite group scheme `placeTorsion x` at the origin) with
a universal point `u`: a homomorphism out of `B` is determined by the image of `u`, and every point
with values in a local ring `C` that reduces to `0` along some `C → k` is such an image. -/
lemma exists_local_universal_point {p : NumberField.RingOfIntegers E} (hp : x.baseHom p = 0)
    (hp₀ : p ≠ 0) :
    _root_.Finite (placeTorsion x k) ∧
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : IsLocalRing B) (u : placeTorsion x B),
      (∀ {C : Type} [CommRing C] [Algebra k C],
        Function.Injective fun ψ : B →ₐ[k] C ↦ placeTorsionMap ψ u) ∧
      ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (π : C →ₐ[k] k)
          (y : placeTorsion x C),
        placeTorsionMap π y = 0 → ∃ ψ : B →ₐ[k] C, placeTorsionMap ψ u = y := by
  -- With `ker x.baseHom = (p, c)` the points form the kernel of the finite map `κ = (p, c)`.
  obtain ⟨c, hc⟩ := IsDedekindDomain.exists_eq_span_pair (mem_ker.mpr hp) hp₀
  let κ : x.groupScheme ⟶ MonoidalCategoryStruct.tensorObj x.groupScheme x.groupScheme :=
    lift (p • 𝟙 x.groupScheme) (c • 𝟙 x.groupScheme)
  have hκ_fin : IsFinite κ.left := by
    -- `κ` followed by the first projection is `p • 𝟙`, which is finite.
    have : IsFinite (κ.left ≫ (fst x.groupScheme x.groupScheme).left) := by
      simpa only [κ, ← Over.comp_left, lift_fst] using
        (x.isIsogeny_smul_id hp₀).toIsFinite
    exact IsFinite.of_comp κ.left (fst x.groupScheme x.groupScheme).left
  have hκ {C : Type} [CommRing C] [Algebra k C] {y : specOver k C ⟶ x.groupScheme} :
      y ∈ placeTorsion x C ↔ y ≫ κ = 0 := by
    simp [κ, placeTorsion, hc, CartesianMonoidalCategory.hom_ext_iff,
      ← torsionBySet_eq_torsionBySet_span]
  -- The kernel of `κ` is a closed subscheme `ι : Spec Γ ⟶ x.groupScheme` with `Γ` finite over `k`.
  obtain ⟨Γ, ι, _, -, _, hι, h_lift⟩ := exists_finite_kernel_ring hκ_fin
  let u₀ : placeTorsion x Γ := ⟨ι, hκ.mpr hι⟩
  -- The points with values in `C` are the algebra maps `Γ → C`.
  have h_bij (C : Type) [CommRing C] [Algebra k C] :
      Function.Bijective fun ψ : Γ →ₐ[k] C ↦ placeTorsionMap ψ u₀ := by
    constructor
    · -- `ι` is a monomorphism and `specOver.map` is injective
      intro ψ₁ ψ₂ h_eq
      have h_val : specOver.map ψ₁ ≫ ι = specOver.map ψ₂ ≫ ι := congrArg Subtype.val h_eq
      exact map_bijective.injective ((Over.mono_of_mono_left ι).right_cancellation _ _ h_val)
    · -- a point killed by `κ` factors through `ι`
      intro y
      obtain ⟨ψ, hψ⟩ := map_bijective.surjective.exists.mp (h_lift _ (hκ.mp y.prop))
      exact ⟨ψ, Subtype.ext hψ⟩
  -- Localize `Γ` at the origin `o`.
  obtain ⟨o, ho : placeTorsionMap o u₀ = 0⟩ := (h_bij k).surjective 0
  let B : Type := Localization.AtPrime (comap o ⊥)
  -- A map out of `B` is determined by its restriction to `Γ`.
  have h_inj_B {C : Type} [CommRing C] [Algebra k C] :
      Function.Injective fun ψ : B →ₐ[k] C ↦
        placeTorsionMap ψ (placeTorsionMap (algHom k Γ B) u₀) := by
    intro ψ₁ ψ₂ h_eq
    have h_comp : placeTorsionMap (ψ₁.comp (algHom k Γ B)) u₀ =
        placeTorsionMap (ψ₂.comp (algHom k Γ B)) u₀ := by simpa using h_eq
    exact Localization.algHom_ext _ ((h_bij _).injective h_comp)
  refine ⟨.of_surjective _ (h_bij k).surjective, B, _, _, inferInstance,
    placeTorsionMap (algHom k Γ B) u₀, fun h_eq ↦ h_inj_B h_eq, fun π y hy ↦ ?_⟩
  obtain ⟨ψ, rfl : placeTorsionMap ψ u₀ = y⟩ := (h_bij _).surjective y
  -- As `π ∘ ψ = o`, the map `ψ` sends elements outside the kernel of `o` to units.
  have hψ : π.comp ψ = o := (h_bij k).injective (by simp [ho, hy])
  have hπ_surj : Function.Surjective π.toRingHom := fun c ↦ ⟨_, π.commutes c⟩
  have h_unit (g : primeCompl (Ideal.comap o ⊥)) : IsUnit (ψ g) := by
    have h_ne : π (ψ g) ≠ 0 := (AlgHom.congr_fun hψ g).trans_ne g.prop
    exact (IsLocalHom.of_surjective π.toRingHom hπ_surj).map_nonunit _ h_ne.isUnit
  refine ⟨IsLocalization.liftAlgHom h_unit, ?_⟩
  rw [← placeTorsionMap_comp]
  congr with g
  exact IsLocalization.lift_eq h_unit g

/-- A nilpotent generator of the augmentation ideal gives a truncated power basis. -/
lemma exists_powerBasis_of_parameter {B : Type*} [CommRing B] [Algebra k B] (z : B →ₐ[k] k)
    {τ : B} {N : ℕ} (hN : τ ^ N = 0) (h_dvd : ∀ b : B, z b = 0 → τ ∣ b) :
    ∃ pb : PowerBasis k B, pb.gen = τ ∧ minpoly k τ = X ^ pb.dim := by
  -- Descending induction: write `b = τ * d + z b`.
  have h_desc (m : ℕ) (h_mem : ∀ b : B, τ ^ m * b ∈ k[τ]) : k[τ] = ⊤ := by
    induction m with
    | zero => simpa [SetLike.ext_iff] using h_mem
    | succ m ih =>
      refine ih fun b ↦ ?_
      obtain ⟨d, hd⟩ := h_dvd (b - z b • 1) (by simp)
      rw [eq_add_of_sub_eq hd]
      simp [mul_add, ← mul_assoc, ← pow_succ, add_mem_cancel_left, h_mem, Subalgebra.smul_mem,
        pow_mem]
  have h_top : k[τ] = ⊤ := h_desc N (by simp [hN])
  obtain ⟨m, -, hm⟩ := (dvd_prime_pow prime_X N).mp (minpoly.dvd k τ (by simp [hN]))
  have hi : IsIntegral k τ := minpoly.ne_zero_iff.mp (by simp [hm.eq_zero_iff])
  have hmin := Polynomial.eq_of_monic_of_associated (minpoly.monic hi) (monic_X_pow m) hm
  refine ⟨PowerBasis.ofAdjoinEqTop hi h_top, rfl, ?_⟩
  simp [PowerBasis.ofAdjoinEqTop_dim, hmin]

section
variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

/-- The ith coordinate on a truncated power basis is the residue of a cofactor of τ^i. -/
lemma coord_mul_gen_pow (pb : PowerBasis K B) (z : B →ₐ[K] K)
    (ht : z pb.gen = 0) (hd : pb.gen ^ pb.dim = 0) (i : Fin pb.dim) (b : B) :
    pb.basis.coord i (pb.gen ^ (i : ℕ) * b) = z b := by
  have he : (pb.basis.coord i).comp (mulLeft K (pb.gen ^ (i : ℕ))) = z.toLinearMap := by
    apply pb.basis.ext
    intro j
    change pb.basis.coord i (pb.gen ^ (i : ℕ) * pb.basis j) = z (pb.basis j)
    simp only [pb.coe_basis, ← pow_add, map_pow, ht]
    by_cases hj : (j : ℕ) = 0
    · simp only [hj, add_zero, pow_zero]
      rw [← pb.basis_eq_pow i, Basis.coord_apply, Basis.repr_self_apply]
      simp
    · rw [zero_pow hj]
      by_cases hij : (i : ℕ) + j < pb.dim
      · rw [← pb.basis_eq_pow ⟨(i : ℕ) + j, hij⟩]
        have hne : (⟨(i : ℕ) + j, hij⟩ : Fin pb.dim) ≠ i := by
          intro he
          have he' := congrArg Fin.val he
          simp at he'
          omega
        rw [Basis.coord_apply, Basis.repr_self_apply]
        simp [hne]
      · rw [pow_eq_zero_of_le (Nat.le_of_not_gt hij) hd, map_zero]
  exact LinearMap.congr_fun he b

/-- A nonzero element has a first nonzero power-basis coordinate, and is divisible by that power of the generator. -/
lemma exists_first_power (pb : PowerBasis K B) {v : B} (hv : v ≠ 0) :
    ∃ (i : Fin pb.dim) (g : B), v = pb.gen ^ (i : ℕ) * g ∧ pb.basis.coord i v ≠ 0 := by
  classical
  let S := (pb.basis.repr v).support
  have hs : S.Nonempty := Finsupp.support_nonempty_iff.mpr (by simpa using hv)
  let i := S.min' hs
  have hi : i ∈ S := S.min'_mem hs
  have hd : pb.gen ^ (i : ℕ) ∣ v := by
    rw [← pb.basis.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.dvd_sum fun j hj ↦ ?_
    rw [Algebra.smul_def, pb.basis_eq_pow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (S.min'_le _ hj)) _
  obtain ⟨g, hg⟩ := hd
  exact ⟨i, g, hg, Finsupp.mem_support_iff.mp hi⟩

end

/-- Facts on a `k`-algebra `B` with a point `u` of `placeTorsion x`, a map `s : B → k[ε]` and
an element `τ`, relative to a line `L` of tangent vectors of `x.groupScheme` at `0`: `u` is
universal (as in `exists_local_universal_point`), `s` sends `u` to `L 1`, and `τ` is a nilpotent
local parameter of `B` that `s` sends to a nonzero multiple of `ε`. -/
structure IsLocalParameter (L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)) (N : ℕ)
    {B : Type} [CommRing B] [Algebra k B] (u : placeTorsion x B) (s : B →ₐ[k] TrivSqZeroExt k k)
    (τ : B) : Prop where
  /-- A homomorphism out of `B` is determined by the image of `u`. -/
  injective : ∀ {C : Type} [CommRing C] [Algebra k C],
    Function.Injective fun ψ : B →ₐ[k] C ↦ placeTorsionMap ψ u
  /-- A point over a local `C` that reduces to `0` along `π : C → k` is an image of `u`. -/
  exists_map_eq : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (π : C →ₐ[k] k)
    (y : placeTorsion x C), placeTorsionMap π y = 0 → ∃ ψ : B →ₐ[k] C, placeTorsionMap ψ u = y
  /-- `s` sends `u` to the tangent vector `L 1`. -/
  val_eq : (placeTorsionMap s u).val = L 1
  /-- Scaling `ε` by `a` then sends `u` to `L a`. -/
  val_map_eq : ∀ a : k,
    (placeTorsionMap (TrivSqZeroExt.map (a • LinearMap.id)) (placeTorsionMap s u)).val = L a
  /-- `s τ` has no constant term. -/
  fst_eq_zero : (s τ).fst = 0
  /-- `s τ` has a nonzero `ε`-term. -/
  snd_ne_zero : (s τ).snd ≠ 0
  /-- `τ` is nilpotent of order at most `N`. -/
  pow_eq_zero : τ ^ N = 0
  /-- `τ` divides every element of `B` that `s` sends to a multiple of `ε`. -/
  dvd_of_fst_eq_zero : ∀ b : B, (s b).fst = 0 → τ ∣ b
  /-- The coordinate τ identifies B with the truncated polynomial algebra. -/
  powerBasis : ∃ pb : PowerBasis k B, pb.gen = τ ∧ minpoly k τ = X ^ pb.dim

/-- Let `ker x.baseHom` contain `p ≠ 0`, and let `L` be a line of tangent vectors of `x.groupScheme`
at `0` (`L 1 ≠ 0`, each `L m` reduces to `0`) on which `𝓞 E` acts through `x.baseHom`, scaled by
the maps `ε ↦ m ε`. Let `ν` map a type `T` to the `k`-points of `placeTorsion x` such that every
point `z` over a local `k`-algebra with a `k`-point `π` has a parameter `t` with `π t = 0` and
`t ^ N = 0`, `N` the size of the fibre of `ν` over the reduction of `z`, and with `z` zero
modulo `t` when its reduction is `0` (`h_param`). Then some local `k`-algebra `B`, point `u`, map
`s : B → k[ε]` and element `τ` satisfy `IsLocalParameter` for `L` and the fibre of `ν` over `0`. -/
lemma exists_isLocalParameter {p : NumberField.RingOfIntegers E} (hp : x.baseHom p = 0)
    (hp₀ : p ≠ 0) {L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)} (hL_ne : L 1 ≠ 0)
    (hL_fst : ∀ m : k, specOver.map (fstHom k k k) ≫ L m = 0)
    (hL_smul : ∀ (a : NumberField.RingOfIntegers E) (m : k),
      a • L m = L (((algebraMap k k).comp x.baseHom) a * m))
    (hL_map : ∀ m : k,
      specOver.map (AlgHom.restrictScalars k (TrivSqZeroExt.map (m • LinearMap.id))) ≫ L 1 = L m)
    {T : Type} (ν : T → placeTorsion x k)
    (h_param : ∀ (B : Type) [CommRing B] [IsLocalRing B] [Algebra k B] (z : placeTorsion x B)
      (π : B →ₐ[k] k), ∃ t : B, π t = 0 ∧ t ^ Nat.card {t' : T // ν t' = placeTorsionMap π z} = 0 ∧
        (placeTorsionMap π z = 0 → ∀ (C : Type) [CommRing C] [Algebra k C] (G : B →ₐ[k] C),
          G t = 0 → placeTorsionMap G z = 0)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : IsLocalRing B) (u : placeTorsion x B)
      (s : B →ₐ[k] TrivSqZeroExt k k) (τ : B),
      IsLocalParameter L (Nat.card {t' : T // ν t' = 0}) u s τ := by
  obtain ⟨-, B, _, _, _, u, h_inj, h_fac⟩ := exists_local_universal_point hp hp₀
  -- The tangent vector `L 1` is given by `s : B → k[ε]`, and `z` is the origin.
  have hL_mem : L 1 ∈ placeTorsion x (TrivSqZeroExt k k) := by simp +contextual [hL_smul]
  obtain ⟨s, hs⟩ : ∃ s : B →ₐ[k] TrivSqZeroExt k k, (placeTorsionMap s u).val = L 1 :=
    (h_fac _ ⟨L 1, hL_mem⟩ (Subtype.ext (hL_fst 1))).imp fun _ ↦ congrArg Subtype.val
  have hs_map (a : k) :
      (placeTorsionMap (TrivSqZeroExt.map (a • .id)) (placeTorsionMap s u)).val = L a := by
    rw [← hL_map a, ← hs]; rfl
  let z : B →ₐ[k] k := (fstHom k k k).comp s
  have h_fst_u : specOver.map (fstHom k k k) ≫ (placeTorsionMap s u).val = 0 := by rw [hs, hL_fst]
  have hz : placeTorsionMap z u = 0 := (placeTorsionMap_comp ..).trans (Subtype.ext h_fst_u)
  -- `τ` vanishes at the origin, `u ≡ 0` modulo `τ`, and `τ ^ N = 0` where `N` is the size of the
  -- fibre of `ν` over `0`.
  obtain ⟨τ, hτ_fst : (s τ).fst = 0, hN, hτ_zero⟩ := h_param B u z
  rw [hz] at hN
  replace hτ_zero : ∀ (C : Type) [CommRing C] [Algebra k C] (G : B →ₐ[k] C),
      G τ = 0 → placeTorsionMap G u = 0 := hτ_zero hz
  -- Modulo `τ` the universal point is `0`, so `τ` generates the maximal ideal.
  have h_dvd (b : B) (hb : (s b).fst = 0) : τ ∣ b := by
    have h_pts : placeTorsionMap (mkₐ k (.span {τ})) u =
        placeTorsionMap ((ofId k (B ⧸ Ideal.span {τ})).comp z) u := by
      simp [hz, hτ_zero]
    have h_eq : mkₐ k (.span {τ}) = .comp (ofId k (B ⧸ Ideal.span {τ})) z := h_inj h_pts
    simpa [z, hb, eq_zero_iff_dvd] using AlgHom.congr_fun h_eq b
  have hτ_snd : (s τ).snd ≠ 0 := fun h_snd ↦
    -- otherwise `s τ = 0`, so `s` kills `u` and `L 1 = 0`
    hL_ne (by simp [← hs, hτ_zero _ s (ext hτ_fst h_snd)])
  exact ⟨B, inferInstance, inferInstance, inferInstance, u, s, τ,
    { injective := fun h_eq ↦ h_inj h_eq, exists_map_eq := h_fac, val_eq := hs,
      val_map_eq := hs_map, fst_eq_zero := hτ_fst, snd_ne_zero := hτ_snd, pow_eq_zero := hN,
      dvd_of_fst_eq_zero := h_dvd, powerBasis := exists_powerBasis_of_parameter z hN h_dvd }⟩

/-- A point on the tangent ray `L a` comes from an endomorphism whose first coefficient is `a`. -/
lemma IsLocalParameter.exists_ray_map {L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)}
    (hL_fst : ∀ a, specOver.map (fstHom k k k) ≫ L a = 0)
    {N : ℕ} {B : Type} [CommRing B] [Algebra k B] [IsLocalRing B] {u : placeTorsion x B}
    {s : B →ₐ[k] TrivSqZeroExt k k} {τ : B} (hT : IsLocalParameter L N u s τ)
    {y : placeTorsion x B} {a : k} (hy : (placeTorsionMap s y).val = L a) :
    ∃ (ψ : B →ₐ[k] B) (b : B), placeTorsionMap ψ u = y ∧ ψ τ = τ * b ∧ (s b).fst = a ∧
      ∀ g : B, (s (ψ g)).fst = (s g).fst := by
  let z : B →ₐ[k] k := (fstHom k k k).comp s
  have hy_fst : specOver.map (fstHom k k k) ≫ (placeTorsionMap s y).val = 0 := by rw [hy, hL_fst]
  obtain ⟨ψ, rfl⟩ := hT.exists_map_eq z y ((placeTorsionMap_comp ..).trans (Subtype.ext hy_fst))
  -- `ψ` scales `ε` by `a`.
  have h_comp : s.comp ψ = (TrivSqZeroExt.map (a • .id)).comp s := by
    simpa only [← placeTorsionMap_comp, ← hT.val_map_eq, SetLike.coe_eq_coe, hT.injective.eq_iff]
      using hy
  have hψ (b : B) : s (ψ b) = TrivSqZeroExt.map (a • .id) (s b) := AlgHom.congr_fun h_comp b
  obtain ⟨b, hb⟩ : τ ∣ ψ τ := hT.dvd_of_fst_eq_zero _ (by simp [hψ, hT.fst_eq_zero])
  have hb_fst : (s b).fst = a := by
    simpa [hb, hT.fst_eq_zero, hT.snd_ne_zero, mul_comm] using congrArg TrivSqZeroExt.snd (hψ τ)
  exact ⟨ψ, b, rfl, hb, hb_fst, fun g ↦ by simp [hψ]⟩

/-- Let `u` be a point over the local `k`-algebra `B` through which every point that reduces to `0`
factors (`h_fac`), and let `f` be natural in `C` (`hf`). If `f B u l = 0` and `l` gives `0` at every
`k`-point, then `l` gives `0` at every point over a finite local `k`-algebra `C`: such a point is a
constant point plus one that factors through `u`. -/
lemma apply_eq_zero_of_apply_universal_eq_zero {B : Type} [CommRing B] [Algebra k B] [IsLocalRing B]
    {u : placeTorsion x B}
    (h_fac : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (π : C →ₐ[k] k)
      (y : placeTorsion x C), placeTorsionMap π y = 0 → ∃ ψ : B →ₐ[k] C, placeTorsionMap ψ u = y)
    {W : Type*} [AddCommGroup W] [Module k W]
    (f : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C],
      placeTorsion x C →ₛₗ[x.baseHom] W →ₗ[k] C)
    (hf : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [IsLocalRing C]
      [IsLocalRing C'] (ψ : C →ₐ[k] C') (z : ↥(placeTorsion x C)) (l : W),
      f C' (placeTorsionMap ψ z) l = ψ (f C z l))
    {l : W} (h_zero : f B u l = 0) (h_const : ∀ y : placeTorsion x k, f k y l = 0)
    (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] [Module.Finite k C]
    (y : placeTorsion x C) :
    f C y l = 0 := by
  let π : C →ₐ[k] k := lift.comp (mkₐ k (maximalIdeal C))
  have h_red : placeTorsionMap π (y - placeTorsionMap (ofId k C) (placeTorsionMap π y)) = 0 := by
    -- `↓`: after `map_sub` splits the difference, simp must form `π ∘ ofId` before the inner
    -- `ofId ∘ π`.
    simp [↓map_sub, ↓← placeTorsionMap_comp]
  obtain ⟨ψ, hψ⟩ := h_fac π _ h_red
  -- `y` is the image of `u` plus a constant point, and `l` gives `0` at both.
  have h_split : f C y l = f C (placeTorsionMap ψ u) l +
      f C (placeTorsionMap (ofId k C) (placeTorsionMap π y)) l := by
    rw [hψ, map_sub, LinearMap.sub_apply, sub_add_cancel]
  have h_const_π : π (f C y l) = 0 := by rw [← hf π y l, h_const]
  rw [h_split]
  simp [hf, h_zero, h_const_π]

/-- Let `x` over `k` be the reduction, at a good place `w = ker x.baseHom` (which gives some `p ≠ 0`
in `w` and a tangent line at `0` on which `𝓞 E` acts through `x.baseHom`), of an object `y` over a
valuation subring of `ℂ` with a full structure. Let `f` attach to each `l ∈ W` a function
`y ↦ f C y l` from the `w`-torsion points over a local `k`-algebra `C` to `C`, semilinear in `y`
along `x.baseHom` and linear in `l`, such that (a) `f` is natural in `C`; (b) `f` vanishes on the
points over `k[ε]` that reduce to `0`; (c) only `l = 0` gives zero on all finite local `C`. Then
`dim W ≤ n - 1`, where `n = Fintype.card D.Index` is the number of indices of the PEL datum `D`. -/
lemma finrank_le_of_placeTorsion (hw : D.IsGoodAt (RingHom.ker x.baseHom)) {V : ValuationSubring ℂ}
    {φ : V →+* k} {y : ThetaObject Y (Spec (CommRingCat.of V))}
    (hy : x.IsPullbackAlong (specMap φ) y) (h_full : y.FullLevelStructure) {W : Type*}
    [AddCommGroup W] [Module k W]
    (f : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C],
      placeTorsion x C →ₛₗ[x.baseHom] W →ₗ[k] C)
    (hf : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [IsLocalRing C]
      [IsLocalRing C'] (ψ : C →ₐ[k] C') (z : ↥(placeTorsion x C)) (l : W),
      f C' (placeTorsionMap ψ z) l = ψ (f C z l))
    (hf_tangent : ∀ z : placeTorsion x (TrivSqZeroExt k k),
      specOver.map (fstHom k k k) ≫ z.val = 0 → f (TrivSqZeroExt k k) z = 0)
    (h_sep : ∀ l : W,
      (∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] [Module.Finite k C]
        (z : ↥(placeTorsion x C)), f C z l = 0) → l = 0) :
    Module.finrank k W ≤ Fintype.card D.Index - 1 := by
  -- The local ring `B` of `placeTorsion x` at the origin is `k[τ]` with `τ` nilpotent. The lowest
  -- term of `f B u l`, if any, has degree a power `q ^ j` of the norm `q` of `w = ker x.baseHom`,
  -- with `0 < j < n - dim (placeTorsion x k)`, where `n = card D.Index`. These coefficients and the
  -- values on `k`-points determine `l`, which bounds the dimension of `W`.
  obtain ⟨-, ⟨h_ker, p, hp, hp₀, -⟩, _, hβ, -⟩ :=
    ringChar_prime_and_exists_isCoprime_of_isGoodAt_ker hw
  -- `ν` reduces `w`-torsion sections to `k`-points. For a `w`-torsion point over a local `B` with a
  -- `k`-point, `h_card` gives a local parameter `τ` whose nilpotency is bounded by a fibre of `ν`.
  obtain ⟨ν, -, h_card⟩ := exists_param_pow_card_eq_zero hw h_full hy
  -- `L` is a line of tangent vectors at `0` on which `𝓞 E` acts through `x.baseHom`.
  obtain ⟨L, hL_ne, hL_fst, hL_smul, hL_map, -⟩ := exists_isLieLine x rfl hβ
  obtain ⟨h_finite, -⟩ := exists_local_universal_point hp hp₀
  obtain ⟨B, _, _, _, u, s, τ, hT⟩ :=
    exists_isLocalParameter hp hp₀ hL_ne hL_fst hL_smul hL_map ν h_card
  obtain ⟨pb, hp, hmin⟩ := hT.powerBasis
  have hd : τ ^ pb.dim = 0 := by simpa [hmin] using minpoly.aeval k τ
  let z := (fstHom k k k).comp s
  let γ (i : ℕ) : Dual k B := if hi : i < pb.dim then pb.basis.coord ⟨i, hi⟩ else 0
  -- `F` is the residue field at `w`, with `q` elements.
  let F : Type := NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom
  have h_max : (ker x.baseHom).IsMaximal := (ker_isPrime x.baseHom).isMaximal h_ker
  let F_field : Field F := Quotient.field _
  algebraize [x.baseHom.kerLift]
  set q : ℕ := Nat.card F
  -- The `q ^ n` torsion sections map onto the `k`-points, so `q ^ (n - dim)` pass through `0`.
  have hν : Function.Surjective ν := by
    intro z
    -- `h_card` gives `t ^ N = 0` in `k`, so `N ≠ 0`: the fibre of `ν` over `z` is not empty.
    obtain ⟨t, -, ht, -⟩ := h_card k z (AlgHom.id k k)
    obtain ⟨-, h_card_ne⟩ := pow_eq_zero_iff'.mp ht
    obtain ⟨h_nonempty, -⟩ := Nat.card_ne_zero.mp h_card_ne
    simpa [placeTorsionMap] using h_nonempty
  have h_count : q ^ card D.Index = Nat.card ν.ker * q ^ finrank F (placeTorsion x k) := by
    have h_index : ν.ker.index = Nat.card (placeTorsion x k) := by
      rw [AddSubgroup.index_ker, ν.range_eq_top.mpr hν, AddSubgroup.card_top]
    rw [← natCard_eq_pow_finrank, ← h_index, ν.ker.card_mul_index]
    exact (card_torsionBySet_adelicTorsion h_ker).symm
  have h_lt {i : ℕ} (hi : τ ^ q ^ i ≠ 0) : i < card D.Index - finrank F (placeTorsion x k) := by
    have h_lt_card : q ^ i < Nat.card ν.ker := by
      simpa using (fun h_le ↦ pow_eq_zero_of_le h_le hT.pow_eq_zero).mt hi
    rw [lt_tsub_iff_right, ← pow_lt_pow_iff_right₀ (Finite.one_lt_card (α := F)), pow_add, h_count]
    exact Nat.mul_lt_mul_of_pos_right h_lt_card (pow_pos Nat.card_pos _)
  have h_pos : 0 < card D.Index - finrank F (placeTorsion x k) :=
    h_lt fun h_zero ↦ hT.snd_ne_zero (by rw [pow_zero, pow_one] at h_zero; simp [h_zero])
  -- `Φ l` lists the values of `l` on `k`-points and the coefficients of the `τ ^ q ^ j`, `j > 0`.
  let Φ : W →ₗ[k] (placeTorsion x k →ₗ[F] k) × (Set.Ioi (Fin.mk 0 h_pos) → k) :=
    -- the `F`-linear map `z ↦ f k z`; semilinearity along `x.baseHom` is linearity over `F`
    (⟨(f k).toAddHom, Quot.ind fun a z ↦ (f k).map_smul' a z⟩ :
      placeTorsion x k →ₗ[F] W →ₗ[k] k).flip.prod
      (.pi fun j : Set.Ioi (Fin.mk 0 h_pos) ↦ γ (q ^ (j.val : ℕ)) ∘ₗ f B u)
  -- The target has dimension `d + (n - d - 1)`, with `d` the dimension of `placeTorsion x k`.
  have h_dim : finrank k ((placeTorsion x k →ₗ[F] k) × (Set.Ioi (Fin.mk 0 h_pos) → k)) ≤
      card D.Index - 1 := calc
    _ = finrank F (placeTorsion x k) + (card D.Index - finrank F (placeTorsion x k) - 1) := by
      simp [finrank_linearMap]
    _ ≤ _ := by omega
  refine (Φ.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero _).mpr fun l hl ↦ ?_)).trans
    h_dim
  -- `Φ l = 0`: `l` gives `0` at every `k`-point, and the coefficients of the `τ ^ q ^ j` vanish.
  have h_const (y : placeTorsion x k) : f k y l = 0 := LinearMap.congr_fun (congrArg Prod.fst hl) y
  apply h_sep l (apply_eq_zero_of_apply_universal_eq_zero hT.exists_map_eq f hf ?_ h_const)
  by_contra hn
  obtain ⟨i, g, hfac, hlead⟩ := exists_first_power pb hn
  rw [hp] at hfac
  have hcoeff (b : B) : pb.basis.coord i (τ ^ (i : ℕ) * b) = (s b).fst := by
    change pb.basis.coord i (τ ^ (i : ℕ) * b) = z b
    simpa only [hp] using coord_mul_gen_pow pb z (hp ▸ hT.fst_eq_zero) (hp ▸ hd) i b
  have hg : (s g).fst ≠ 0 := by rwa [hfac, hcoeff] at hlead
  -- The endomorphism τ ↦ aτ gives a point on each numerical ray L(a).
  let scale (a : k) := pb.lift (a • τ) (by
    rw [hp, hmin, aeval_X_pow, _root_.smul_pow, hd, smul_zero])
  let pt (a : k) := placeTorsionMap (scale a) u
  have hpt (a : k) : (placeTorsionMap s (pt a)).val = L a := by
    have hs : s.comp (scale a) = (TrivSqZeroExt.map (a • .id)).comp s := pb.algHom_ext (by
      rw [AlgHom.comp_apply, pb.lift_gen]
      simp [hp, TrivSqZeroExt.ext_iff, hT.fst_eq_zero])
    dsimp only [pt]
    rw [← placeTorsionMap_comp, hs, placeTorsionMap_comp, hT.val_map_eq]
  have hray (y : placeTorsion x B) (a : k) (hy : (placeTorsionMap s y).val = L a) :
      a ^ (i : ℕ) = pb.basis.coord i (f B y l) / (s g).fst := by
    obtain ⟨ψ, b, rfl, hb, ha, hψ⟩ := hT.exists_ray_map hL_fst hy
    rw [hf, hfac, map_mul, map_pow, hb, mul_pow, mul_assoc, hcoeff, eq_div_iff hg]
    simp [hψ, ha]
  have hlin : IsLinearMap F fun a : k ↦ a ^ (i : ℕ) := by
    refine ⟨fun a b ↦ ?_, Quot.ind fun a b ↦ ?_⟩
    · rw [hray (pt a + pt b) (a + b) (by simp [hpt])]
      simp [hray _ _ (hpt _), add_div]
    · show (x.baseHom a * b) ^ (i : ℕ) = x.baseHom a * b ^ (i : ℕ)
      rw [hray (a • pt b) (x.baseHom a * b) (by simp [hpt, hL_smul]), hray _ _ (hpt b)]
      simp [mul_div_assoc, smul_eq_mul]
  obtain ⟨j, hj : q ^ j = (i : ℕ)⟩ := mem_powers_card_of_isLinearMap_pow F hlin
  have hj_pos : 0 < j := by
    by_contra! hz
    have hi : (i : ℕ) = 1 := by simpa [Nat.eq_zero_of_le_zero hz] using hj.symm
    have h0 := hf_tangent (placeTorsionMap s u) (by rw [hT.val_eq, hL_fst])
    simpa [h0, hfac, hi, hT.fst_eq_zero, hT.snd_ne_zero, hg] using congrArg TrivSqZeroExt.snd (hf s u l)
  have hi : τ ^ (q ^ j) ≠ 0 := by rw [hj, ← hp, ← pb.basis_eq_pow i]; exact pb.basis.ne_zero i
  have hkill := congrFun (congrArg Prod.snd hl) (⟨⟨j, h_lt hi⟩, hj_pos⟩ : Set.Ioi (Fin.mk 0 h_pos))
  exact hlead (by simpa [Φ, γ, hj, i.isLt] using hkill)

end New.Variety
