import Lib.CM.Sigma.ThetaSections

/-!
# CM lattices as multiples of fractional ideals, and good reduction of CM curves

Let `K = ℚ(√-d) ⊂ ℂ` (`New.QuadField`), where `d` is a prime `≡ 7 mod 8` (`New.PrimeSevenModEight`).
We show that the lattice of every datum `New.CMLattice d` is a multiple `u 𝔞` of a fractional ideal
of `K` and that every ideal gives one, and we compute the covolumes. We then follow isogenies of
degree two through the class group. This shows that the discriminant of a CM lattice, normalised by
`℘''(t) = 2`, is a unit at every prime, as it is for a curve with good reduction.

## Main definitions and results

* `New.CMLattice.latticeModule`: the lattice of a datum as an `𝓞 K`-module;
  `New.QuadField.scaledIdeal`: `(u, 𝔞) ↦ u 𝔞`.
* `New.CMLattice.exists_latticeModule_eq_scaledIdeal`: the lattice of every datum has the form
  `u 𝔞`.
* `New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal`: every `𝔞` has a multiple `u 𝔞` that
  is the lattice of a datum.
* `New.QuadField.area_eq_of_eq_scaledIdeal`: the covolume of `u 𝔞` is `|u|² N(𝔞) √d / 2`.
* The half-ideal class acts on squared translated abscissas by a degree-two Landen relation.
* `New.CMLattice.norm_disc_eq_one`: the discriminant `a₁⁴ - 64` of a CM lattice is a unit at every
  prime.

Notions from other files:
* `New.CMLattice d`: a period lattice `Λ` stable under `𝓞 K`, with a point `t` of order two and a
  number `a₁`.
* `PeriodPair.area`: the area `|Im(ω̄₁ω₂)|` of the fundamental parallelogram spanned by the periods
  `ω₁`, `ω₂` of a period pair.

## Relation to the literature

Known result: lattices stable under `𝓞 K` are the multiples of fractional ideals. Source: Silverman,
Advanced topics in the arithmetic of elliptic curves.

Known result: Siegel units. For a torsion point `u`, the twelfth power of Klein's form at `u` times
the discriminant is an algebraic integer, and a unit if two different primes of `K` divide the
annihilator of `u`. The file proves the case of the point `t`, whose annihilator is `(2)`; there the
number is the discriminant `a₁⁴ - 64`. Source: Kubert, Lang, Modular Units. The auxiliary Weber values used here are, up to sign,
24-th powers of Weber functions. Source: Birch, Weber's class invariants, 1969.
-/

noncomputable section

/-!
## CM lattices and multiples of fractional ideals

A datum `New.CMLattice d` is a lattice `Λ` stable under `𝓞 K` with a point `t` of order two such
that `ω t, ω̄ t ∉ Λ`, scaled to `℘''(t) = 2`, and a square root `a₁` of `12 ℘(t)`. The number
`ω = (1 + √-d) / 2` is `New.quadGen` in `ℂ` and `New.QuadField.betaK` in `𝓞 K`; `quadInt d` is the
image of `𝓞 K` in `ℂ`.
-/

namespace New

open Complex Set PeriodPair NumberField Module FractionalIdeal nonZeroDivisors Submodule CMLattice
  QuadField RingOfIntegers NeZero Basis

variable {d : ℕ}

/-- The lattice Λ of a CM datum regarded as an 𝒪_K-submodule of ℂ. -/
def CMLattice.latticeModule [PrimeSevenModEight d]
    (C : CMLattice d) : Submodule (𝓞 (QuadField d)) ℂ where
  toAddSubmonoid := C.Λ.1
  smul_mem' y _ hx := C.mul_mem_of_quadInt ⟨y, rfl⟩ hx

/-- The monoid homomorphism (u, 𝔞) ↦ u𝔞 from pairs of a nonzero complex number and a nonzero
fractional ideal of K to 𝓞_K-submodules of ℂ. -/
def QuadField.scaledIdeal (d : ℕ) :
    ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ →* Submodule (𝓞 (QuadField d)) ℂ :=
  MonoidHom.coprod
    -- `u` goes to the span of `u`
    ((Submodule.spanSingleton (𝓞 (QuadField d))).toMonoidHom.comp (Units.coeHom ℂ))
    -- `𝔞` goes to its image in `ℂ`
    (MonoidHom.comp
      ((mapHom (IsScalarTower.toAlgHom (𝓞 (QuadField d)) (QuadField d) ℂ)).comp
        (coeSubmoduleHom (𝓞 (QuadField d))⁰ (QuadField d))).toMonoidHom
      (Units.coeHom _))

variable {C : CMLattice d}
  {x : ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ}

/-- Membership in `u 𝔞`, for `x = (u, 𝔞)`: `z = u y` for some `y` in `𝔞`. -/
lemma QuadField.mem_scaledIdeal {x : ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ}
    {z : ℂ} : z ∈ scaledIdeal d x ↔ ∃ y ∈ x.2.val, (x.1 : ℂ) * (y : QuadField d) = z := by
  simp [scaledIdeal, mem_span_singleton_mul]
/-- For a ℤ-basis b₀, b₁ of a fractional ideal of K = ℚ(√−d) and a nonzero complex number c, the
numbers cb₀, cb₁ are linearly independent over ℝ. -/
lemma QuadField.linearIndependent_mul_basis [PrimeSevenModEight d]
    {𝔠 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ} (b : Basis (Fin 2) ℤ 𝔠.1) (c : ℂˣ) :
    LinearIndependent ℝ ![(c * b 0 : ℂ), c * b 1] := by
  -- If `b 0 / b 1` were real, so would be `ω = ω b 1 / b 1`.
  suffices h_not_real : ∀ a : ℝ, (a : ℂ) * b 1 ≠ b 0 by
    simpa [linearIndependent_fin2, b.ne_zero, field] using h_not_real
  intro a ha
  -- the coordinates of `ω b 1`, an element of the ideal, are integers
  obtain ⟨m, n, h_repr⟩ : ∃ m n : ℤ, betaK d • b 1 = m • b 0 + n • b 1 :=
    ⟨_, _, (b.sum_repr (betaK d • b 1)).symm.trans (Fin.sum_univ_two _)⟩
  have h_omega : quadGen d * b 1 = m * b 0 + n * b 1 := by
    have h_two : ((2 : QuadField d) : ℂ) = 2 := map_ofNat (QuadField d).val 2
    simpa [Algebra.smul_def, quadGen, h_two] using
      congrArg (fun y : 𝔠.1 ↦ ((y : QuadField d) : ℂ)) h_repr
  have h_real : quadGen d = m * a + n := mul_right_cancel₀ (b := (b 1 : ℂ))
    (by simp [b.ne_zero]) (by linear_combination h_omega - m * ha)
  simpa [quadGen, NeZero.ne] using congrArg im h_real

/-- If the real part of a is that of ω = (1 + √−d)/2, then multiplication by a/2 does not map a
lattice into itself. -/
lemma QuadField.not_lattice_le_comap_half (L : PeriodPair) {a : ℂ} (ha : a.re = (quadGen d).re) :
    ¬L.lattice ≤ L.lattice.comap (.mulLeft ℤ (a / 2)) := by
  -- If `a / 2` maps the lattice into itself, so does `a / 2 + 1`, and both have integral norm; but
  -- the norms differ by `re a + 1 = 3 / 2`.
  intro h_le
  have h_add_one : ∀ z ∈ L.lattice, (a / 2 + 1) * z ∈ L.lattice := fun z hz ↦ by
    simpa [add_one_mul] using L.lattice.add_mem (h_le hz) hz
  obtain ⟨(N : ℕ), -, hN⟩ := exists_isIsogeny_of_mul_mem_lattice (a := a / 2) fun _ hz ↦ h_le hz
  obtain ⟨(N' : ℕ), -, hN'⟩ := exists_isIsogeny_of_mul_mem_lattice h_add_one
  have h_normSq : (normSq a : ℂ) = 2 ^ 2 * N := by simpa [mul_conj, ne_of_gt, field] using hN
  have h_parity : (2 ^ 2 * N + 2 ^ 2 + 2 : ℂ) = 2 ^ 2 * N' := by
    rw [← h_normSq]
    simpa [mul_conj, ha, quadGen, normSq_add, -map_add, ne_of_gt, field] using hN'
  norm_cast at h_parity
  lia

/-- If `L' = c L` for lattices `L`, `L'` and `c ≠ 0`, then `℘_{L'}(c z) = c⁻² ℘_L(z)`. -/
lemma weierstrassP_mul_eq_of_mul_mem_iff {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (hL' : ∀ x : ℂ, c * x ∈ L'.lattice ↔ x ∈ L.lattice) (z : ℂ) :
    ℘[L'] (c * z) = ℘[L] z * (c ^ 2)⁻¹ := by
  let e : L.lattice ≃ L'.lattice := (Equiv.mulLeft₀ c hc).subtypeEquiv fun x ↦ (hL' x).symm
  have he (l : L.lattice) : (e l : ℂ) = c * l := rfl
  rw [weierstrassP, weierstrassP, ← e.tsum_eq, ← tsum_mul_right]
  exact tsum_congr fun l ↦ by simp [he, ← mul_sub, mul_pow, field]

/-- If `L' = c L` for lattices `L`, `L'` and `c ≠ 0`, then `g₂(L') = c⁻⁴ g₂(L)`. -/
lemma g₂_eq_of_mul_mem_iff {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (hL' : ∀ x : ℂ, c * x ∈ L'.lattice ↔ x ∈ L.lattice) : L'.g₂ = L.g₂ * (c ^ 4)⁻¹ := by
  let e : L.lattice ≃ L'.lattice := (Equiv.mulLeft₀ c hc).subtypeEquiv fun x ↦ (hL' x).symm
  have he (l : L.lattice) : (e l : ℂ) = c * l := rfl
  rw [g₂, g₂, PeriodPair.G, PeriodPair.G, ← e.tsum_eq, mul_assoc, ← tsum_mul_right]
  simp [he, mul_pow, mul_comm]

/-- Every lattice `L` has a point `l` such that neither `ω l / 2` nor `ω̄ l / 2` lies in `L`, where
`ω = (1 + √-d) / 2` is `quadGen d`. -/
lemma exists_mem_lattice_quadGen_mul_half_notMem (L : PeriodPair) :
    ∃ l ∈ L.lattice,
      quadGen d * (l / 2) ∉ L.lattice ∧ starRingEnd ℂ (quadGen d) * (l / 2) ∉ L.lattice := by
  -- A group is not the union of two proper subgroups.
  have h_half : ¬L.lattice ≤ L.lattice.comap (.mulLeft ℤ (quadGen d / 2)) :=
    not_lattice_le_comap_half L rfl
  have h_half_conj : ¬L.lattice ≤ L.lattice.comap (.mulLeft ℤ (starRingEnd ℂ (quadGen d) / 2)) :=
    not_lattice_le_comap_half L (conj_re (quadGen d))
  simpa [not_subset, mul_comm_div] using
    AddSubgroupClass.subset_union.not.2 (not_or_intro h_half h_half_conj)

/-- For `d` a prime ≡ 7 mod 8 and `K = ℚ(√-d)`, every nonzero fractional ideal 𝔠 of K has a multiple
u𝔠, u ∈ ℂ^×, that is the lattice of a CM datum. Such a datum is a lattice stable under 𝓞_K with a
point t of order two such that ℘''(t) = 2 and ωt, ω̄t are not in it, where ω = (1 + √-d)/2, together
with a square root of 12℘(t). -/
lemma QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal [PrimeSevenModEight d]
    (𝔠 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ) :
    ∃ (C : CMLattice d) (u : ℂˣ), latticeModule C = scaledIdeal d (u, 𝔠) := by
  -- `𝔠` is a lattice `L 1` in `ℂ`. Neither `ω / 2` nor `ω̄ / 2` preserves it, so some `t = l / 2`,
  -- `l ∈ L 1`, has `ω t, ω̄ t ∉ L 1`. Then `℘''(t) ≠ 0`, and scaling the lattice makes
  -- `℘''(t) = 2`.
  have b : Basis (Fin 2) ℤ 𝔠.1 :=
    finBasisOfFinrankEq ℤ 𝔠 (by rw [fractionalIdeal_rank, rank, finrank_eq_two])
  let L (c : ℂˣ) : PeriodPair := ⟨c * b 0, c * b 1, linearIndependent_mul_basis b c⟩
  have mem_iff (c : ℂˣ) (z : ℂ) : z ∈ (L c).lattice ↔ z ∈ scaledIdeal d (c, 𝔠) := by
    trans ∃ y : 𝔠.1, (c : ℂ) * y = z
    · refine mem_lattice.trans (.trans ?_ b.equivFun.symm.surjective.exists.symm)
      simp [L, field, Fin.exists_fin_succ_pi]
    · simp [mem_scaledIdeal]
  have h_smul (c : ℂˣ) (y : 𝓞 (QuadField d)) (z : ℂ) (hz : z ∈ (L c).lattice) :
      y • z ∈ (L c).lattice := (mem_iff c _).2 (smul_mem _ y ((mem_iff c z).1 hz))
  obtain ⟨l, hl, h_om, h_conj⟩ := exists_mem_lattice_quadGen_mul_half_notMem (d := d) (L 1)
  -- `ω` is the image of the integer `betaK d`, so with `t` also `ω t` would be in the lattice.
  have ht : l / 2 ∉ (L 1).lattice := fun h ↦ h_om (h_smul 1 (betaK d) _ h)
  -- `℘''(t) / 2 = 3 ℘(t)² - g₂ / 4 ≠ 0`, as `℘(t)` is a simple root of the cubic `4x³ - g₂x - g₃`.
  -- Scaling by a fourth root `c` of this number makes `℘''(t) = 2`.
  obtain ⟨c, hc⟩ : ∃ c, c ^ 4 = 3 * ℘[L 1] (l / 2) ^ 2 - (L 1).g₂ / 4 :=
    IsSepClosed.exists_pow_nat_eq _ 4
  have h_ne : 3 * ℘[L 1] (l / 2) ^ 2 - (L 1).g₂ / 4 ≠ 0 := by
    have h_cubic : 4 * ℘[L 1] (l / 2) ^ 3 - (L 1).g₂ * ℘[L 1] (l / 2) - (L 1).g₃ = 0 := by
      rw [← (L 1).derivWeierstrassP_sq _ ht,
        (derivWeierstrassP_eq_zero_iff (L 1) ht).2 (by rwa [add_halves]), zero_pow two_ne_zero]
    -- a common root of the cubic and its derivative `12 x² - g₂` would kill its discriminant
    grind [weierstrass_disc_ne_zero (L 1)]
  lift c to ℂˣ using (ne_zero_pow four_ne_zero (hc.trans_ne h_ne)).isUnit
  -- The lattice, `℘` and `g₂` scale with `c`.
  have h_mem (z : ℂ) : c * z ∈ (L c).lattice ↔ z ∈ (L 1).lattice := by
    simp [mem_iff, mem_scaledIdeal]
  have h_g₂_eq : (L c).g₂ = 12 * ℘[L c] (c * (l / 2)) ^ 2 - 4 := by
    rw [g₂_eq_of_mul_mem_iff c.ne_zero h_mem, weierstrassP_mul_eq_of_mul_mem_iff c.ne_zero h_mem]
    grind [c.ne_zero]
  let C : CMLattice d :=
    { periodPair := L c
      t := c * (l / 2)
      a₁ := (12 * ℘[L c] (c * (l / 2))) ^ (2⁻¹ : ℂ)
      g₂_eq := h_g₂_eq
      mul_mem_of_quadInt := by
        rintro _ _ ⟨y, rfl⟩
        exact h_smul c y
      two_t_mem := by rwa [← mul_add, add_halves, h_mem]
      t_notMem := (h_mem _).not.2 ht
      quadGen_mul_t_notMem := by simp [mul_left_comm _ (c : ℂ), h_mem, h_om, h_conj]
      a₁_sq := cpow_ofNat_inv_pow _ 2 }
  exact ⟨C, c, Submodule.ext (mem_iff c)⟩

/-- If the fractional ideal 𝔠 has trivial class, then every 𝓞_K-submodule N of ℂ equals u𝔠N for
some u ∈ ℂ^×. -/
lemma QuadField.exists_eq_scaledIdeal_mul_of_mk_eq_one
    {𝔠 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ}
    (h𝔠 : ClassGroup.mk (QuadField d) 𝔠 = 1) (N : Submodule (𝓞 (QuadField d)) ℂ) :
    ∃ u : ℂˣ, N = scaledIdeal d (u, 𝔠) * N := by
  -- `𝔠` is principal, generated by `γ`; take `u = γ⁻¹`.
  obtain ⟨γ, hγ⟩ :
      ∃ γ : (QuadField d)ˣ, toPrincipalIdeal (𝓞 (QuadField d)) (QuadField d) γ = 𝔠 := by
    simpa using congrArg (ClassGroup.equiv (QuadField d)) h𝔠
  use γ⁻¹.map (QuadField d).val
  simp [scaledIdeal, ← hγ, map_span, span_mul_span, ← one_eq_span]

variable [PrimeSevenModEight d]

/-- The lattice of a CM datum is `u 𝔞` for some `u` in `ℂˣ` and nonzero fractional ideal `𝔞`. -/
lemma CMLattice.exists_latticeModule_eq_scaledIdeal (C : CMLattice d) :
    ∃ x : ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ,
      latticeModule C = scaledIdeal d x := by
  -- Write `ω ω₂ = m ω₁ + n ω₂`. Then `ω₂ = ω₁ * (m / (ω - n))`, so the lattice is `ω₁` times the
  -- fractional ideal spanned by `1` and `m / (ω - n)`.
  obtain ⟨m, n, hmn⟩ : ∃ m n : ℤ, m * C.ω₁ + n * C.ω₂ = quadGen d * C.ω₂ :=
    mem_lattice.1 (C.mul_mem_of_quadInt quadGen_mem_quadInt C.ω₂_mem_lattice)
  have hn : quadGen d ≠ n := by simp [quadGen, Complex.ext_iff, NeZero.ne]
  have hω₂ : C.ω₁ * (m / (quadGen d - n)) = C.ω₂ := by grind
  have hω₁ : C.ω₁ ≠ 0 := C.indep.ne_zero 0
  use (.mk0 C.ω₁ hω₁, .mk0 (spanFinset _ {1, m / ((betaK d).1 - n)} id) (by simp))
  have h_span : latticeModule C = span (𝓞 (QuadField d)) {C.ω₁, C.ω₂} :=
    C.latticeModule.span_eq.symm.trans (span_span_of_tower ..)
  have h_coe : (((betaK d).1 : QuadField d) : ℂ) = quadGen d := rfl
  rw [h_span, ← hω₂]
  simp [scaledIdeal, map_span, span_mul_span, h_coe]

/-- For a nonzero fractional ideal `𝔠` and a CM datum with lattice `Λ`, some multiple `u 𝔠 Λ`,
`u` in `ℂˣ`, is the lattice of a CM datum. -/
lemma CMLattice.exists_latticeModule_eq_scaledIdeal_mul
    (𝔠 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ) (C : CMLattice d) :
    ∃ (D : CMLattice d) (u : ℂˣ), latticeModule D = scaledIdeal d (u, 𝔠) * latticeModule C := by
  -- if `C` has the lattice `Λ = v 𝔞` and `D` the lattice `u 𝔠 𝔞`, the latter is `(u / v) 𝔠 Λ`
  obtain ⟨⟨v, 𝔞⟩, hC⟩ := C.exists_latticeModule_eq_scaledIdeal
  obtain ⟨D, u, hD⟩ := QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal (𝔠 * 𝔞)
  exact ⟨D, u / v, by simp [hC, hD, ← map_mul]⟩

/-- If the lattice Λ of C is u𝔞, with x = (u, 𝔞), then multiplication by u is an additive
isomorphism 𝔞 ≅ Λ. -/
def QuadField.latticeEquiv (h : latticeModule C = scaledIdeal d x) : x.2 ≃+ C.Λ :=
  AddEquiv.ofBijective
    (AddHom.mk (fun y ↦ ⟨x.1 * y, h.ge (mem_scaledIdeal.2 ⟨y, y.2, rfl⟩)⟩)
      (fun y z ↦ Subtype.ext (by simp [mul_add])))
    ⟨fun y z hyz ↦ Subtype.ext (by simpa using congrArg Subtype.val hyz),
      fun z ↦ by simpa [mem_scaledIdeal, Subtype.ext_iff] using h.le z.2⟩

/-- Let d be a prime ≡ 7 mod 8. If the lattice of C equals u𝔞, with x = (u, 𝔞), u ∈ ℂ^× and 𝔞 a
nonzero fractional ideal of K = ℚ(√−d), then its area is |u|²·N(𝔞)·√d/2. -/
lemma QuadField.area_eq_of_eq_scaledIdeal {C : CMLattice d}
    {x : ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ}
    (hC : latticeModule C = scaledIdeal d x) :
    C.area = ‖x.1.val‖ ^ 2 * absNorm x.2.val * √d / 2 := by
  -- `1, betaK d` is a `ℤ`-basis `B` of the ring of integers.
  obtain ⟨P, hP_gen, hP_dim⟩ : ∃ P : PowerBasis ℤ (𝓞 (QuadField d)), P.gen = betaK d ∧ P.dim = 2 :=
    ⟨.ofAdjoinEqTop' (.of_finite ..) (different_eq_span_and_adjoin_betaK d).2,
      by simp [← PowerBasis.finrank, RingOfIntegers.rank, finrank_eq_two]⟩
  let B : Basis (Fin 2) ℤ (𝓞 (QuadField d)) := P.basis.reindex (finCongr hP_dim)
  have hB (i : Fin 2) : B i = betaK d ^ (i : ℕ) := by simp [B, hP_gen]
  let BK : Basis (Fin 2) ℚ (QuadField d) := B.localizationLocalization ℚ ℤ⁰ (QuadField d)
  -- `f` is division by `u = x.1`; it carries the lattice basis to a basis of the ideal `x.2`,
  -- whose determinant against `B` is the norm of the ideal up to sign.
  let f : C.Λ ≃+ x.2 := (latticeEquiv hC).symm
  have h_norm : |BK.det (Subtype.val ∘ C.latticeBasis.map f.toIntLinearEquiv)| = absNorm x.2.1 :=
    abs_det_basis_change B x.2.1 _
  have h_equiv (y : x.2.val) : (latticeEquiv hC y : ℂ) = x.1 * y := rfl
  have h_coord (z : C.Λ) : z.1 = x.1 * (BK.repr (f z) 0 + BK.repr (f z) 1 * quadGen d) := by
    have h_sum : z.1 = x.1 * ((∑ i, BK.repr (f z) i • BK i : QuadField d) : ℂ) := by
      rw [BK.sum_repr, ← h_equiv, AddEquiv.apply_symm_apply]
    have h_two : ((2 : QuadField d) : ℂ) = 2 := map_ofNat (QuadField d).val 2
    simpa [Fin.sum_univ_two, BK, hB, Rat.smul_def, h_two, quadGen] using h_sum
  rw [area, ← latticeBasis_zero, ← latticeBasis_one, ← h_norm, ← sq_eq_sq₀ (by simp) (by bound)]
  -- Compare squares. In coordinates `zⱼ = u (aⱼ + bⱼ ω)` one has
  -- `im (conj z₀ * z₁) = |u|² (a₀ b₁ - a₁ b₀) im ω`, and `im ω = √d / 2`.
  simp [h_coord, BK, det, Matrix.det_succ_row_zero, toMatrix, div_eq_mul_inv, field, quadGen,
    normSq, Complex.sq_norm, -Real.sq_sqrt]
  ring

end New

/-!
## Good reduction of the CM curve

Here
`t` is the point `C.t` of a datum `C`, and `ω = (1 + √-d) / 2` is `quadGen d`.
-/

section GoodReduction

open NumberField Finset ComplexConjugate nonZeroDivisors

namespace PeriodPair
open New
variable {L L' : PeriodPair} {u u₁ u₂ u₃ : ℂ}

/-- `u` represents a point of order two on `ℂ / L`. -/
structure IsOrderTwo (L : PeriodPair) (u : ℂ) : Prop where
  /-- The point is not the origin. -/
  notMem : u ∉ L.lattice
  /-- Twice the point is the origin. -/
  add_self_mem : u + u ∈ L.lattice

/-- Off the lattice, `℘''(u)` is six times the sum of `(l - u)⁻⁴` over the lattice. -/
lemma deriv_derivWeierstrassP_eq_sumInvPow (hu : u ∉ L.lattice) :
    deriv ℘'[L] u = 6 * L.sumInvPow u 4 := by
  rw [← L.derivWeierstrassPExcept_of_notMem u hu, deriv_derivWeierstrassPExcept_self]

lemma weierstrassP_congr (h_sub : u₁ - u₂ ∈ L.lattice) : ℘[L] u₁ = ℘[L] u₂ := by
  simpa only [add_sub_cancel] using L.weierstrassP_add_coe u₂ ⟨u₁ - u₂, h_sub⟩

/-- If `c⁻¹ L'` is the union of the cosets `L - u` and `L`, with `u ∉ L`, then the sum
`L'.sumInvPow (c y) 4` of `(l - c y)⁻⁴` over `l ∈ L'` is `c⁻⁴` times the total of the sums of
`(l - (u + y))⁻⁴` and of `(l - y)⁻⁴` over `l ∈ L`. -/
lemma sumInvPow_four_of_two_cosets {c : ℂ} (hc : c ≠ 0) (hu : u ∉ L.lattice)
    (hL' : ∀ x : ℂ, c * x ∈ L'.lattice ↔ x + u ∈ L.lattice ∨ x ∈ L.lattice) (y : ℂ) :
    L'.sumInvPow (c * y) 4 = (L.sumInvPow (u + y) 4 + L.sumInvPow y 4) / c ^ 4 := by
  classical
  let f (M : PeriodPair) (z : ℂ) : ℂ → ℂ := (M.lattice : Set ℂ).indicator fun l ↦ ((l - z) ^ 4)⁻¹
  have h_sum (M : PeriodPair) (z : ℂ) : HasSum (f M z) (M.sumInvPow z 4) :=
    hasSum_subtype_iff_indicator.1 (M.hasSum_sumInvPow z (by norm_num))
  -- Pull the sum over `L'` back along `x ↦ c x`, and compare it term by term with the two sums
  -- over `L`, the first of them shifted by `u`.
  have h_left : HasSum (f L' (c * y) ∘ Equiv.mulLeft₀ c hc) (L'.sumInvPow (c * y) 4) :=
    (Equiv.mulLeft₀ c hc).hasSum_iff.2 (h_sum L' (c * y))
  have h_shift : HasSum (f L (u + y) ∘ Equiv.addRight u) (L.sumInvPow (u + y) 4) :=
    (Equiv.addRight u).hasSum_iff.2 (h_sum L (u + y))
  refine h_left.unique (((h_shift.add (h_sum L y)).div_const (c ^ 4)).congr_fun fun x ↦ ?_)
  have h_not (h : x + u ∈ L.lattice) : x ∉ L.lattice := fun h' ↦ hu (by simpa using sub_mem h h')
  have h_term : ((c * x - c * y) ^ 4)⁻¹ = ((x - y) ^ 4)⁻¹ / c ^ 4 := by
    rw [← mul_sub, mul_pow, mul_inv, div_eq_inv_mul]
  simp only [f, Function.comp_apply, Equiv.mulLeft₀_apply, Equiv.coe_addRight, Set.indicator,
    SetLike.mem_coe, hL', add_comm u y, add_sub_add_right_eq_sub, h_term]
  -- The point `x` lies in at most one of the two cosets.
  grind

/-- If `c⁻¹ L'` is the union of `L - u` and `L`, with `u ∉ L`, then, away from the lattices,
`℘''_{L'}(c y) = c⁻⁴ (℘''(u + y) + ℘''(y))`. -/
lemma deriv_derivWeierstrassP_of_two_cosets {c : ℂ} (hc : c ≠ 0) (hu : u ∉ L.lattice)
    (hL' : ∀ x : ℂ, c * x ∈ L'.lattice ↔ x + u ∈ L.lattice ∨ x ∈ L.lattice) {y : ℂ}
    (hcy : c * y ∉ L'.lattice) (huy : u + y ∉ L.lattice) (hy : y ∉ L.lattice) :
    deriv ℘'[L'] (c * y) = (deriv ℘'[L] (u + y) + deriv ℘'[L] y) / c ^ 4 := by
  rw [deriv_derivWeierstrassP_eq_sumInvPow hcy, sumInvPow_four_of_two_cosets hc hu hL',
    deriv_derivWeierstrassP_eq_sumInvPow huy, deriv_derivWeierstrassP_eq_sumInvPow hy]
  ring

/-- If `c⁻¹ L'` is the union of `L - u` and `L`, with `u ∉ L`, then
`g₂(L') = c⁻⁴ (g₂(L) + 10 ℘''(u))`. -/
lemma g₂_eq_of_two_cosets {c : ℂ} (hc : c ≠ 0) (hu : u ∉ L.lattice)
    (hL' : ∀ x : ℂ, c * x ∈ L'.lattice ↔ x + u ∈ L.lattice ∨ x ∈ L.lattice) :
    L'.g₂ = (L.g₂ + 10 * deriv ℘'[L] u) / c ^ 4 := by
  have h_split : L'.G 4 = (L.sumInvPow u 4 + L.G 4) / c ^ 4 := by
    simpa only [mul_zero, add_zero, sumInvPow_zero] using
      sumInvPow_four_of_two_cosets hc hu hL' 0
  rw [g₂, g₂, h_split, deriv_derivWeierstrassP_eq_sumInvPow hu]
  ring

end PeriodPair

namespace New

open PeriodPair QuadField Submodule
namespace Weber


/-- Any point on a finite orbit of the Weber correspondence has integral coordinate. -/
private lemma orbit_integral {K I : Type*} [NormedField K] [IsUltrametricDist K] [Finite I]
    (f : I → I) {x : I → K} {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hx : ∀ i, x i ≠ 0) (step : ∀ i, x i / x (f i) - x (f i) = a + b / x i)
    (i : I) : ‖x i‖ ≤ 1 := by
  classical
  by_contra! hi
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image {j | 1 < ‖x j‖} (fun j ↦ ‖x j‖)
    (Set.toFinite _) ⟨i, hi⟩
  change 1 < ‖x j‖ at hj
  have hdiff : ‖x j / x (f j) - x (f j)‖ ≤ 1 := by
    rw [step]
    exact (IsUltrametricDist.norm_add_le_max ..).trans <| max_le ha (by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr (hx j))).2 (hb.trans hj.le))
  have heq : ‖x j / x (f j)‖ = ‖x (f j)‖ := by
    by_contra h
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by simpa using h), norm_neg, max_le_iff] at hdiff
    have hprod := mul_le_mul hdiff.1 hdiff.2 (norm_nonneg _) zero_le_one
    rw [← norm_mul, div_mul_cancel₀ _ (hx _), one_mul] at hprod
    exact hj.not_ge hprod
  rw [norm_div, div_eq_iff (norm_ne_zero_iff.mpr (hx _))] at heq
  have hnext : 1 < ‖x (f j)‖ := by nlinarith [norm_nonneg (x (f j))]
  have hle := hmin (f j) hnext
  nlinarith [mul_pos (sub_pos.mpr hnext) (sub_pos.mpr hnext)]

/-- The involution reversing an edge and inverting its endpoints bounds the second summand.
The absolute value of every edge ratio of a periodic orbit is one. -/
theorem norm_div_eq_one {K I : Type*} [NormedField K] [IsUltrametricDist K] [Fintype I]
    (f : Equiv.Perm I) {x : I → K} {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hb0 : b ≠ 0) (hx : ∀ i, x i ≠ 0)
    (step : ∀ i, x i / x (f i) - x (f i) = a + b / x i)
    (i : I) : ‖x i / x (f i)‖ = 1 := by
  have h₁ := orbit_integral f ha hb hx step
  have h₂ := orbit_integral (x := fun j ↦ b / x j) f.symm ha hb
    (fun j ↦ div_ne_zero hb0 (hx j)) (fun j ↦ by
      have h := step (f.symm j)
      rw [f.apply_symm_apply] at h
      field_simp [hx, hb0] at h ⊢
      linear_combination h)
  have hle (j) : ‖x j‖ ≤ ‖x (f j)‖ := by
    have h : ‖x j / x (f j)‖ ≤ 1 := by
      rw [sub_eq_iff_eq_add.mp (step j)]
      exact (IsUltrametricDist.norm_add_le_max ..).trans <| max_le
        ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ha (h₂ j))) (h₁ _)
    rwa [norm_div, div_le_one (norm_pos_iff.mpr (hx _))] at h
  have hsum : ∑ j, ‖x j‖ = ∑ j, ‖x (f j)‖ := (Equiv.sum_comp f fun j ↦ ‖x j‖).symm
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (hx _))]
  exact (sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp hsum i (mem_univ i)

end Weber

namespace NormalizedCM
/-- In the coordinate w=f² the off-centre curvatures and the discriminant
are functions of w alone. The distinguished curvature is 2. -/
theorem curve_parameters {f h e g k l a : ℂ}
    (hi : f*h=1) (hs : f+h = -3*e) (hg : g=12*e^2-4)
    (hk : k=6*(e+f)^2-g/2) (hl : l=6*(e+h)^2-g/2)
    (ha : a^2=12*e) :
    k=2*(f^2-1) ∧ l=2*(h^2-1) ∧ 3*g=4*(f^2+h^2-1) ∧
    f^2*(a^4-64)=16*(f^2-1)^2 := by
  grind

/-- Eliminate the isogeny scale from the two coset-sum formulas. -/
theorem isogeny_parameter {w v A : ℂ} (hw : w ≠ 0) (hv : v ≠ 0)
    (h₁ : A * (v⁻¹-1) = w⁻¹)
    (h₂ : A * (v+v⁻¹-1) = w+w⁻¹-1+15*(w-1)) :
    v^2 = 16*w*(w-1)*(1-v) := by
  field_simp [hw, hv] at h₁ h₂
  apply mul_left_cancel₀ hv
  linear_combination -(v^2-v+1) * h₁ + (1-v) * h₂

private noncomputable def U (w : ℂ) : ℂ := 16 / (w*(w-1))

private theorem rationalEdge {w v : ℂ} (hw : w ≠ 0) (hv : v ≠ 0)
    (hw1 : w ≠ 1) (hv1 : v ≠ 1) (step : v^2 = 16*w*(w-1)*(1-v)) :
    U w / U v - U v = 48 + 4096/U w ∧ U w / U v = -(16*(v-1)^2/v) := by
  constructor <;> dsimp [U] <;> field_simp [hw, hv, sub_ne_zero.mpr hw1, sub_ne_zero.mpr hv1]
  · linear_combination 16 * (v^2-16*v*w*(w-1)-2*v+1) * step
  · linear_combination step
end NormalizedCM

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) {D : CMLattice d} {b : ℂ}

/-- If `b` is `ω = (1 + √-d) / 2` or `ω̄`, then so is `1 - b`. -/
lemma one_sub_eq_quadGen_or_conj (hb : b = quadGen d ∨ b = conj (quadGen d)) :
    1 - b = quadGen d ∨ 1 - b = conj (quadGen d) := by
  rw [conj_quadGen] at hb ⊢
  obtain rfl | rfl := hb <;> simp

variable [PrimeSevenModEight d]

lemma mem_quadInt_of_eq_quadGen_or_conj (hb : b = quadGen d ∨ b = conj (quadGen d)) :
    b ∈ quadInt d := by
  obtain rfl | rfl := hb
  exacts [quadGen_mem_quadInt, conj_mem_quadInt quadGen_mem_quadInt]

/-- For a CM lattice with point `t`, the points `ω t` and `ω̄ t` have order two; here
`ω = (1 + √-d) / 2` is `quadGen d`. -/
lemma isOrderTwo_mul_t (hb : b = quadGen d ∨ b = conj (quadGen d)) : C.IsOrderTwo (b * C.t) where
  notMem := by
    obtain rfl | rfl := hb
    exacts [C.quadGen_mul_t_notMem.1, C.quadGen_mul_t_notMem.2]
  add_self_mem := by
    rw [← mul_add]
    exact C.mul_mem_of_quadInt (mem_quadInt_of_eq_quadGen_or_conj hb) C.two_t_mem

/-- Squared translated abscissa of the half-period selected by b. -/
private noncomputable def landenParameter (C : CMLattice d) (b : ℂ) : ℂ :=
  (℘[C.periodPair] (b * C.t) - ℘[C.periodPair] C.t) ^ 2

private lemma landenParameters (hb : b = quadGen d ∨ b = conj (quadGen d)) :
    let w := C.landenParameter b
    w ≠ 0 ∧ deriv ℘'[C.periodPair] (b * C.t) = 2 * (w - 1) ∧
    deriv ℘'[C.periodPair] ((1-b) * C.t) = 2 * (w⁻¹ - 1) ∧
    3 * C.g₂ = 4 * (w + w⁻¹ - 1) ∧ w * (C.a₁^4 - 64) = 16 * (w-1)^2 := by
  let u := b * C.t
  let v := (1-b) * C.t
  let e := ℘[C.periodPair] C.t
  let f := ℘[C.periodPair] u - e
  let h := ℘[C.periodPair] v - e
  have hu : C.IsOrderTwo u := C.isOrderTwo_mul_t hb
  have hv : C.IsOrderTwo v := C.isOrderTwo_mul_t (one_sub_eq_quadGen_or_conj hb)
  have htu : -v + C.t = u := by dsimp [u, v]; ring
  have hxf : C.translatedX (-v) = f := by rw [translatedX, htu]
  have hpos : -v + C.t ∉ C.Λ := by simpa only [htu] using hu.notMem
  have hneg : -v ∉ C.Λ := fun hv' ↦ hv.notMem (by simpa using neg_mem hv')
  have hprod : f * h = 1 := by
    have hσ := C.sigma_sq_eq_translatedX_mul_theta_sq hpos
    rw [hxf] at hσ
    have hθ : C.θ (-v)^2 = h * C.σ (-v)^2 := by
      simpa only [weierstrassP_neg] using C.theta_sq hneg
    have hnσ : C.σ (-v) ≠ 0 := mt sigma_eq_zero_iff.1 hneg
    apply mul_right_cancel₀ (pow_ne_zero 2 hnσ)
    linear_combination -hσ - f*hθ
  have hne : f ≠ 0 := left_ne_zero_of_mul (hprod.trans_ne one_ne_zero)
  have hder : deriv C.translatedX (-v) = 0 := by
    rw [C.deriv_translatedX, translatedY, htu, (derivWeierstrassP_eq_zero_iff _ hu.notMem).2 hu.add_self_mem]
    ring
  have hquad := C.deriv_translatedX_sq hpos
  rw [hder, hxf, C.a₁_sq] at hquad
  change 0^2 = f * (4 * f^2 + 12*e*f + 4) at hquad
  have hquad' : 4*f^2 + 12*e*f + 4 = 0 :=
    (mul_eq_zero.mp (by simpa using hquad.symm)).resolve_left hne
  have hsum : f+h = -3*e := by
    apply mul_left_cancel₀ hne
    linear_combination hquad' / 4 + hprod
  have hku : deriv ℘'[C.periodPair] u = 6*(e+f)^2-C.g₂/2 := by
    rw [show e+f = ℘[C.periodPair] u by dsimp [f]; ring]
    exact deriv_derivWeierstrassP _ hu.notMem
  have hkv : deriv ℘'[C.periodPair] v = 6*(e+h)^2-C.g₂/2 := by
    rw [show e+h = ℘[C.periodPair] v by dsimp [h]; ring]
    exact deriv_derivWeierstrassP _ hv.notMem
  obtain ⟨ku,kv,hg,hd⟩ := NormalizedCM.curve_parameters hprod hsum C.g₂_eq hku hkv C.a₁_sq
  have hinv : h^2 = (f^2)⁻¹ := by field_simp [hne]; linear_combination (f*h+1)*hprod
  rw [hinv] at kv hg
  exact ⟨pow_ne_zero 2 hne, ku, kv, hg, hd⟩

/-- The fractional ideal generated by `1` and `e / 2`. For `e = ω̄` it is the inverse of the prime
`(2, ω)` above `2`, and for `e = ω` the inverse of the prime `(2, ω̄)`. -/
noncomputable def halfIdeal (e : 𝓞 (QuadField d)) :
    (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ :=
  .mk0 (1 + .spanSingleton (𝓞 (QuadField d))⁰ ((e : QuadField d) / 2))
    (zero_lt_one.trans_le le_self_add).ne'

/-- Let `b` be `ω` or `ω̄`, given by the integer `e` of `ℚ(√-d)`. If the lattice `Λ'` of `D` is `c`
times the product of `halfIdeal e = (1, b / 2)` and the lattice `Λ` of `C`, then `c z ∈ Λ'` if and
only if `z + b t` or `z` lies in `Λ`: indeed `Λ + (b / 2) Λ = Λ + ℤ b t`. Here
`ω = (1 + √-d) / 2`, `t` is the distinguished point of order two of `C` and `scaledIdeal d (c, 𝔞)`
is the module `c 𝔞`. -/
lemma mul_mem_iff_of_halfIdeal (hb : b = quadGen d ∨ b = conj (quadGen d)) {e : 𝓞 (QuadField d)}
    (he : ((e : QuadField d) : ℂ) = b) {c : ℂˣ}
    (hD : D.latticeModule = scaledIdeal d (c, halfIdeal e) * C.latticeModule) (z : ℂ) :
    c * z ∈ D.Λ ↔ z + b * C.t ∈ C.Λ ∨ z ∈ C.Λ := by
  trans ∃ l ∈ C.Λ, ∃ m ∈ C.Λ, l + b / 2 * m = z
  · have h_mem : c * z ∈ D.Λ ↔ c * z ∈ scaledIdeal d (c, halfIdeal e) * C.latticeModule :=
      SetLike.ext_iff.1 hD (c * z)
    -- `using!`, as `latticeModule` has by definition the points of the lattice as elements
    simpa [scaledIdeal, halfIdeal, map_span, one_eq_span, Submodule.sup_mul, mul_assoc,
      mem_span_singleton_mul, he, -map_div₀] using! h_mem
  constructor
  · rintro ⟨l, hl, m, hm, rfl⟩
    -- Modulo `Λ`, multiplication by `b` sends the point `m / 2` to `0` or to `b t`.
    obtain h | h := C.mul_mem_or_mul_sub_t_mem hb (m / 2) (by rwa [add_halves])
    · exact .inr (by simpa [div_mul_eq_mul_div, mul_div_assoc] using add_mem hl h)
    · have h_eq : l + b / 2 * m + b * C.t =
          l + b * (m / 2 - C.t) + (b * C.t + b * C.t) := by ring
      rw [h_eq]
      exact .inl (add_mem (add_mem hl h) (C.isOrderTwo_mul_t hb).add_self_mem)
  · rintro (h | h)
    · exact ⟨z + b * C.t, h, -(C.t + C.t), neg_mem C.two_t_mem, by ring⟩
    · exact ⟨z, h, 0, zero_mem C.Λ, by ring⟩

/-- Transport the squared translated abscissa through the two lattice cosets. -/
private lemma landen_isogeny (hb : b = quadGen d ∨ b = conj (quadGen d)) {c : ℂ} (hc : c ≠ 0)
    (hD : ∀ z : ℂ, c * z ∈ D.Λ ↔ z + b * C.t ∈ C.Λ ∨ z ∈ C.Λ) :
    D.landenParameter b ^ 2 =
      16 * C.landenParameter b * (C.landenParameter b - 1) * (1 - D.landenParameter b) := by
  have hb' : 1 - b = quadGen d ∨ 1 - b = conj (quadGen d) := one_sub_eq_quadGen_or_conj hb
  have h₂ : C.IsOrderTwo ((1 - b) * C.t) := C.isOrderTwo_mul_t hb'
  have h_notMem : c * ((1 - b) * C.t) ∉ D.Λ := by
    simp [hD, ← add_mul, C.t_notMem, h₂.notMem]
  -- The point `(1 - b) t` of `C` goes to the point `(1 - b) t` of `D`.
  have h_point : c * ((1 - b) * C.t) - (1 - b) * D.t ∈ D.Λ := by
    have h_two : c * C.t + c * C.t ∈ D.Λ := by
      simpa only [← mul_add, hD] using Or.inr C.two_t_mem
    have h_cases : (1 - b) * (c * C.t) ∈ D.Λ ∨ (1 - b) * (c * C.t - D.t) ∈ D.Λ :=
      D.mul_mem_or_mul_sub_t_mem hb' (c * C.t) h_two
    simpa only [mul_sub (1 - b), mul_left_comm (1 - b) c, h_notMem, false_or] using h_cases
  have h_bt : b*C.t + (1-b)*C.t = C.t := by ring
  have hk := deriv_derivWeierstrassP_of_two_cosets hc (C.isOrderTwo_mul_t hb).notMem hD
    h_notMem (by simpa only [h_bt] using C.t_notMem) h₂.notMem
  have h_period : ℘[D.periodPair] (c * ((1-b)*C.t)) = ℘[D.periodPair] ((1-b)*D.t) :=
    weierstrassP_congr h_point
  have h_target : deriv ℘'[D.periodPair] (c * ((1-b)*C.t)) =
      deriv ℘'[D.periodPair] ((1-b)*D.t) := by
    rw [deriv_derivWeierstrassP _ h_notMem, deriv_derivWeierstrassP _ (D.isOrderTwo_mul_t hb').notMem, h_period]
  have ht : deriv ℘'[C.periodPair] C.t = 2 := by
    rw [deriv_derivWeierstrassP _ C.t_notMem, C.g₂_eq]; ring
  obtain ⟨hw,hku,hkv,hg,-⟩ := C.landenParameters hb
  obtain ⟨hv,-,hkv',hg',-⟩ := D.landenParameters hb
  rw [h_target, h_bt, ht, hkv, hkv'] at hk
  have hg₂ := g₂_eq_of_two_cosets hc (C.isOrderTwo_mul_t hb).notMem hD
  rw [hku] at hg₂
  apply NormalizedCM.isogeny_parameter (A := c^4) hw hv
  · have hk' := (eq_div_iff (pow_ne_zero 4 hc)).mp hk
    linear_combination hk' / 2
  · have hgg := (eq_div_iff (pow_ne_zero 4 hc)).mp hg₂
    linear_combination (3 * hgg + hg - c^4 * hg') / 4

/-- The lattice of `C` is a multiple of a fractional ideal in the class `𝒞`. -/
def IsInClass (𝒞 : ClassGroup (𝓞 (QuadField d))) : Prop :=
  ∃ (c : ℂˣ) (𝔞 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ),
    ClassGroup.mk (QuadField d) 𝔞 = 𝒞 ∧ C.latticeModule = scaledIdeal d (c, 𝔞)

/-- There is a family of CM lattices indexed by the ideal classes, with the lattice of index `𝒞`
a multiple of an ideal in the class `𝒞` (`IsInClass`), that contains the given lattice `C`. -/
lemma exists_forall_isInClass : ∃ D : ClassGroup (𝓞 (QuadField d)) → CMLattice d,
    (∀ 𝒞 : ClassGroup (𝓞 (QuadField d)), (D 𝒞).IsInClass 𝒞) ∧
    ∃ 𝒞 : ClassGroup (𝓞 (QuadField d)), D 𝒞 = C := by
  obtain ⟨⟨c, 𝔞⟩, hC⟩ := C.exists_latticeModule_eq_scaledIdeal
  classical
  have h_choice (𝒞 : ClassGroup (𝓞 (QuadField d))) : ∃ D : CMLattice d, D.IsInClass 𝒞 := by
    refine ClassGroup.induction (QuadField d) (fun 𝔟 ↦ ?_) 𝒞
    obtain ⟨D, u, hD⟩ := QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal 𝔟
    exact ⟨D, u, 𝔟, rfl, hD⟩
  choose D hD using h_choice
  -- Replace the datum in the class of `C` by `C`.
  refine ⟨Function.update D (ClassGroup.mk (QuadField d) 𝔞) C, ?_, _, Function.update_self ..⟩
  exact (Function.forall_update_iff D fun 𝒞 D' ↦ D'.IsInClass 𝒞).2
    ⟨⟨c, 𝔞, rfl, hC⟩, fun 𝒞 _ ↦ hD 𝒞⟩

variable {C} in
/-- If the ideal class of the CM lattice `D` (in the sense of `IsInClass`) is that of `C` times the
class of the fractional ideal `𝔟`, then the lattice of `D` is a multiple of `𝔟` times the lattice
of `C`. -/
lemma IsInClass.exists_eq_scaledIdeal_mul {𝒞 : ClassGroup (𝓞 (QuadField d))}
    {𝔟 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ} (hC : C.IsInClass 𝒞)
    (hD : D.IsInClass (ClassGroup.mk (QuadField d) 𝔟 * 𝒞)) :
    ∃ c : ℂˣ, D.latticeModule = scaledIdeal d (c, 𝔟) * C.latticeModule := by
  -- `u 𝔞` is the lattice of `C` and `v 𝔞'` that of `D`.
  obtain ⟨u, 𝔞, rfl, hC⟩ := hC
  obtain ⟨v, 𝔞', h𝔞', hD⟩ := hD
  have h_class : ClassGroup.mk (QuadField d) (𝔟 * 𝔞 / 𝔞') = 1 := by
    rw [map_div, map_mul, h𝔞', div_self']
  -- The ideal `𝔟 𝔞 / 𝔞'` is principal, so a multiple of it fixes the lattice of `D`.
  obtain ⟨w, hw⟩ := exists_eq_scaledIdeal_mul_of_mk_eq_one h_class D.latticeModule
  refine ⟨w * v / u, ?_⟩
  calc D.latticeModule
      = scaledIdeal d (w, 𝔟 * 𝔞 / 𝔞') * scaledIdeal d (v, 𝔞') := by
        rw [← hD]
        exact hw
    _ = scaledIdeal d (w * v, 𝔟 * 𝔞) := by
        rw [← map_mul, Prod.mk_mul_mk, div_mul_cancel]
    _ = scaledIdeal d (w * v / u, 𝔟) * C.latticeModule := by
        rw [hC, ← map_mul, Prod.mk_mul_mk, div_mul_cancel]

/-- The class of the half ideal acts by the degree-two Landen equation on
the squared translated abscissas. -/
private lemma exists_class_landenParameter (b : ℂ) (hb : b = quadGen d ∨ b = conj (quadGen d)) :
    ∃ g : ClassGroup (𝓞 (QuadField d)), ∀ {C D : CMLattice d} {j},
      C.IsInClass j → D.IsInClass (g*j) →
      D.landenParameter b ^ 2 =
        16 * C.landenParameter b * (C.landenParameter b - 1) * (1 - D.landenParameter b) := by
  obtain ⟨e, he⟩ : ∃ e : 𝓞 (QuadField d), ((e : QuadField d) : ℂ) = b :=
    mem_quadInt_of_eq_quadGen_or_conj hb
  refine ⟨ClassGroup.mk (QuadField d) (halfIdeal e), fun {C D j} hC hD ↦ ?_⟩
  obtain ⟨c, hc⟩ := hC.exists_eq_scaledIdeal_mul hD
  exact C.landen_isogeny hb c.ne_zero (C.mul_mem_iff_of_halfIdeal hb he hc)

/-- The discriminant of the normalized CM curve has norm one at every prime. -/
lemma norm_disc_eq_one {p : ℕ} [Fact p.Prime] {d : ℕ} (C : CMLattice d) [PrimeSevenModEight d]
    (ι : ℂ →+* ℂ_[p]) : ‖ι C.a₁ ^ 4 - 64‖ = 1 := by
  obtain ⟨D,hD,j,rfl⟩ := C.exists_forall_isInClass
  let b := quadGen d
  have hb : b = quadGen d ∨ b = conj (quadGen d) := .inl rfl
  obtain ⟨g,hg⟩ := exists_class_landenParameter b hb
  let f := Equiv.mulLeft g
  let w (i : ClassGroup (𝓞 (QuadField d))) := (D i).landenParameter b
  have h0 (i) : w i ≠ 0 := ((D i).landenParameters hb).1
  have step (i) : w (f i)^2 = 16*w i*(w i-1)*(1-w (f i)) := hg (hD i) (hD _)
  have h1 (i) : w i ≠ 1 := by
    intro h
    simpa [h] using step (f.symm i)
  have edges (i) := NormalizedCM.rationalEdge (h0 i) (h0 _) (h1 i) (h1 _) (step i)
  let x (i : ClassGroup (𝓞 (QuadField d))) := ι (NormalizedCM.U (w i))
  have hx (i) : x i ≠ 0 := (map_ne_zero ι).mpr
    (div_ne_zero (by norm_num) (mul_ne_zero (h0 i) (sub_ne_zero.mpr (h1 i))))
  have unit := Weber.norm_div_eq_one f (IsUltrametricDist.norm_natCast_le_one ℂ_[p] 48)
    (IsUltrametricDist.norm_natCast_le_one ℂ_[p] 4096) (by norm_num) hx
    (fun i ↦ by simpa [x,map_ofNat] using congrArg ι (edges i).1) (f.symm j)
  have ratio := (edges (f.symm j)).2
  rw [f.apply_symm_apply] at ratio unit
  have hd := ((D j).landenParameters hb).2.2.2.2
  have hdisc : 16*(w j-1)^2/w j = (D j).a₁^4-64 :=
    (div_eq_iff (h0 j)).2 (hd.symm.trans (mul_comm ..))
  rw [norm_sub_rev (ι (D j).a₁^4) 64]
  simpa [x, ← map_div₀, ratio, hdisc, map_ofNat] using unit

end CMLattice

/-- For a prime `p`, an element of `ℂ_[p]` of the form `x u + y v` with `x, y` integral and
`‖u‖, ‖v‖ < 1` has norm `< 1`. -/
lemma norm_lt_one_of_eq_mul_add_mul {p : ℕ} [Fact p.Prime] {x y : ℂ_[p]} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) {u v z : ℂ_[p]} (hz : z = x * u + y * v) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖z‖ < 1 := by
  subst hz
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · exact (norm_mul x u).trans_lt ((mul_le_of_le_one_left (norm_nonneg u) hx).trans_lt hu)
  · exact (norm_mul y v).trans_lt ((mul_le_of_le_one_left (norm_nonneg v) hy).trans_lt hv)

end New

end GoodReduction

end
