import ModuleStep
import SelmerDescent

/-! Actual finite-length modules yield the profiles used in the abstract descent. -/

namespace TwoPrecision

variable {O A : Type*} [CommRing O] [AddCommGroup A] [Module O A]

/-- A witness of order `a` makes all the truncations up to `a` strictly increase. -/
lemma torsionBy_pow_lt_of_last_witness (π : O) {b k : ℕ} (hk : k ≤ b)
    (x : A) (hlast : π ^ b • x ≠ 0) (hkill : π ^ (b + 1) • x = 0) :
    Submodule.torsionBy O A (π ^ k) < Submodule.torsionBy O A (π ^ (k + 1)) := by
  apply lt_of_le_of_ne
  · intro y hy
    change π ^ (k + 1) • y = 0
    rw [pow_succ', mul_smul, show π ^ k • y = 0 from hy, smul_zero]
  · intro heq
    let y := π ^ (b - k) • x
    have hy : y ∈ Submodule.torsionBy O A (π ^ (k + 1)) := by
      change π ^ (k + 1) • (π ^ (b - k) • x) = 0
      rw [← mul_smul, ← pow_add, show k + 1 + (b - k) = b + 1 by omega, hkill]
    rw [← heq] at hy
    change π ^ k • (π ^ (b - k) • x) = 0 at hy
    rw [← mul_smul, ← pow_add, show k + (b - k) = b by omega] at hy
    exact hlast hy

variable [IsArtinian O A] [IsNoetherian O A]

/-- The actual length at each truncation is finite. -/
lemma truncLength_ne_top (π : O) (k : ℕ) : truncLength O A π k ≠ ⊤ :=
  Module.length_ne_top

/-- If `a` is the first killing exponent, the top module has length at least `a`. -/
lemma least_killing_exponent_le_length (π : O) {a : ℕ}
    (hk : ∀ x : A, π ^ a • x = 0) (hmin : ∀ k < a, ¬ ∀ x : A, π ^ k • x = 0) :
    a ≤ (Module.length O A).toNat := by
  classical
  cases a with
  | zero => exact Nat.zero_le _
  | succ b =>
    obtain ⟨x, hx⟩ := not_forall.mp (hmin b b.lt_succ_self)
    have hstep (k : ℕ) (hle : k ≤ b) :
        (truncLength O A π k).toNat < (truncLength O A π (k + 1)).toNat := by
      have hh : truncLength O A π k < truncLength O A π (k + 1) := by
        simpa only [truncLength, Module.length_submodule] using
          (Submodule.height_strictMono (torsionBy_pow_lt_of_last_witness π hle x hx (hk x)))
      apply ENat.natCast_lt_natCast.mp
      rwa [ENat.natCast_toNat (truncLength_ne_top π k),
        ENat.natCast_toNat (truncLength_ne_top π (k + 1))]
    have hchain (k : ℕ) (hle : k ≤ b + 1) : k ≤ (truncLength O A π k).toNat := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (hstep k (by omega)))
    simpa only [truncLength_of_killed π (b + 1) hk] using hchain (b + 1) le_rfl

/-- Profile of the actual `π^k`-torsion submodules of a finite-length module
killed by `π^e`. Its exponent is the least exponent that kills the module. -/
noncomputable def moduleProfile (π : O) (e : ℕ) (htop : ∀ x : A, π ^ e • x = 0) : Profile e := by
  classical
  let h : ∃ k : ℕ, ∀ x : A, π ^ k • x = 0 := ⟨e, htop⟩
  let a := Nat.find h
  have hk : ∀ x : A, π ^ a • x = 0 := Nat.find_spec h
  have hmin (k : ℕ) (hlt : k < a) : ¬ ∀ x : A, π ^ k • x = 0 := Nat.find_min h hlt
  have hL := truncLength_of_killed π e htop
  refine { lengthAt := fun k => (truncLength O A π k).toNat
           exponent := a
           exponent_le_e := Nat.find_min' h htop
           exponent_le_length := ?_
           exponent_pos := ?_
           stabilizes := ?_ }
  · rw [hL]
    exact least_killing_exponent_le_length π hk hmin
  · intro hpos
    by_contra! hz
    have hzero : a = 0 := by omega
    have hevery (x : A) : x = 0 := by simpa only [hzero, pow_zero, one_smul] using hk x
    have : Subsingleton A := ⟨fun x y => (hevery x).trans (hevery y).symm⟩
    simp only [hL, Module.length_eq_zero, ENat.toNat_zero, Nat.lt_irrefl] at hpos
  · intro k hak _
    rw [hL, truncLength_of_killed π k (killed_of_le π hak hk)]

/-- Actual top lengths and killing exponents are exposed for the one-prime step. -/
lemma moduleProfile_top (π : O) {e : ℕ} (h : ∀ x : A, π ^ e • x = 0) :
    (moduleProfile π e h).lengthAt e = (Module.length O A).toNat := by
  change (truncLength O A π e).toNat = _
  rw [truncLength_of_killed π e h]

lemma moduleProfile_kills (π : O) {e : ℕ} (h : ∀ x : A, π ^ e • x = 0) :
    ∀ x : A, π ^ (moduleProfile π e h).exponent • x = 0 := by
  classical
  exact Nat.find_spec (show ∃ k : ℕ, ∀ x : A, π ^ k • x = 0 from ⟨e, h⟩)

lemma moduleProfile_min (π : O) {e k : ℕ} (h : ∀ x : A, π ^ e • x = 0)
    (hk : ∀ x : A, π ^ k • x = 0) : (moduleProfile π e h).exponent ≤ k := by
  classical
  exact Nat.find_min' (show ∃ k : ℕ, ∀ x : A, π ^ k • x = 0 from ⟨e, h⟩) hk

variable {B : Type*} [AddCommGroup B] [Module O B] [IsArtinian O B] [IsNoetherian O B]

/-- The slope-zero estimate is valid for any linear inclusion of top modules. -/
lemma moduleProfile_rank_le_of_injective (π : O) {e : ℕ}
    (hA : ∀ x : A, π ^ e • x = 0) (hB : ∀ x : B, π ^ e • x = 0)
    (f : B →ₗ[O] A) (hf : Function.Injective f) :
    (moduleProfile π e hB).rank ≤ (moduleProfile π e hA).rank := by
  apply Profile.rank_le_of_inclusion_data
  · rw [moduleProfile_top π hB, moduleProfile_top π hA]
    exact ENat.toNat_le_toNat (Module.length_le_of_injective f hf) Module.length_ne_top
  · intro h
    rw [moduleProfile_top π hB, moduleProfile_top π hA] at h
    have hlength : Module.length O B = Module.length O A := by
      simpa only [ENat.natCast_toNat (Module.length_ne_top (R := O) (M := B)),
        ENat.natCast_toNat (Module.length_ne_top (R := O) (M := A))] using
          congrArg (fun t : ℕ => (t : ℕ∞)) h
    have hsurj : Function.Surjective f := by
      apply LinearMap.range_eq_top.mp
      by_contra hn
      have hlt := Submodule.length_lt hn
      have hr := (LinearEquiv.ofInjective f hf).length_eq
      rw [← hr, hlength] at hlt
      exact (lt_irrefl _ hlt)
    apply Nat.le_antisymm
    · apply moduleProfile_min
      intro x
      apply hf
      rw [map_smul, map_zero, moduleProfile_kills π hA]
    · apply moduleProfile_min
      intro x
      obtain ⟨y, rfl⟩ := hsurj x
      rw [← map_smul, moduleProfile_kills π hB, map_zero]

/-- Positive lengths are finite, so inequalities of the actual module lengths
and truncated module lengths give the strict rank decrease. -/
lemma moduleProfile_rank_lt (π : O) {e : ℕ}
    (hA : ∀ x : A, π ^ e • x = 0) (hB : ∀ x : B, π ^ e • x = 0)
    (hTop : Module.length O B ≤ Module.length O A)
    (hCut : truncLength O B π (moduleProfile π e hA).exponent <
      truncLength O A π (moduleProfile π e hA).exponent) :
    (moduleProfile π e hB).rank < (moduleProfile π e hA).rank := by
  apply Profile.rank_lt_of_two_precisions
  · rw [moduleProfile_top π hB, moduleProfile_top π hA]
    exact ENat.toNat_le_toNat hTop Module.length_ne_top
  · apply ENat.natCast_lt_natCast.mp
    change ((truncLength O B π _).toNat : ℕ∞) < ((truncLength O A π _).toNat : ℕ∞)
    rwa [ENat.natCast_toNat (truncLength_ne_top π _),
      ENat.natCast_toNat (truncLength_ne_top π _)]

end TwoPrecision
