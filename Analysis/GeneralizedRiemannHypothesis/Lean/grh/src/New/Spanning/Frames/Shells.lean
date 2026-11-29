import New.Spanning.Frames.Gains
import New.Spanning.Frames.WeightedShells

/-! Sum the local estimate over a countable family of single gauge balls with
summable inverse powers of their heights. -/

noncomputable section
namespace New.Floors
open MeasureTheory ENNReal Fintype PlaceData Finset Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {I : Type} [Fintype I]

/-- Normalizing factor in the one-frame bound. -/
def PlaceData.shellNormalization (F : PlaceData ι T m) (W : T.G → EuclideanSpace ℂ I) : ℝ≥0∞ :=
  (∏ l ∈ range 𝔰.ϱ, F.floorModulus l) * P.kernelBound ^ (card F.FreeIndex * 𝔰.ϱ) * F.pairingNormSq W

/-- One set of positions with an auxiliary gauge and a depth certificate. -/
structure Gauge.IsShell (Γ : Gauge F) (j : ℕ) (p q : ℕ → Aˣ) (W : T.G → EuclideanSpace ℂ I)
    (S : Set T.G) (H : ℝ≥0∞) : Prop where
  one_le_height : 1 ≤ H
  height_ne_top : H ≠ ∞
  exists_gauge : ∃ Γ' : Gauge F, S ⊆ Γ'.positionsOfSize ∧ Γ'.loss ≤ Γ.loss * H ^ 2
  hasDeepVector : ∀ x ∈ S, ∀ t : ℝ≥0∞, t < 1 → Γ.loss ^ (1200 * 𝔰.n ^ 2) ≤
    t ^ (400 * 𝔰.n ^ 2) * H → F.HasDeepVector j p q W x (t ^ 2)⁻¹

variable [F.groupMeasure.IsHaarMeasure] {Γ : Gauge F} {j r : ℕ} {p q : ℕ → Aˣ}
  {W : T.G → EuclideanSpace ℂ I} {f : T.G → ℝ≥0∞} {e V : ℝ≥0∞}

private theorem shellBudgets {n r v : ℕ} (hn : 0 < n) (hr : 9 * 10 ^ 7 * n ^ 4 + r ≤ v) :
    r + 400 * n ^ 2 * (50000 * n ^ 2 + 9 * n) ≤ v ∧
    (1500000 * n ^ 3 + 25000 * n ^ 2 + 1) + 1200 * n ^ 2 * (50000 * n ^ 2 + 9 * n) + 1 ≤
      4 * 10 ^ 8 * n ^ 4 := by
  have h₁ : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  have h₂ := Nat.pow_le_pow_right hn (show 2 ≤ 4 by decide)
  have h₃ := Nat.pow_le_pow_right hn (show 3 ≤ 4 by decide)
  constructor <;> grind only

private theorem frameFactors {L V t N K B H : ℝ≥0∞} {v n : ℕ} :
    V * t ^ v * N * K * L ^ (1500000 * n ^ 3) * (L * H ^ 2) ^ (25000 * n ^ 2) * B * L =
      V * (N * K * B) * L ^ (1500000 * n ^ 3 + 25000 * n ^ 2 + 1) * t ^ v * H ^ (50000 * n ^ 2) := by
  ring

/-- The finite application takes ideal indices for `H`, the real application powers of two. -/
theorem Gauge.lintegral_le_of_shells {J : Type*} {S : J → Set T.G} {H : J → ℝ≥0∞}
    (hS : ∀ i, Γ.IsShell j p q W (S i) (H i)) (h_cover : f.support ⊆ ⋃ i, S i)
    (h_sum : ∑' i, (H i)⁻¹ ^ (9 * 𝔰.n) ≤ 2)
    (hW : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p) (hq : Γ.IsHead j q)
    (h_mass : F.FloorMassLe j V 1) (hV : 1 ≤ V)
    (hf : ∀ x : T.G, f x ≤ F.formMajorant j p q W x)
    (h_gain : e < 1 → ∀ x ∈ F.positions,
      f x ^ 2 ≤ (V * e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x)
    (hr : 9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent) :
    F.headDensity j p q * ∫⁻ x, f x ∂F.groupMeasure ≤
      V * min 1 e ^ r * Γ.loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) * F.shellNormalization W := by
  let a := 400 * 𝔰.n ^ 2
  let b := 1200 * 𝔰.n ^ 2
  let d := 50000 * 𝔰.n ^ 2
  let s := 9 * 𝔰.n
  let u := 1500000 * 𝔰.n ^ 3 + 25000 * 𝔰.n ^ 2 + 1
  let C := V * F.shellNormalization W * Γ.loss ^ u
  have hn : 0 < 𝔰.n := Nat.succ_pos _
  obtain ⟨hv, budget⟩ := shellBudgets hn hr
  have HH (i : J) : H i ≠ 0 := (one_pos.trans_le (hS i).one_le_height).ne'
  have part (i : J) : F.headDensity j p q * ∫⁻ x in S i, f x ∂F.groupMeasure ≤
      (C * min 1 e ^ r * Γ.loss ^ (b * (d+s))) * (H i)⁻¹ ^ s := by
    obtain ⟨Γ', hsub, hscale⟩ := (hS i).exists_gauge
    have pos {x} (hx : x ∈ S i) : x ∈ F.positions := (hsub hx).1
    have frame {t : ℝ≥0∞} (ht : ∀ x ∈ S i,
        f x ^ 2 ≤ (V * t ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q W x) :
        F.headDensity j p q * ∫⁻ x in S i, f x ∂F.groupMeasure ≤ C * t ^ F.volumeExponent * H i ^ d := by
      grw [Γ.headDensity_mul_lintegral_le_mul_pairingNormSq Γ' hW hj hq hsub ht, hscale]
      exact le_of_eq frameFactors
    apply WeightedShells.piece (a := a) (min_le_left 1 e) (HH i) (hS i).height_ne_top
      (by dsimp [a]; positivity) hv
    · apply frame
      intro x hx
      rcases lt_or_ge e 1 with h | h
      · simpa [min_eq_right h.le] using h_gain h x (pos hx)
      · rw [min_eq_left h, one_pow, mul_one]
        exact (pow_le_pow_left' (hf x) 2).trans (Γ.formMajorant_sq_le_of_floorMassLe hW hj hp (pos hx) h_mass)
    · intro t ht hcost
      apply frame
      intro x hx
      have hdeep := (hS i).hasDeepVector x hx t ht hcost
      refine (pow_le_pow_left' (hf x) 2).trans ((Γ.formMajorant_sq_le_of_hasDeepVector
        hW hj hp (pos hx) h_mass hV hdeep).trans_eq ?_)
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2]
      ac_rfl
  have total := WeightedShells.cover (w := fun i ↦ (H i)⁻¹ ^ s)
    (fun i ↦ pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (hS i).height_ne_top)) ofNat_ne_top h_sum h_cover part
  calc
    _ ≤ C * min 1 e ^ r * Γ.loss ^ (b * (d+s)) * 2 := total
    _ ≤ V * min 1 e ^ r * Γ.loss ^ (u + b*(d+s) + 1) * F.shellNormalization W := by
      grw [Γ.two_le_loss]
      rw [pow_succ, pow_add]
      dsimp only [C]
      exact le_of_eq (by ac_rfl)
    _ ≤ _ := by
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_right₀ Γ.one_le_loss budget) _) _

end New.Floors
end
