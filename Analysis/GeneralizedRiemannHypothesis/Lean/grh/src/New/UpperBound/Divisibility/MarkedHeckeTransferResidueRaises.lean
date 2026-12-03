import New.UpperBound.Divisibility.HeckeTransferResidueDivisibility

/-!
# Divisibility of the actual marked Hecke action from its residue row

A vanishing residue row improves the estimate at the step that moves
the marked Hecke operator onto the lift datum. The gain survives the
original rescaling and the marked double-coset sum.
-/

noncomputable section

namespace New.Data

open NumberField Padic Module Finset Real Gf Kernel
open scoped Classical

variable {P : Parameters} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)}
  (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [Module.Finite ℚ_[p] L]

omit [PadicPlace p] in
/-- The final scalar in the literal transfer row supplies a prime-power
divisibility certificate for every coordinate through its exponent. -/
theorem heckeTransferPrefixOver_zero_residue_of_le_finalScale
    (l : FinPlace D.E) (halfDeg j h : ℕ) (χ : ℕ → integralClosure ℤ_[p] L)
    (hh : h ≤ D.transferExponent p - (j + 1) * (D.f * D.ceilLogLifts p * D.t)) (i : ℕ) :
    padicResidueCoordinates L h ((D.heckeTransferPrefixOver l p halfDeg χ j).getD i 0) =
      padicResidueCoordinates L h 0 := by
  let a := D.transferExponent p - (j + 1) * (D.f * D.ceilLogLifts p * D.t)
  let O := integralClosure ℤ_[p] L
  have hMap (row : List O) : (row.map (fun c ↦ (p : O)^a * c)).getD i 0 =
      (p : O)^a * row.getD i 0 := by
    simpa only [mul_zero] using
      (List.getD_map (l := row) (d := (0 : O)) (n := i) (fun c ↦ (p : O)^a * c))
  have hZero (z : O) : padicResidueCoordinates L h ((p : O)^a * z) = padicResidueCoordinates L h 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hh
    funext b
    apply padicResidueCoordinates_congr L h (z := (p : O)^d * z)
    have hd' : a = h + d := hd
    simp only [sub_zero, hd', pow_add, Algebra.smul_def, map_pow, map_natCast, mul_assoc]
  dsimp only [heckeTransferPrefixOver]
  rw [hMap]
  exact hZero _

/-- At the marked-place induction step for the literal lift datum, a
zero residue row modulo `p^h` gains `h` after the original Hecke scaling
and the double-coset sum. -/
theorem IsMarked.ω_heckeTransferPrefix_mem_raises_of_zero_residue
    (hΛ : D.IsMarked Λ) (ϑ : D.TameChar) (j halfDeg h : ℕ) (l : Λ)
    (hl_split : star l.val ≠ l.val)
    (a : Fin (Fintype.card (Λ × Fin D.m)) → integralClosure ℤ_[p] L)
    (hRead :
      (D.heckeTransferPrefixOver l.val p halfDeg (markedHeckeTransferAtStage a l.2) j).map
          (heckeTransferIntegralEmbedding L) =
        (hΛ.heckeTransferCoefficientPrefix l.2 ϑ halfDeg j).map
          (fun (c : embValRing) ↦ ιₚ (c : ℂ)))
    (hZero : ∀ i ≤ D.ceilLogLifts p,
      padicResidueCoordinates L h
        ((D.heckeTransferPrefixOver l.val p halfDeg (markedHeckeTransferAtStage a l.2) j).getD i 0) =
          padicResidueCoordinates L h 0)
    {ψ : (D.homX j).finitePart} {g : (l' : Λ) → GL (D.X (j + 1)) (LocField l'.val)} {β : ℝ}
    (hRaises : ∀ i ≤ D.ceilLogLifts p, ∀ u ∈ basicDoubleCoset (D.X (j + 1)) l.val i,
      (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem (g * Pi.mulSingle l u)) ψ ∈
        (D.liftKernel ϑ j).raises 1 1 ((p : ℝ)^β)) :
    let c := hΛ.heckeTransferCoefficientPrefix l.2 ϑ halfDeg j
    let s : ℂ := p ^ heckeScalingExponent l.val / p ^ D.transferExponent p
    let T : Module.End ℂ (D.homX j).finitePart :=
      ∑ i ≤ D.ceilLogLifts p, (((c.getD i 0 : embValRing) : ℂ) * s) •
        heckeSplit (liftTargetRep ϑ j) hl_split i
    (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem g) (T ψ) ∈
      (D.liftKernel ϑ j).raises 1 1
        ((p : ℝ) ^ (D.transferExponent p - heckeScalingExponent l.val + β - h)) := by
  let c := hΛ.heckeTransferCoefficientPrefix l.2 ϑ halfDeg j
  let s : ℂ := p ^ heckeScalingExponent l.val / p ^ D.transferExponent p
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  have hScale : ‖ιₚ s‖ = (p : ℝ) ^ (D.transferExponent p - heckeScalingExponent l.val : ℝ) := by
    simp [s, rpow_sub, NeZero.pos, norm_p_eq_inv, div_eq_mul_inv, mul_comm]
  dsimp only
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine sum_mem fun i hi ↦ smul_mem_raises (B := (p : ℝ)^β) _ ?_ ?_
  · exact hΛ.ω_heckeSplit_mem_raises ϑ j l hl_split i (hRaises i (mem_Iic.1 hi))
  · change ‖ιₚ (((c.getD i 0 : embValRing) : ℂ) * s)‖ * (p : ℝ)^β ≤ _
    have hC :
        ‖ιₚ ((c.getD i 0 : embValRing) : ℂ)‖ ≤ ((p : ℝ)⁻¹)^h :=
      hΛ.norm_heckeTransferCoefficientPrefix_le_of_zero_residue L l.2 ϑ halfDeg j h i a hRead
        (hZero i (mem_Iic.1 hi))
    rw [map_mul, norm_mul, hScale]
    calc
      _ ≤ ((p : ℝ)⁻¹)^h * (p : ℝ)^(D.transferExponent p - heckeScalingExponent l.val : ℝ) *
          (p : ℝ)^β := by gcongr
      _ = _ := by
        rw [inv_pow, ← rpow_natCast, ← rpow_neg hp₀.le, ← rpow_add hp₀, ← rpow_add hp₀]
        congr 1
        ring

/-- The zero residues forced by the final scale cancel that part of the
denominator loss in the actual marked coset sum. -/
theorem IsMarked.ω_heckeTransferPrefix_mem_raises_of_live_stage
    (hΛ : D.IsMarked Λ) (ϑ : D.TameChar) (j halfDeg : ℕ) (hj : j < D.m) (l : Λ)
    (hl_split : star l.val ≠ l.val)
    (a : Fin (Fintype.card (Λ × Fin D.m)) → integralClosure ℤ_[p] L)
    (hRead :
      (D.heckeTransferPrefixOver l.val p halfDeg (markedHeckeTransferAtStage a l.2) j).map
          (heckeTransferIntegralEmbedding L) =
        (hΛ.heckeTransferCoefficientPrefix l.2 ϑ halfDeg j).map
          (fun (c : embValRing) ↦ ιₚ (c : ℂ)))
    {ψ : (D.homX j).finitePart} {g : (l' : Λ) → GL (D.X (j + 1)) (LocField l'.val)} {β : ℝ}
    (hRaises : ∀ i ≤ D.ceilLogLifts p, ∀ u ∈ basicDoubleCoset (D.X (j + 1)) l.val i,
      (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem (g * Pi.mulSingle l u)) ψ ∈
        (D.liftKernel ϑ j).raises 1 1 ((p : ℝ)^β)) :
    let c := hΛ.heckeTransferCoefficientPrefix l.2 ϑ halfDeg j
    let s : ℂ := p ^ heckeScalingExponent l.val / p ^ D.transferExponent p
    let T : Module.End ℂ (D.homX j).finitePart :=
      ∑ i ≤ D.ceilLogLifts p, (((c.getD i 0 : embValRing) : ℂ) * s) •
        heckeSplit (liftTargetRep ϑ j) hl_split i
    (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem g) (T ψ) ∈
      (D.liftKernel ϑ j).raises 1 1
        ((p : ℝ) ^ (↑((j + 1) * (D.f * D.ceilLogLifts p * D.t)) - heckeScalingExponent l.val + β)) := by
  let u := (j + 1) * (D.f * D.ceilLogLifts p * D.t)
  let h := D.transferExponent p - u
  have hScale : (D.transferExponent p : ℝ) - heckeScalingExponent l.val + β - (h : ℝ) =
      (u : ℝ) - heckeScalingExponent l.val + β := by
    dsimp only [h]
    rw [Nat.cast_sub (mul_le_transferExponent (D := D) (p := p) (Nat.succ_le_of_lt hj))]
    ring
  have hGain := hΛ.ω_heckeTransferPrefix_mem_raises_of_zero_residue L ϑ j halfDeg h l hl_split
    a hRead (fun i _ ↦ heckeTransferPrefixOver_zero_residue_of_le_finalScale L l.val halfDeg j h
      (markedHeckeTransferAtStage a l.2) le_rfl i) hRaises
  dsimp only at hGain
  rw [hScale] at hGain
  exact hGain

end New.Data
