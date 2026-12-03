import New.UpperBound.Divisibility.MarkedHeckeTransferResidueRaises

/-!
# Transfer through a list of marked places with a live-stage loss

The same local character array supplies the literal transfer rows at
every marked place in the induction. Their final prime factors reduce
the loss for the original scaled operator on the source.
-/

noncomputable section

namespace New.Data

open NumberField Finset Real SiegelWeil Gf Parameters Kernel
open scoped Classical

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)} {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}

set_option maxHeartbeats 600000 in
/-- Move the original scaled Hecke operators through a live lift
using the finite rows, with the stage-specific cost for each place. -/
theorem IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator_of_finite_transfer
    (H : IsWeakChainDatum ϑ Ψ) (hQ : p.Coprime ϑ.normQ) (hΛ : D.IsMarked Λ)
    (j : ℕ) (hj : j < D.m) {L : List Λ} (hL : L.Nodup) :
    let u : ℕ := (j + 1) * (D.f * D.ceilLogLifts p * D.t)
    ∃ t : Module.End ℂ (D.homX j).finitePart, ∀ x ∈ Ψ.support,
      let newDatum := t (D.translateDatum x j)
      let k := D.liftKernel ϑ j
      let C (e : ℕ) := chain (D.liftKernel ϑ) (D.translateDatum x) e
      (∀ a : Gf D.E (D.X j), ∀ b ∈ stdLevel D.E (D.X (j + 1)),
        k.ω (a, b) newDatum = t (k.ω (a, b) (D.translateDatum x j))) ∧
      (∀ y : D.SourceForm,
        k.lift newDatum (C j y.val) = C (j + 1) ((L.map hΛ.scaledHeckeOperator).prod y)) ∧
      ∀ g : (l : Λ) → GL (D.X (j + 1)) (LocField l.val),
        (∀ l : Λ,
          if l ∈ L then
            g l = 1
          else
            ∃ i ≤ D.ceilLogLifts p, g l ∈ basicDoubleCoset (D.X (j + 1)) l.val i) →
        k.ω (1, ofSplitPlaces hΛ.star_notMem g) newDatum ∈
          k.raises 1 1 ((p : ℝ)^((L.map fun l : Λ ↦ ((u : ℝ) - heckeScalingExponent l.val)).sum +
            ∑ l ∈ Λ, heckeScalingExponent l + liftLoss Λ j)) := by
  obtain ⟨F, hFin, _, a, _, _, _, _, _, _, _, _, _, hRead⟩ :=
    hΛ.exists_finiteLocalHeckeTransfer ϑ.toTameChar 1 Nat.zero_lt_one
  let u := (j + 1) * (D.f * D.ceilLogLifts p * D.t)
  let k := D.liftKernel ϑ j
  let ρ : Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart :=
    liftTargetRep ϑ.toTameChar j
  induction L with
  | nil =>
    refine ⟨1, fun x hx ↦ ⟨by simp, fun y ↦ by simp [chain, compUpTo], fun g hg ↦ ?_⟩⟩
    obtain ⟨hp_M, hp_N, _⟩ := hΛ.not_dvd_M_mul_N
    have hStd : (D.translateDatum x j).val ∈ standardData (D.homX j) 1 :=
      H.translateDatum_mem_standardData hQ hp_N hx j (.inr hp_M)
    simpa using hΛ.ω_ofSplitPlaces_mem_raises ϑ hStd (by simpa using hg)
  | cons l L ih =>
    obtain ⟨hl, hL⟩ := List.nodup_cons.1 hL
    obtain ⟨t, ht⟩ := ih hL
    have hlSplit : star l.val ≠ l.val := hΛ.isSplit l.2
    obtain ⟨halfDeg, _, _, hTransfer⟩ :=
      H.exists_heckeTransferCoefficientPrefix hQ hΛ l.2 hlSplit hj
    let c := hΛ.heckeTransferCoefficientPrefix l.2 ϑ.toTameChar halfDeg j
    let s : ℂ := p ^ heckeScalingExponent l.val / p ^ D.transferExponent p
    let T : Module.End ℂ (D.homX j).finitePart :=
      ∑ i ≤ D.ceilLogLifts p, (((c.getD i 0 : embValRing) : ℂ) * s) • heckeSplit ρ hlSplit i
    refine ⟨T * t, fun x hx ↦ ?_⟩
    obtain ⟨htComm, htLift, htRaises⟩ := ht x hx
    let ψ := t (D.translateDatum x j)
    have hFix (b : Gf D.E (D.X (j + 1))) (hb : b ∈ maxCompactAt (D.X (j + 1)) l.val) :
        k.ω (1, b) (D.translateDatum x j) = D.translateDatum x j :=
      H.liftKernel_omega_translateDatum_of_mem_maxCompactAt hQ hΛ l.2 hx j hb
    have hSph : ψ ∈ levelSpace ρ (maxCompactAt (D.X (j + 1)) l.val) := by
      apply mem_levelSpace.2
      intro b
      simpa [ρ, k, ψ] using (htComm 1 b b.2.1).trans (congrArg t (hFix b b.2))
    refine ⟨fun w b hb ↦ ?_, fun y ↦ ?_, fun g hg ↦ ?_⟩
    · have hComm (i : ℕ) : k.ω (w, b) (heckeSplit ρ hlSplit i ψ) =
          heckeSplit ρ hlSplit i (k.ω (w, b) ψ) :=
        liftKernel_omega_heckeSplit ϑ.toTameChar j hlSplit i hSph w hb
      simp [T, ← htComm, hb, hComm, k, ψ]
    · have hLift (i : ℕ) (φ : D.FormX j) : k.lift (heckeSplit ρ hlSplit i ψ) φ =
          heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) hlSplit i (k.lift ψ φ) :=
        liftKernel_lift_heckeSplit ϑ.toTameChar j hlSplit i ψ φ
      let z : D.SourceForm := s • (L.map hΛ.scaledHeckeOperator).prod y
      have hz : z.val ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0)) l.val :=
        levelSpace_anti (hΛ.maxCompactAt_le_levelX l.2) z.2
      simpa [T, c, ← htLift, hLift, k, ψ, z, smul_smul, s, NeZero.ne, mul_div_cancel₀,
        IsMarked.scaledHeckeOperator] using hTransfer x hx z.val hz
    · let β : ℝ := (L.map fun l : Λ ↦ (u : ℝ) - heckeScalingExponent l.val).sum +
        ∑ l ∈ Λ, heckeScalingExponent l + liftLoss Λ j
      have hCoset (i : ℕ) (hi : i ≤ D.ceilLogLifts p) (v : GL (D.X (j + 1)) (LocField l.val))
          (hv : v ∈ basicDoubleCoset (D.X (j + 1)) l.val i) :
          k.ω (1, ofSplitPlaces hΛ.star_notMem (g * Pi.mulSingle l v)) ψ ∈
            k.raises 1 1 ((p : ℝ)^β) := by
        refine htRaises _ fun l' ↦ ?_
        obtain rfl | h_ne := eq_or_ne l' l
        · have h_one : g l' = 1 := by simpa using hg l'
          simpa [hl, h_one] using ⟨i, hi, hv⟩
        · simpa [h_ne] using hg l'
      have hGain := hΛ.ω_heckeTransferPrefix_mem_raises_of_live_stage F ϑ.toTameChar j halfDeg hj
        l hlSplit a (hRead l.val l.2 halfDeg j hj) hCoset
      simpa only [u, β, List.map_cons, List.sum_cons, Module.End.mul_apply, add_assoc] using hGain

end New.Data
