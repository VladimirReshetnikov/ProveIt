import New.UpperBound.Divisibility.HeckeTransferTableComposition

/-!
# Local-field readback of the original composed Hecke transfer rows

Once the actual marked characters are supplied in one local field,
the integer stage tables and the original bounded triangular
composition can be evaluated inside its integral ring.
-/

noncomputable section

open NumberField Padic

namespace New

private theorem triangularTransferPrefix_congr_lt {R : Type*} [Semiring R]
    (a b : ℕ → ℕ → ℕ → R) (cutoff m : ℕ)
    (h : ∀ e < m, ∀ i j, a e i j = b e i j) :
    triangularTransferPrefix a cutoff m = triangularTransferPrefix b cutoff m := by
  induction m with
  | zero => rfl
  | succ e ih =>
    have hPre := ih fun e' he' ↦ h e' (Nat.lt_succ_of_lt he')
    simp only [triangularTransferPrefix, hPre, h e (Nat.lt_succ_self e)]

namespace Data

variable {P : Parameters} (D : Data P) (l : FinPlace D.E)
variable (p halfDeg : ℕ) {R S : Type*} [Ring R] [Ring S]

private def heckeTransferStageOver (χ : ℕ → R) (e i i' : ℕ) : R :=
  let cutoff := D.ceilLogLifts p
  let table := PowerSeries.heckeTransferIntegerTable l.q (p ^ halfDeg) (D.n e) (D.t + 1) cutoff
  (p : R) ^ (D.f * cutoff * D.t - halfDeg * (D.t * i + i * i)) *
    (χ e ^ (i - i') * ((table.getD i []).getD i' 0 : ℤ))

/-- Evaluate the original integer stage tables and final prime scale
over any ring with values for the successive source characters. -/
def heckeTransferPrefixOver (χ : ℕ → R) (j : ℕ) : List R :=
  let r := D.ceilLogLifts p
  let row := triangularTransferPrefix (D.heckeTransferStageOver l p halfDeg χ) r (j + 1)
  row.map fun c ↦ (p : R) ^ (D.transferExponent p - (j + 1) * (D.f * r * D.t)) * c

theorem heckeTransferPrefixOver_map (f : R →+* S) (χ : ℕ → R) (j : ℕ) :
    (D.heckeTransferPrefixOver l p halfDeg χ j).map f =
      D.heckeTransferPrefixOver l p halfDeg (fun e ↦ f (χ e)) j := by
  let a := D.transferExponent p - (j + 1) * (D.f * D.ceilLogLifts p * D.t)
  let r := D.ceilLogLifts p
  let A := D.heckeTransferStageOver l p halfDeg χ
  let B := D.heckeTransferStageOver l p halfDeg (fun e ↦ f (χ e))
  have hStage : (fun e i i' ↦ f (A e i i')) = B := by
    funext e i i'
    simp only [A, B, heckeTransferStageOver, map_mul, map_pow, map_natCast, map_intCast]
  change ((triangularTransferPrefix A r (j + 1)).map (fun x ↦ (p : R)^a * x)).map f =
    (triangularTransferPrefix B r (j + 1)).map (fun x ↦ (p : S)^a * x)
  calc
    _ = ((triangularTransferPrefix A r (j + 1)).map f).map (fun x ↦ (p : S)^a * x) := by
      simp only [List.map_map, Function.comp_def, map_mul, map_pow, map_natCast]
    _ = _ := by rw [triangularTransferPrefix_map, hStage]

theorem heckeTransferPrefixOver_congr (χ χ' : ℕ → R) (j : ℕ) (h : ∀ e ≤ j, χ e = χ' e) :
    D.heckeTransferPrefixOver l p halfDeg χ j = D.heckeTransferPrefixOver l p halfDeg χ' j := by
  dsimp only [heckeTransferPrefixOver]
  apply congrArg (List.map _)
  apply triangularTransferPrefix_congr_lt
  intro e he i i'
  simp only [heckeTransferStageOver, h e (Nat.lt_succ_iff.mp he)]

variable {D l p} [Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)}

theorem IsMarked.heckeTransferPrefixOver_embValRing (hΛ : D.IsMarked Λ) (hl : l ∈ Λ)
    (ϑ : D.TameChar) (j : ℕ) :
    D.heckeTransferPrefixOver l p halfDeg
      (fun e ↦ (⟨(D.chainChar ϑ (e + 1)).baseChange.atUniformizer l,
        (hΛ.norm_baseChange_atUniformizer hl ϑ (e + 1)).le⟩ : embValRing)) j =
      hΛ.heckeTransferCoefficientPrefix hl ϑ halfDeg j := rfl

/-- The finite arithmetic row evaluated in the local integral ring has
the same image as the original marked transfer row. Only characters
from the actual stages up to the requested row are needed. -/
theorem IsMarked.map_heckeTransferPrefixOver_eq_original (hΛ : D.IsMarked Λ) (hl : l ∈ Λ)
    (ϑ : D.TameChar) (j : ℕ) {A : Type*} [Ring A] (f : A →+* ℂ_[p]) (χ : ℕ → A)
    (hχ : ∀ e ≤ j, f (χ e) = ιₚ ((D.chainChar ϑ (e + 1)).baseChange.atUniformizer l)) :
    (D.heckeTransferPrefixOver l p halfDeg χ j).map f =
      (hΛ.heckeTransferCoefficientPrefix hl ϑ halfDeg j).map (fun (c : embValRing) ↦ ιₚ (c : ℂ)) := by
  let g : embValRing →+* ℂ_[p] := ιₚ.comp (algebraMap embValRing ℂ)
  change _ = (hΛ.heckeTransferCoefficientPrefix hl ϑ halfDeg j).map g
  rw [← hΛ.heckeTransferPrefixOver_embValRing halfDeg hl ϑ j, heckeTransferPrefixOver_map,
    heckeTransferPrefixOver_map]
  apply heckeTransferPrefixOver_congr
  exact hχ

end Data
end New
