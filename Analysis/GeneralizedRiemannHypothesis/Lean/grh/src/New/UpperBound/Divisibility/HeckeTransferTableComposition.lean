import New.UpperBound.Divisibility.HeckeTransferCharacterCoefficients

/-!
# Explicit stage tables in the original Hecke transfer composition
-/

noncomputable section

open NumberField Finset

namespace New.Data

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)} {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}

/-- The original signed integer table and its stage character, with
the exact integral power of the marked prime for the scaled transfer. -/
def IsMarked.scaledHeckeTransferStage (hΛ : D.IsMarked Λ)
    {l : FinPlace D.E} (hl : l ∈ Λ) (ϑ : D.TameChar) (halfDeg e : ℕ) : ℕ → ℕ → embValRing :=
  let cutoff := D.ceilLogLifts p
  let χ : embValRing := ⟨(D.chainChar ϑ (e + 1)).baseChange.atUniformizer l,
    (hΛ.norm_baseChange_atUniformizer hl ϑ (e + 1)).le⟩
  let table := PowerSeries.heckeTransferIntegerTable
    l.q (p ^ halfDeg) (D.n e) (D.t + 1) cutoff
  fun i i' ↦ (p : embValRing) ^ (D.f * cutoff * D.t - halfDeg * (D.t * i + i * i)) *
    (χ ^ (i - i') * ((table.getD i []).getD i' 0 : ℤ))

/-- The explicit scaled stage table gives the exact one-lift transfer
on the original spherical inputs and weak support. -/
theorem IsWeakChainDatum.sum_scaledHeckeTransferStage_lift_eq_pow_smul
    (H : IsWeakChainDatum ϑ Ψ) (hQ : p.Coprime ϑ.normQ) (hΛ : D.IsMarked Λ)
    {l : FinPlace D.E} (hl : l ∈ Λ) (hl_split : star l ≠ l)
    {halfDeg : ℕ} (hq : l.q = (p ^ halfDeg) ^ 2) (hHalf : 2 * halfDeg ≤ D.f) (e : ℕ) :
    ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry e) (n := D.X e)) l,
        (D.liftKernel ϑ e).lift (D.translateDatum x e) φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry (e + 1))) l ∧
        ∀ i ≤ D.ceilLogLifts p,
          ∑ i' ≤ i, (hΛ.scaledHeckeTransferStage hl ϑ.toTameChar halfDeg e i i' : ℂ) •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (e + 1))) hl_split i'
                ((D.liftKernel ϑ e).lift (D.translateDatum x e) φ) =
            (p : ℂ) ^ (D.f * D.ceilLogLifts p * D.t) •
              (D.liftKernel ϑ e).lift (D.translateDatum x e)
                (heckeSplit (algFormRep D.columnCount (D.lastEntry e)) hl_split i φ) := by
  intro x hx φ hφ
  refine ⟨(H.heckePolyOp_lift_eq_transferPolynomial hQ hΛ hl hl_split hq e x hx φ hφ).1,
    fun i hi ↦ ?_⟩
  let r := D.ceilLogLifts p
  let χ := (D.chainChar ϑ (e + 1)).baseChange.atUniformizer l
  let table := PowerSeries.heckeTransferIntegerTable l.q (p ^ halfDeg) (D.n e) (D.t + 1) r
  let Θ := (D.liftKernel ϑ e).lift (D.translateDatum x e)
  let a := D.f * r * D.t - halfDeg * (D.t * i + i * i)
  have hChoose : i + 2 * i.choose 2 = i * i := by
    induction i <;> grind [Nat.choose_one_right]
  have hTerm :
      (p ^ halfDeg) ^ ((D.t + 1) * i) * ((p ^ halfDeg) ^ 2) ^ i.choose 2 =
        p ^ (halfDeg * (D.t * i + i * i)) := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    rw [← hChoose]
    ring
  have hr : r ≤ D.t := D.nat_le_of_hasLogBound
  have hExp : halfDeg * (D.t * i + i * i) ≤ D.f * r * D.t := by
    calc halfDeg * (D.t * i + i * i) ≤ halfDeg * (D.t * r + D.t * r) := by
          have hIt := hi.trans hr
          gcongr
      _ = (2 * halfDeg) * r * D.t := by ring
      _ ≤ D.f * r * D.t := by gcongr
  have hPower : (p : ℂ) ^ a * ((↑(p ^ halfDeg : ℕ)) ^ ((D.t + 1) * i) * l.q ^ i.choose 2) =
      (p : ℂ) ^ (D.f * r * D.t) := by
    have hNat : p ^ a * ((p ^ halfDeg) ^ ((D.t + 1) * i) * l.q ^ i.choose 2) =
        p ^ (D.f * r * D.t) := by
      rw [hq, hTerm, ← pow_add, Nat.sub_add_cancel hExp]
    exact_mod_cast hNat
  calc
    _ = (p : ℂ) ^ a • ∑ i' ≤ i,
        (χ ^ (i - i') * ((table.getD i []).getD i' 0 : ℤ)) •
          heckeSplit (algFormRep D.columnCount (D.lastEntry (e + 1))) hl_split i' (Θ φ) := by
      simp [IsMarked.scaledHeckeTransferStage, a, r, χ, table, Θ, smul_sum, smul_smul]
    _ = _ := by
      rw [H.sum_heckeTransferIntegerTable_lift_eq_smul hQ hΛ hl hl_split hq e x hx φ hφ hi,
        smul_smul, hPower]

/-- The literal marked character array and the executable integer
stage tables compose by the bounded triangular recurrence. -/
theorem IsWeakChainDatum.sum_scaledHeckeTransferPrefix_chain_eq_pow_smul
    (H : IsWeakChainDatum ϑ Ψ) (hQ : p.Coprime ϑ.normQ) (hΛ : D.IsMarked Λ)
    {l : FinPlace D.E} (hl : l ∈ Λ) (hl_split : star l ≠ l)
    {halfDeg : ℕ} (hq : l.q = (p ^ halfDeg) ^ 2) (hHalf : 2 * halfDeg ≤ D.f) (e : ℕ) :
    let r := D.ceilLogLifts p
    let row := triangularTransferPrefix (hΛ.scaledHeckeTransferStage hl ϑ.toTameChar halfDeg) r e
    ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0) (n := D.X 0)) l,
        chain (D.liftKernel ϑ) (D.translateDatum x) e φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry e)) l ∧
        ∑ i ≤ r, (row.getD i 0 : ℂ) •
            heckeSplit (algFormRep D.columnCount (D.lastEntry e)) hl_split i
              (chain (D.liftKernel ϑ) (D.translateDatum x) e φ) =
          (p : ℂ) ^ (e * (D.f * r * D.t)) •
            chain (D.liftKernel ϑ) (D.translateDatum x) e
              (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) hl_split r φ) :=
  sum_heckeSplit_chain_eq_pow_smul_of_stageTable (ϑ := ϑ) (Ψ := Ψ) hl_split _
    (H.sum_scaledHeckeTransferStage_lift_eq_pow_smul hQ hΛ hl hl_split hq hHalf) e

/-- Apply the final integral prime power to the composed row used by
the original transfer at a stage below the end of the chain. -/
def IsMarked.heckeTransferCoefficientPrefix (hΛ : D.IsMarked Λ)
    {l : FinPlace D.E} (hl : l ∈ Λ) (ϑ : D.TameChar) (halfDeg j : ℕ) : List embValRing :=
  let r := D.ceilLogLifts p
  let row := triangularTransferPrefix (hΛ.scaledHeckeTransferStage hl ϑ halfDeg) r (j + 1)
  row.map fun c ↦ (p : embValRing) ^ (D.transferExponent p - (j + 1) * (D.f * r * D.t)) * c

/-- The marked transfer coefficients after the original final scale
are evaluations of a single finite row, with the original weak
support, spherical inputs and transfer identity. -/
theorem IsWeakChainDatum.exists_heckeTransferCoefficientPrefix
    (H : IsWeakChainDatum ϑ Ψ) (hQ : p.Coprime ϑ.normQ) (hΛ : D.IsMarked Λ)
    {l : FinPlace D.E} (hl : l ∈ Λ) (hl_split : star l ≠ l) {j : ℕ} (hj : j < D.m) :
    ∃ halfDeg : ℕ, l.q = (p ^ halfDeg) ^ 2 ∧ 2 * halfDeg ≤ D.f ∧
      let r := D.ceilLogLifts p
      let row := hΛ.heckeTransferCoefficientPrefix hl ϑ.toTameChar halfDeg j
      ∀ x ∈ Ψ.support,
        ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0) (n := D.X 0)) l,
          ∑ i ≤ r, (row.getD i 0 : ℂ) •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) hl_split i
                (chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) φ) =
            (p : ℂ) ^ D.transferExponent p • chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1)
              (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) hl_split r φ) := by
  obtain ⟨halfDeg, hq, hHalf⟩ := hΛ.exists_q_eq_sq hl
  refine ⟨halfDeg, hq, hHalf, fun x hx φ hφ ↦ ?_⟩
  obtain ⟨_, hChain⟩ :=
    H.sum_scaledHeckeTransferPrefix_chain_eq_pow_smul hQ hΛ hl hl_split hq hHalf (j + 1) x hx φ hφ
  let r := D.ceilLogLifts p
  let a := D.transferExponent p - (j + 1) * (D.f * r * D.t)
  let row := triangularTransferPrefix (hΛ.scaledHeckeTransferStage hl ϑ.toTameChar halfDeg) r (j + 1)
  have hGet (i : ℕ) : (hΛ.heckeTransferCoefficientPrefix hl ϑ.toTameChar halfDeg j).getD i 0 =
      (p : embValRing) ^ a * row.getD i 0 := by
    simpa only [IsMarked.heckeTransferCoefficientPrefix, a, row, r, mul_zero] using
      (List.getD_map (l := row) (d := (0 : embValRing)) (n := i)
        (fun c ↦ (p : embValRing) ^ a * c))
  calc
    _ = (p : ℂ) ^ a • ∑ i ≤ r, (row.getD i 0 : ℂ) •
        heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) hl_split i
          (chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) φ) := by
      rw [smul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [hGet, smul_smul]
      simp
    _ = _ := by
      rw [hChain, smul_smul, ← pow_add]
      dsimp only [a]
      rw [Nat.sub_add_cancel (mul_le_transferExponent (D := D) (p := p) (Nat.succ_le_of_lt hj))]

end New.Data
