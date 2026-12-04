import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceBorel

/-!
# Polynomial row restriction for the source semi-invariants

A polynomial supported on a specified row set is fixed by erasing the
other row variables. The original upper triangular action preserves
each row, and removal of a kept row commutes with the analogous
erasure on the coefficient ring.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceBorelRows

open MvPolynomial MonomialOrder
open TerminalBorderingLeadingTerm (rowExpansion columnOrder prefixMinor)
open TerminalSourceBorel (borelMul nabla mem_nabla)

open scoped BigOperators

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 260000

variable {Row Other Colour R : Type} [CommRing R]

abbrev RowPolynomial (Row R : Type) [CommRing R] := MvPolynomial (Row × ℕ) R

/-- Set all variables in the omitted rows to zero. -/
def eraseRows (R : Type) [CommRing R] (keep : Row → Prop) [DecidablePred keep] :
    RowPolynomial Row R →ₐ[R] RowPolynomial Row R :=
  aeval fun v : Row × ℕ => if keep v.1 then X v else 0

/-- Polynomials in the retained row variables. -/
def keptPolynomials (R : Type) [CommRing R] (keep : Row → Prop) [DecidablePred keep] :
    Submodule R (RowPolynomial Row R) :=
  (eraseRows R keep).toLinearMap.eqLocus LinearMap.id

theorem mem_keptPolynomials (keep : Row → Prop) [DecidablePred keep] (f : RowPolynomial Row R) :
    f ∈ keptPolynomials R keep ↔ eraseRows R keep f = f := by
  simp only [keptPolynomials, LinearMap.mem_eqLocus, AlgHom.toLinearMap_apply, LinearMap.id_apply]

private theorem eval_agree {S : Type} [CommRing S] [Algebra R S]
    (keep : Row → Prop) [DecidablePred keep] {f : RowPolynomial Row R}
    (fixed : eraseRows R keep f = f) {u v : Row × ℕ → S}
    (agree : ∀ z, keep z.1 → u z = v z) :
    aeval u f = aeval v f := by
  have maps : (aeval u).comp (eraseRows R keep) = (aeval v).comp (eraseRows R keep) := by
    apply algHom_ext
    intro z
    by_cases kept : keep z.1
    · simpa [eraseRows, kept] using agree z kept
    · simp [eraseRows, kept]
  simpa only [AlgHom.comp_apply, fixed] using
    congrArg (fun ψ : RowPolynomial Row R →ₐ[R] S => ψ f) maps

/-- The colour prescription outside the retained rows does not affect
the semi-invariance of a polynomial in the retained rows. -/
theorem nabla_of_colour_agree (keep : Row → Prop) [DecidablePred keep]
    {c d : Row → Colour} {l : Colour × ℕ →₀ ℕ} {f : RowPolynomial Row R}
    (fixed : eraseRows R keep f = f)
    (agree : ∀ z, keep z → c z = d z) (hf : f ∈ nabla R c l) :
    f ∈ nabla R d l := by
  rw [mem_nabla] at hf ⊢
  intro S _ _ b y
  rw [← hf S b y]
  exact eval_agree keep fixed fun z kept => by unfold borelMul; rw [agree z.1 kept]

/-- Rename the rows in a semi-invariant, preserving the row colours. -/
theorem rename_mem_nabla (mapRow : Row → Other) {c : Row → Colour} {d : Other → Colour}
    {l : Colour × ℕ →₀ ℕ} {f : RowPolynomial Row R}
    (compatible : ∀ a, d (mapRow a) = c a) (hf : f ∈ nabla R c l) :
    rename (fun z : Row × ℕ => (mapRow z.1, z.2)) f ∈ nabla R d l := by
  rw [mem_nabla] at hf ⊢
  intro S _ _ b y
  simp only [aeval_rename]
  have action : borelMul d b y ∘ (fun z : Row × ℕ => (mapRow z.1, z.2)) =
      borelMul c b (y ∘ (fun z : Row × ℕ => (mapRow z.1, z.2))) := by
    funext z
    simp [borelMul, compatible]
  rw [action]
  exact hf S b (y ∘ (fun z : Row × ℕ => (mapRow z.1, z.2)))

/-- Renaming commutes with erasure when both row predicates agree under the renaming. -/
theorem erase_rename (keep : Row → Prop) (keep' : Other → Prop)
    [DecidablePred keep] [DecidablePred keep'] (mapRow : Row → Other)
    (compatible : ∀ a, keep' (mapRow a) ↔ keep a)
    (f : RowPolynomial Row R) :
    eraseRows R keep' (rename (fun z : Row × ℕ => (mapRow z.1, z.2)) f) =
      rename (fun z : Row × ℕ => (mapRow z.1, z.2)) (eraseRows R keep f) := by
  have maps :
      (eraseRows R keep').comp (rename (fun z : Row × ℕ => (mapRow z.1, z.2))) =
        (rename (fun z : Row × ℕ => (mapRow z.1, z.2))).comp (eraseRows R keep) := by
    apply algHom_ext
    intro z
    by_cases kept : keep z.1
    · simp [eraseRows, kept, (compatible _).2 kept]
    · have not_kept : ¬keep' (mapRow z.1) := fun h => kept ((compatible _).1 h)
      simp [eraseRows, kept, not_kept]
  exact DFunLike.congr_fun maps f

private theorem expansion_erase [DecidableEq Row] (keep : Row → Prop) [DecidablePred keep]
    (x : Row) (hx : keep x) :
    (rowExpansion x (R := R)).toAlgHom.comp (eraseRows R keep) =
      (mapAlgHom (eraseRows R (fun a : {z : Row // z ≠ x} => keep a.val))).comp
        (rowExpansion x (R := R)).toAlgHom := by
  apply algHom_ext
  rintro ⟨y, j⟩
  by_cases hy : y = x
  · subst y
    simp [rowExpansion, eraseRows, hx, mapAlgHom_apply]
  · by_cases hyk : keep y <;> simp [rowExpansion, eraseRows, hy, hyk, mapAlgHom_apply]

/-- The leading coefficient is still a polynomial in the retained rows
after the selected row has been split off. -/
theorem leadingCoeff_kept [DecidableEq Row] (keep : Row → Prop) [DecidablePred keep]
    (x : Row) (hx : keep x) {f : RowPolynomial Row R} (fixed : eraseRows R keep f = f) :
    eraseRows R (fun a : {z : Row // z ≠ x} => keep a.val)
        (columnOrder.leadingCoeff (rowExpansion x f)) =
      columnOrder.leadingCoeff (rowExpansion x f) := by
  have eq := DFunLike.congr_fun (expansion_erase (R := R) keep x hx) f
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, fixed, mapAlgHom_apply] at eq
  have h := congrArg (coeff (columnOrder.degree (rowExpansion x f))) eq
  rw [coeff_map] at h
  change columnOrder.leadingCoeff (rowExpansion x f) =
    eraseRows R (fun a : {z : Row // z ≠ x} => keep a.val) (columnOrder.leadingCoeff (rowExpansion x f)) at h
  exact h.symm

/-- A prefix minor in retained rows is fixed by erasure. -/
theorem prefixMinor_kept (keep : Row → Prop) [DecidablePred keep] {h : ℕ} {I : Fin h → Row}
    (hi : ∀ i, keep (I i)) :
    eraseRows R keep (prefixMinor R I) = prefixMinor R I := by
  unfold prefixMinor
  rw [AlgHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  simp [eraseRows, hi]

/-- If no rows are retained, a fixed polynomial is a constant. -/
theorem erased_all_constant (keep : Row → Prop) [DecidablePred keep] (all_omitted : ∀ a, ¬ keep a)
    {f : RowPolynomial Row R} (fixed : eraseRows R keep f = f) : ∃ a : R, f = C a := by
  let evalZero : RowPolynomial Row R →ₐ[R] R := aeval (fun _ => 0)
  let constant : R →ₐ[R] RowPolynomial Row R := Algebra.ofId R _
  have eq : eraseRows R keep = constant.comp evalZero := by
    apply algHom_ext
    intro v
    simp [eraseRows, all_omitted, constant, evalZero]
  refine ⟨evalZero f, ?_⟩
  calc
    f = eraseRows R keep f := fixed.symm
    _ = C (evalZero f) := by rw [eq]; rfl

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceBorelRows
