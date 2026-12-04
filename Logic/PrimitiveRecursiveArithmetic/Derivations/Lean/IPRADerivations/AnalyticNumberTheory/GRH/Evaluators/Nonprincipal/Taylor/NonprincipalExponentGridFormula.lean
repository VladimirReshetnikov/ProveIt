import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentRightBox

/-!
# Bounded iPRA formula for the arbitrary nonprincipal mesh

The original finite grid for a supplied exponent table is one bounded
object formula. Its reading is the exact rational certificate consumed
by the selected nonprincipal contour, at the given positive modulus.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentGridFormula

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic
open StandardGaussianFiniteFolds (eval_numeral)
open PrincipalRightBoxGrid (denominator meshBase first vertex)
open PrincipalApproximantBounds (derivativeCap)
open PrincipalRightGridFormula (denominatorT firstT samplingPrecisionT read_denominatorT read_firstT)
open NonprincipalExponentRightBox (vertexGuard vertexGuard_iff GridCertified)
open NonprincipalExponentTaylorTable (pack subst_pack computedApproximant)
open scoped Fm

variable {n : ℕ}

/-- Hypotheses on a pair of in-range grid indices, then the indicated test. -/
private def allActive (q L H D : PTm n) (body : Fm PTm (n+2)) : Fm PTm n :=
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  let S := denominatorT q L H D
  .all (.all (lt (var 1) (up (succ (num 4*S))) ⟶ lt (var 0) (up (succ (two*H*S))) ⟶
    le (up (firstT q L H D)) (var 1) ⟶ body))

/-- The exact bounded formula checking the literal nonprincipal Horner values. -/
def gridFormula (C q h J L H D : PTm n) : Fm PTm n :=
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  allActive q L H D (vertexGuard (up C) (up q) (up h) (up J) (up (samplingPrecisionT D)) (up D)
    (up (denominatorT q L H D)) (up H) (var 1) (var 0))

private theorem holds_all (A : Fm PTm (n+1)) (e : Fin n → ℕ) :
    naturalTerms.Holds (.all A) e ↔ ∀ x, naturalTerms.Holds A (Fin.cases x e) := Iff.rfl

private theorem holds_imp (A B : Fm PTm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (A ⟶ B) e ↔ (naturalTerms.Holds A e → naturalTerms.Holds B e) := Iff.rfl

private theorem first_index (e : Fin n → ℕ) (i j : ℕ) :
    termValue (var 1 : PTm (n+2)) (Fin.cases j (Fin.cases i e)) = i := rfl

private theorem second_index (e : Fin n → ℕ) (i j : ℕ) :
    termValue (var 0 : PTm (n+2)) (Fin.cases j (Fin.cases i e)) = j := rfl

private theorem holds_allActive (q L H D : PTm n) (body : Fm PTm (n+2)) (e : Fin n → ℕ) :
    let S := denominator (termValue q e) (termValue L e) (termValue H e) (termValue D e)
    naturalTerms.Holds (allActive q L H D body) e ↔ ∀ i j : ℕ,
      i < 4*S+1 → j < 2*termValue H e*S+1 →
      first (termValue q e) (termValue L e) (termValue H e) (termValue D e) ≤ i →
      naturalTerms.Holds body (Fin.cases j (Fin.cases i e)) := by
  simp only [allActive,holds_all,holds_imp,holds_lt,holds_le,first_index,second_index,eval_shift,
    eval_succ,eval_mul,eval_numeral,eval_zero,Nat.zero_add,Nat.reduceAdd,read_denominatorT,read_firstT]

/-- The bounded object formula is exactly the finite certificate in the
arbitrary-modulus nonprincipal right-box theorem. -/
theorem holds_gridFormula_iff (C q h J L H D : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e) (hD : 0 < termValue D e) :
    naturalTerms.Holds (gridFormula C q h J L H D) e ↔ GridCertified C q h J L H D e := by
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  let S := denominatorT q L H D
  let k := samplingPrecisionT D
  let v : ℕ → ℕ → Fin (n+2) → ℕ := fun i j => Fin.cases j (Fin.cases i e)
  let B := vertexGuard (up C) (up q) (up h) (up J) (up k) (up D) (up S) (up H) (var 1) (var 0)
  have hS : 0 < termValue S e := by
    unfold S; rw [read_denominatorT]; unfold denominator meshBase derivativeCap; positivity
  have hpack : up (pack C q h) = pack (up C) (up q) (up h) := by
    unfold up Syn.shift
    simp only [subst_pack]
  have eq_at (i j : ℕ) : naturalTerms.Holds B (v i j) ↔
      naturalTerms.Holds (vertexGuard C q h J k D S H (num i) (num j)) e := by
    have hD' : 0 < termValue (up D) (v i j) := by simpa only [up,v,eval_shift] using hD
    have hS' : 0 < termValue (up S) (v i j) := by simpa only [up,v,eval_shift] using hS
    have hu := vertexGuard_iff (up C) (up q) (up h) (up J) (up k) (up D) (up S) (up H)
      (var 1) (var 0) (v i j) hD' hS'
    have ho := vertexGuard_iff C q h J k D S H (num i) (num j) e hD hS
    have hread : computedApproximant (up C) (up q) (up h) (up J) (up k) (v i j) =
        computedApproximant C q h J k e := by
      simp only [computedApproximant,← hpack,up,v,eval_shift]
    rw [hread] at hu
    simp only [v,up,eval_shift,first_index,second_index] at hu
    simp only [eval_numeral] at ho
    exact hu.trans ho.symm
  change naturalTerms.Holds (allActive q L H D B) e ↔ _
  refine (holds_allActive q L H D B e).trans ?_
  let S₀ := denominator (termValue q e) (termValue L e) (termValue H e) (termValue D e)
  change (∀ i j : ℕ, i < 4*S₀+1 → j < 2*termValue H e*S₀+1 →
    first (termValue q e) (termValue L e) (termValue H e) (termValue D e) ≤ i →
    naturalTerms.Holds B (v i j)) ↔ GridCertified C q h J L H D e
  constructor
  · intro h
    change ∀ i : Fin (4*S₀+1), ∀ j : Fin (2*termValue H e*S₀+1),
      first (termValue q e) (termValue L e) (termValue H e) (termValue D e) ≤ i.val → _
    intro i j hi
    exact (eq_at i.val j.val).1 (h i.val j.val i.isLt j.isLt hi)
  · intro h i j hi hj hf
    exact (eq_at i j).2 (h ⟨i,hi⟩ ⟨j,hj⟩ hf)

/-- A closed object proof of the formula supplies the finite analytic guard at its valuation. -/
theorem gridCertified_of_proof (C q h J L H D : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e) (hD : 0 < termValue D e)
    (hc : ([] : List (Fm PTm n)) ⊢[PRAAx] gridFormula C q h J L H D) :
    GridCertified C q h J L H D e :=
  (holds_gridFormula_iff C q h J L H D e hq hL hD).1 (naturalTerms_sound hc e (by simp))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentGridFormula
