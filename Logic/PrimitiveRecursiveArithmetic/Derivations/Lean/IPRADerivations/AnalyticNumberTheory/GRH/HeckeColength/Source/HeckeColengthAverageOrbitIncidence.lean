import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAssignmentHistogram

/-! A finite incidence entry for the large-weight source tensor orbit.
The paired histogram uses the original `(column,row)` order. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitIncidence

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound term_subst)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula formula_subst bit bit_subst bounded_reflection)
open StandardArithmetic (eval_sumF eval_inst2 eval_add eval_mul eval_var eval_shift holds_lt)
open RuntimeDeterminantPermutationReading (eval_entry)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardEuclideanReading (eval_eqb)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 370000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def incidenceData (K I J r : PTm k) : PTm k := pairVector 3 ![K,I,J,r]
ipra_subst incidenceData [pairVector, subst_pairT]

private def slot (K I J l : PTm k) : PTm k := entry J l*K+entry I l
ipra_subst slot [subst_entry, PTm.subst_mul, PTm.subst_add]

private def countBody : PTm 2 :=
  let x := var 1
  eqb (slot (pairVectorField 3 x 0) (pairVectorField 3 x 1) (pairVectorField 3 x 2) (var 0))
    (pairVectorField 3 x 3)

/-- Count occurrences of the flattened `(column,row)` slot in the two
ordered tensor words. -/
def orbitPairCount (K d I J r : PTm k) : PTm k := ap2 (sumF countBody) d (incidenceData K I J r)
ipra_subst orbitPairCount [subst_ap2, subst_incidenceData]

private theorem count_body_at (K I J r l : PTm k) :
    Γ ⊢[PRAAx] inst2 countBody l (incidenceData K I J r) ≐ eqb (slot K I J l) r := by
  simp only [countBody, inst2, subst_eqb, subst_slot, subst_pairVectorField,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have read (a : Fin 4) : Γ ⊢[PRAAx] pairVectorField 3 (incidenceData K I J r) a ≐ ![K,I,J,r] a :=
    pairVectorField_eq 3 ![K,I,J,r] (.eqRefl _) a
  ipra_congr (eqb (slot (var 0) (var 1) (var 2) (var 3)) (var 4) : PTm 5)
    with [read 0, read 1, read 2, .eqRefl l, read 3]

/-- Literal decoded occurrence count in the same source slot order. -/
theorem orbit_pair_count_reads (K d I J r : PTm k) (e : Fin k → ℕ) :
    termValue (orbitPairCount K d I J r) e =
      ∑ l : Fin (termValue d e),
        if termValue (entry J (num l.val)) e * termValue K e +
          termValue (entry I (num l.val)) e = termValue r e then 1 else 0 := by
  unfold orbitPairCount
  rw [eval_sumF, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_lhs => rw [← eval_numeral l.val e, ← eval_inst2,
    StandardArithmetic.eval_eq e (count_body_at K I J r (num l.val))]
  rw [eval_eqb, slot, eval_add,
    eval_mul]

private def incidenceSyntax (K d I J A B : PTm k) : BFm k := .and
  (.all (K*K) (.eq (orbitPairCount (Syn.shift K) (Syn.shift d) (Syn.shift I) (Syn.shift J) (var 0))
    (entry (Syn.shift A) (var 0))))
  (.all d (.eq (entry (Syn.shift B) (entry (Syn.shift I) (var 0)))
    (entry (Syn.shift B) (entry (Syn.shift J) (var 0)))))

private theorem subst_incidenceSyntax {m : ℕ} (σ : Fin k → PTm m) (K d I J A B : PTm k) :
    (incidenceSyntax K d I J A B).subst σ = incidenceSyntax (Syn.subst σ K) (Syn.subst σ d)
      (Syn.subst σ I) (Syn.subst σ J) (Syn.subst σ A) (Syn.subst σ B) := by
  simp only [incidenceSyntax, BFm.subst, subst_orbitPairCount, PTm.subst_mul, subst_entry, Syn.subst_var,
    Syn.up_zero, LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift']

/-- A genuine orbit entry matches the requested monomial's histogram and
stays within each Levi block at every tensor position. -/
def orbitIncidenceValid (K d I J A B : PTm k) : Fm PTm k := formula (incidenceSyntax K d I J A B)

private def incidenceChecker : BFm 6 := incidenceSyntax (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)

/-- The compiled zero-or-one coefficient for a tensor row, tensor column,
and the requested monomial, using the given block labels. -/
def orbitIncidenceBit (K d I J A B : PTm k) : PTm k := bit incidenceChecker ![K,d,I,J,A,B]
ipra_subst orbitIncidenceBit [bit_subst]

theorem orbit_incidence_reflect (K d I J A B : PTm k) :
    Γ ⊢[PRAAx] Fm.iff (orbitIncidenceBit K d I J A B ≐ one) (orbitIncidenceValid K d I J A B) := by
  have jArg : (![K,d,I,J,A,B] : Fin 6 → PTm k) 3 = J := rfl
  have aArg : (![K,d,I,J,A,B] : Fin 6 → PTm k) 4 = A := rfl
  have bArg : (![K,d,I,J,A,B] : Fin 6 → PTm k) 5 = B := rfl
  simpa only [orbitIncidenceBit, orbitIncidenceValid, incidenceChecker, ← formula_subst, subst_incidenceSyntax,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, jArg, aArg, bArg] using
    bounded_reflection incidenceChecker ![K,d,I,J,A,B]

/-- Read the exact coefficient multiplicity at any requested live slot. -/
theorem orbit_incidence_count_at (K d I J A B r : PTm k) (hr : Γ ⊢[PRAAx] lt r (K*K))
    (h : Γ ⊢[PRAAx] orbitIncidenceBit K d I J A B ≐ one) :
    Γ ⊢[PRAAx] orbitPairCount K d I J r ≐ entry A r := by
  have all := ((orbit_incidence_reflect K d I J A B).iffMp h).andE₁
  have rule : Γ ⊢[PRAAx] lt r (K*K) ⟶ orbitPairCount K d I J r ≐ entry A r := by
    ipra_simpa_inst [incidenceSyntax, formula, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_orbitPairCount,
      subst_entry] using Prf.allE r all
  exact rule.impE hr

/-- Read the same Levi block on both words at each live position. -/
theorem orbit_incidence_block_at (K d I J A B l : PTm k) (hl : Γ ⊢[PRAAx] lt l d)
    (h : Γ ⊢[PRAAx] orbitIncidenceBit K d I J A B ≐ one) :
    Γ ⊢[PRAAx] entry B (entry I l) ≐ entry B (entry J l) := by
  have all := ((orbit_incidence_reflect K d I J A B).iffMp h).andE₂
  have rule : Γ ⊢[PRAAx] lt l d ⟶ entry B (entry I l) ≐ entry B (entry J l) := by
    ipra_simpa_inst [incidenceSyntax, formula, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry] using Prf.allE l all
  exact rule.impE hl

private theorem eval_shifted_orbit_pair_count (K d I J : PTm k) (e : Fin k → ℕ) (r : ℕ) :
    termValue (orbitPairCount K d I J (num r)) e =
      termValue (orbitPairCount (Syn.shift K) (Syn.shift d) (Syn.shift I) (Syn.shift J) (var 0)) (Fin.cases r e) := by
  have h := term_subst (orbitPairCount (Syn.shift K) (Syn.shift d) (Syn.shift I) (Syn.shift J) (var 0))
    (Syn.inst (num r)) e
  have val : (fun i => termValue (Syn.inst (num r : PTm k) i) e) = Fin.cases r e := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i
    · simp only [Syn.inst_zero, Fin.cases_zero, eval_numeral]
    · rfl
  simpa only [val, subst_orbitPairCount, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] using h

/-- Standard evaluation tests exactly the original histogram and block
conditions, including failure when any source position differs. -/
theorem orbit_incidence_bit_reads (K d I J A B : PTm k) (e : Fin k → ℕ) :
    termValue (orbitIncidenceBit K d I J A B) e = 1 ↔
      (∀ r : Fin (termValue K e * termValue K e),
        termValue (orbitPairCount K d I J (num r.val)) e = termValue (entry A (num r.val)) e) ∧
      (∀ l : Fin (termValue d e),
        termValue (entry B (entry I (num l.val))) e = termValue (entry B (entry J (num l.val))) e) := by
  have h := naturalTerms_sound (orbit_incidence_reflect (Γ := []) K d I J A B) e (by simp)
  have sem : termValue (orbitIncidenceBit K d I J A B) e = termValue one e ↔
      naturalTerms.Holds (orbitIncidenceValid K d I J A B) e := ⟨h.1, h.2⟩
  rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e] at sem
  refine sem.trans ?_
  change ((∀ r : ℕ, naturalTerms.Holds (lt (var 0) (Syn.shift (K*K))) (Fin.cases r e) →
    termValue (orbitPairCount (Syn.shift K) (Syn.shift d) (Syn.shift I) (Syn.shift J) (var 0)) (Fin.cases r e) =
      termValue (entry (Syn.shift A) (var 0)) (Fin.cases r e)) ∧
    (∀ l : ℕ, naturalTerms.Holds (lt (var 0) (Syn.shift d)) (Fin.cases l e) →
      termValue (entry (Syn.shift B) (entry (Syn.shift I) (var 0))) (Fin.cases l e) =
        termValue (entry (Syn.shift B) (entry (Syn.shift J) (var 0))) (Fin.cases l e))) ↔ _
  simp only [holds_lt, eval_var, Fin.cases_zero, eval_shift, eval_mul, ← eval_shifted_orbit_pair_count,
    eval_entry, eval_numeral]
  exact ⟨fun ⟨ha, hb⟩ => ⟨fun r => ha r.val r.isLt, fun l => hb l.val l.isLt⟩,
    fun ⟨ha, hb⟩ => ⟨fun r hr => ha ⟨r,hr⟩, fun l hl => hb ⟨l,hl⟩⟩⟩

/-- With the actual tensor letters, monomial coefficients, and Levi
labels decoded in their original orders, the test is exactly the
source tensor-orbit incidence predicate. -/
theorem orbit_incidence_matches_source (K d I J A B : PTm k) (e : Fin k → ℕ)
    (i j : Fin (termValue d e) → Fin (termValue K e))
    (γ : Fin (termValue K e) × Fin (termValue K e) →₀ ℕ) (τ : Fin (termValue K e) → ℕ)
    (hI : ∀ l, termValue (entry I (num l.val)) e = (i l).val)
    (hJ : ∀ l, termValue (entry J (num l.val)) e = (j l).val)
    (hA : ∀ z : Fin (termValue K e) × Fin (termValue K e),
      termValue (entry A (num (finProdFinEquiv z).val)) e = γ z)
    (hB : ∀ a, termValue (entry B (num a.val)) e = τ a) :
    termValue (orbitIncidenceBit K d I J A B) e = 1 ↔
      (∑ l : Fin (termValue d e), Finsupp.single (j l, i l) 1) = γ ∧
      ∀ l : Fin (termValue d e), τ (i l) = τ (j l) := by
  let E : Fin (termValue K e) × Fin (termValue K e) ≃ Fin (termValue K e * termValue K e) := finProdFinEquiv
  let μ := ∑ l : Fin (termValue d e), Finsupp.single (j l, i l) (1 : ℕ)
  have hμ (z : Fin (termValue K e) × Fin (termValue K e)) :
      termValue (orbitPairCount K d I J (num (E z).val)) e = μ z := by
    rw [orbit_pair_count_reads, eval_numeral]
    simp only [μ, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hJ l, hI l, Finsupp.single_apply]
    have eqv : (j l : ℕ) * termValue K e + (i l : ℕ) = (E z).val ↔ (j l, i l) = z := by
      rw [show (j l : ℕ) * termValue K e + (i l : ℕ) = (E (j l, i l)).val by
        change (j l : ℕ)*termValue K e+(i l : ℕ) = (i l : ℕ)+termValue K e*(j l : ℕ)
        ac_rfl]
      exact ⟨fun a => E.injective (Fin.ext a), fun a => congrArg (fun x => (E x).val) a⟩
    simp only [eqv]
  have hFrame (l : Fin (termValue d e)) :
      (termValue (entry B (entry I (num l.val))) e = termValue (entry B (entry J (num l.val))) e) ↔
        τ (i l) = τ (j l) := by
    rw [eval_entry, eval_entry B (entry J (num l.val)), hI l, hJ l]
    have bi := hB (i l)
    have bj := hB (j l)
    simp only [eval_entry, eval_numeral] at bi bj
    rw [bi, bj]
  rw [orbit_incidence_bit_reads]
  constructor
  · rintro ⟨hist, blocks⟩
    refine ⟨Finsupp.ext fun z => ?_, fun l => (hFrame l).mp (blocks l)⟩
    exact (hμ z).symm.trans ((hist (E z)).trans (hA z))
  · rintro ⟨hist, blocks⟩
    refine ⟨fun r => ?_, fun l => (hFrame l).mpr (blocks l)⟩
    obtain ⟨z, rfl⟩ := E.surjective r
    rw [hμ z, hA z]
    exact congrArg (fun (f : Fin (termValue K e) × Fin (termValue K e) →₀ ℕ) => f z) hist

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitIncidence
