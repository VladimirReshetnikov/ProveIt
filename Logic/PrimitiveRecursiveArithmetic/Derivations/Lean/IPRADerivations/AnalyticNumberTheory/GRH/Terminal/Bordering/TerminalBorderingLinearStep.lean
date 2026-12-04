import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingLeadingTerm
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Independence and spanning by leading coefficients

These are the algebraic induction steps for the bordered source
families. Independence needs distinct branching exponents. Spanning
needs the source semi-invariant leading-coefficient reduction.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingLinearStep

open MvPolynomial MonomialOrder Finsupp
open TerminalBorderingLeadingTerm (HasLeadingTerm columnOrder rowExpansion)
open scoped BigOperators

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 250000

variable {Row R B : Type} [CommRing R] [DecidableEq Row] {x : Row}
variable {I : B → Type} {exponent : B → ℕ →₀ ℕ}

abbrev SourcePolynomial (Row R : Type) [CommRing R] := MvPolynomial (Row × ℕ) R

private theorem expansion_combination {ι : Type} {γ : ℕ →₀ ℕ}
    {p : ι → SourcePolynomial Row R} {q : ι → SourcePolynomial {a : Row // a ≠ x} R}
    (lead : ∀ i, HasLeadingTerm (rowExpansion x (p i)) γ (q i)) (a : ι →₀ R) :
    HasLeadingTerm (rowExpansion x (a.sum fun i r => r • p i)) γ
      (a.sum fun i r => r • q i) := by
  have above (i : ι) (δ : ℕ →₀ ℕ) (hδ : γ ≺[columnOrder] δ) :
      (rowExpansion x (p i)).coeff δ = 0 :=
    coeff_eq_zero_of_lt ((lead i).1.trans_lt hδ)
  constructor
  · rw [degree_le_iff]
    intro δ present
    by_contra! higher
    apply MvPolynomial.mem_support_iff.mp present
    simp [Finsupp.sum, MvPolynomial.coeff_sum, fun i => above i δ higher]
  · simp [Finsupp.sum, MvPolynomial.coeff_sum, fun i => (lead i).2]

/-- If the coefficients in each block are independent, the bordered
polynomials in the blocks of distinct exponents are independent. -/
theorem independent_of_border_steps
    {p : ∀ b : B, I b → SourcePolynomial Row R}
    {q : ∀ b : B, I b → SourcePolynomial {a : Row // a ≠ x} R}
    (distinct : Function.Injective exponent)
    (lead : ∀ b i, HasLeadingTerm (rowExpansion x (p b i)) (exponent b) (q b i))
    (independent : ∀ b, LinearIndependent R (q b)) :
    LinearIndependent R (fun i : Sigma I => p i.fst i.snd) := by
  classical
  refine linearIndependent_iff.mpr fun a ha => by_contra fun nonzero => ?_
  have has_block : a.splitSupport.Nonempty := by simpa [splitSupport] using nonzero
  obtain ⟨b, hb, top⟩ :=
    a.splitSupport.exists_max_image (fun δ => columnOrder.toSyn (exponent δ)) has_block
  have smaller (c : B) (hc : c ∈ a.splitSupport) (ne : c ≠ b) :
      exponent c ≺[columnOrder] exponent b :=
    lt_of_le_of_ne (top c hc) (fun h => ne (distinct (columnOrder.toSyn.injective h)))
  have zero_other (c : B) (hc : c ∈ a.splitSupport) (ne : c ≠ b) :
      (rowExpansion x ((a.split c).sum fun i r => r • p c i)).coeff (exponent b) = 0 :=
    coeff_eq_zero_of_lt ((expansion_combination (lead c) (a.split c)).1.trans_lt
      (smaller c hc ne))
  have rel := congrArg (fun f : SourcePolynomial Row R => (rowExpansion x f).coeff (exponent b)) ha
  rw [linearCombination_apply, sigma_sum, map_sum, coeff_sum, Finset.sum_eq_single b] at rel
  · have coefficient : (a.split b).sum (fun i r => r • q b i) = 0 := by
      rw [← (expansion_combination (lead b) (a.split b)).2]
      simpa using rel
    exact (mem_splitSupport_iff_nonzero a b).mp hb (linearIndependent_iff.mp (independent b) _ coefficient)
  · exact zero_other
  · exact fun absent => False.elim (absent hb)

/-- A source submodule is spanned by the bordered blocks if the leading
coefficient of each of its nonzero members reduces to one child span. -/
theorem span_of_border_steps
    {U : Submodule R (SourcePolynomial Row R)}
    {p : ∀ b : B, I b → SourcePolynomial Row R}
    {q : ∀ b : B, I b → SourcePolynomial {a : Row // a ≠ x} R}
    (lead : ∀ b i, HasLeadingTerm (rowExpansion x (p b i)) (exponent b) (q b i))
    (members : ∀ b i, p b i ∈ U)
    (descend : ∀ f ∈ U, f ≠ 0 →
      ∃ b, columnOrder.degree (rowExpansion x f) = exponent b ∧
        columnOrder.leadingCoeff (rowExpansion x f) ∈ Submodule.span R (Set.range (q b))) :
    U ≤ Submodule.span R (Set.range fun i : Sigma I => p i.fst i.snd) := by
  classical
  intro f
  induction f using (wellFounded_lt.onFun
    (f := fun f : SourcePolynomial Row R => columnOrder.toSyn (columnOrder.degree (rowExpansion x f)))).induction with
  | h f ih =>
    intro hf
    by_cases hz : f = 0
    · exact hz ▸ Submodule.zero_mem _
    obtain ⟨b, hb, qmem⟩ := descend f hf hz
    obtain ⟨a, ha⟩ := mem_span_range_iff_exists_finsupp.mp qmem
    let g : SourcePolynomial Row R := a.sum fun i r => r • p b i
    have hg_span : g ∈ Submodule.span R (Set.range fun i : Sigma I => p i.fst i.snd) :=
      mem_span_range_iff_exists_finsupp.mpr
        ⟨a.mapDomain (Sigma.mk b), sum_mapDomain_index_inj sigma_mk_injective⟩
    have hg_mem : g ∈ U := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (members b i)
    have hg_lead :
        HasLeadingTerm (rowExpansion x g) (exponent b) (columnOrder.leadingCoeff (rowExpansion x f)) := by
      rw [← ha]
      exact expansion_combination (lead b) a
    have h_le : columnOrder.degree (rowExpansion x (f - g)) ≼[columnOrder] exponent b := by
      rw [map_sub]
      exact degree_sub_le.trans (sup_le (le_of_eq (congrArg columnOrder.toSyn hb)) hg_lead.1)
    have h_coeff : (rowExpansion x (f - g)).coeff (exponent b) = 0 := by
      rw [map_sub, coeff_sub, hg_lead.2, MonomialOrder.leadingCoeff, hb]
      exact sub_self _
    refine (Submodule.sub_mem_iff_left _ hg_span).mp ?_
    rcases h_le.lt_or_eq with h_lt | h_eq
    · apply ih (f - g) ?_ (Submodule.sub_mem _ hf hg_mem)
      simpa only [Function.onFun, hb] using h_lt
    · rw [← columnOrder.toSyn.injective h_eq, coeff_degree_eq_zero_iff,
        EmbeddingLike.map_eq_zero_iff] at h_coeff
      simp [h_coeff]

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingLinearStep
