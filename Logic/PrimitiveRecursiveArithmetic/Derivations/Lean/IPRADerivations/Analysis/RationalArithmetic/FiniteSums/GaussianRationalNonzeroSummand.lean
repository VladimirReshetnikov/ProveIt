import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-!
# A bounded witness of a nonzero Gaussian rational summand
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalNonzeroSummand

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (sum)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms)
open scoped Fm

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def testBody (f : PTm 2) : PTm 2 := eqb f qzero

private theorem test_body_at (f : PTm 2) (i x : PTm n) :
    inst2 (testBody f) i x = eqb (inst2 f i x) qzero := by
  simp only [testBody, inst2, subst_eqb, subst_qzero]

/-- The first summand with a code different from the canonical zero,
or the bound if no such summand occurs. -/
def firstNonzero (f : PTm 2) (N x : PTm n) : PTm n := Search.mu (testBody f) N x

ipra_subst firstNonzero [Search.mu, subst_ap2]

/-- A nonzero sum has a nonzero summand at the index computed by
bounded search. -/
theorem first_nonzero_of_sum (f : PTm 2) (N x : PTm n) (h : Γ ⊢[PRAAx] neg (sum f N x ≐ qzero)) :
    Γ ⊢[PRAAx] lt (firstNonzero f N x) N ⋏ neg (inst2 f (firstNonzero f N x) x ≐ qzero) := by
  let i := firstNonzero f N x
  have bound : Γ ⊢[PRAAx] lt i N := by
    refine .orE (lt_or_le i N) Prf.hyp0 ?_
    let Δ := le N i :: Γ
    have all : Δ ⊢[PRAAx] zeroTerms f N x := by
      refine .allI (.impI ?_)
      let Ξ := lt (var 0) (Syn.shift N) :: Δ.map Fm.shift
      have larger : Ξ ⊢[PRAAx] le (Syn.shift N) (firstNonzero f (Syn.shift N) (Syn.shift x)) := by
        simpa only [Ξ, i, Syn.shift, subst_firstNonzero] using
          (Order.shift_le (Prf.hyp0 : Δ ⊢[PRAAx] le N i)).wk
      have before : Ξ ⊢[PRAAx] lt (var 0) (Search.mu (testBody f) (Syn.shift N) (Syn.shift x)) :=
        lt_of_lt_of_le Prf.hyp0 larger
      have miss := Search.search_minimal before
      rw [test_body_at] at miss
      exact .orE (eq_or_ne (inst2 f (var 0) (Syn.shift x)) qzero) Prf.hyp0
        (.botE _ (.impE miss.wk (eqb_of_ne Prf.hyp0)))
    exact .botE _ (.impE h.wk (sum_zero_of_terms f N x all))
  have found := (Search.search_spec (Γ := Γ) (f := testBody f) N i x).andE₂.andE₁
  have nonzeroBit := Prf.impE found bound
  rw [test_body_at] at nonzeroBit
  exact .andI bound (.impI (succ_ne_zero ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans nonzeroBit.wk)))

end LeanProofs.IPRA.Analysis.GaussianRationalNonzeroSummand
