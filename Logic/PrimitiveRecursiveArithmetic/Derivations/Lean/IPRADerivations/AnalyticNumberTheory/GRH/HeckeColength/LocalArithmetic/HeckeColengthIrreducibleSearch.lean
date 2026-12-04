import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.ScanState
import IPRADerivations.Foundations.BooleanizationCorollaries

/-!
# Select the least monic irreducible field word

The existing polynomial test takes the lower coefficients in base
`p` and leaves its monic leading term implicit. The first passing
word is computed within the exact interval of size `p^d`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthIrreducibleSearch

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.BooleanizationCorollaries (first first_le first_found first_before inst2_nf nf)

set_option autoImplicit false
set_option maxHeartbeats 360000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The existing trial-factor acceptance bit for the monic word. -/
def monicIrreducibleBit (p d W : PTm k) : PTm k :=
  app PacketPolynomial.irred (three p d W)

ipra_subst monicIrreducibleBit [subst_app3]

theorem monic_irreducible_bit_le (p d W : PTm k) :
    Γ ⊢[PRAAx] le (monicIrreducibleBit p d W) one :=
  irred_le_one p d W

private def candidateBody : PTm 2 :=
  monicIrreducibleBit (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem candidate_body_at (p d W : PTm k) :
    Γ ⊢[PRAAx] inst2 candidateBody W (pairT p d) ≐ monicIrreducibleBit p d W := by
  simp only [candidateBody, inst2, subst_monicIrreducibleBit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (monicIrreducibleBit (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair p d, snd_pair p d, .eqRefl W]

private theorem candidate_cases (p d W : PTm k) :
    Γ ⊢[PRAAx] (inst2 candidateBody W (pairT p d) ≐ zero) ⋎ (inst2 candidateBody W (pairT p d) ≐ one) := by
  have eq := candidate_body_at (Γ := Γ) p d W
  exact .orE (LeanProofs.IPRA.AnalyticNumberTheory.GRH.bit_cases
    (monic_irreducible_bit_le (Γ := Γ) p d W))
    (.orI₁ (eq.wk.eqTrans Prf.hyp0)) (.orI₂ (eq.wk.eqTrans Prf.hyp0))

/-- Return the least accepted lower word, or the upper bound
`p^d` when no word passes. -/
def firstMonicIrreducibleWord (p d : PTm k) : PTm k :=
  first candidateBody (pw p d) (pairT p d)

ipra_subst firstMonicIrreducibleWord [first, Search.mu, subst_ap2, subst_pairT]

theorem first_monic_irreducible_word_le (p d : PTm k) :
    Γ ⊢[PRAAx] le (firstMonicIrreducibleWord p d) (pw p d) :=
  first_le candidateBody _ _

theorem first_monic_irreducible_word_passes (p d : PTm k)
    (h : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p d) (pw p d)) :
    Γ ⊢[PRAAx] monicIrreducibleBit p d (firstMonicIrreducibleWord p d) ≐ one :=
  (candidate_body_at p d _).eqSymm.eqTrans (first_found candidateBody (candidate_cases p d _) h)

theorem first_monic_irreducible_word_before (p d W : PTm k)
    (h : Γ ⊢[PRAAx] lt W (firstMonicIrreducibleWord p d)) :
    Γ ⊢[PRAAx] monicIrreducibleBit p d W ≐ zero :=
  (candidate_body_at p d W).eqSymm.eqTrans (first_before candidateBody (candidate_cases p d W) h)

/-- Every passing candidate within the literal search bound ensures
the chosen word exists. -/
theorem first_monic_irreducible_word_of_witness (p d W : PTm k)
    (hW : Γ ⊢[PRAAx] lt W (pw p d)) (accepts : Γ ⊢[PRAAx] monicIrreducibleBit p d W ≐ one) :
    Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p d) (pw p d) := by
  have chosen := (candidate_body_at p d W).eqTrans accepts
  have zeroProof : Γ ⊢[PRAAx] inst2 (nf candidateBody) W (pairT p d) ≐ zero := by
    rw [inst2_nf]
    exact (congrMonus (.eqRefl one) chosen).eqTrans (monus_self one)
  exact (Search.search_found zeroProof hW).andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthIrreducibleSearch
