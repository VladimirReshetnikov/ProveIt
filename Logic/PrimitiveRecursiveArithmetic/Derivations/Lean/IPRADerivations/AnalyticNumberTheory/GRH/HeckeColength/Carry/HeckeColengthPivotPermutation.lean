import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotMatrix
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant
import IPRADerivations.Foundations.RuntimePermutationInverse

/-!
# The retained determinant words for a colength pivot

Any nonidentity permutation has a mismatched digit outside the replaced
column. The zero factor is located in the actual coded carrying matrix.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotPermutation

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianScalarIdentityDeterminant
  (identityWord identityRank identity_rank_bound identity_rank_word different_word_fails matchBody match_body_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (horizon digit count permutationBit checker_reflection digit_bound retained_valid retained_bound retained_position_unique)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverse (digit_injective)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.BoundedReflection (all_fail)
open HeckeColengthPivotMatrix (pivotMatrix zeroVector pivot_other_column_at)

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def mismatch (m w : PTm k) : PTm k := Search.mu matchBody m (pairT m w)

/-- Locate a mismatched digit outside a chosen column. If the first
mismatched digit is there, take its image, which also mismatches. -/
def outsideMismatch (m w p : PTm k) : PTm k :=
  let j := mismatch m w
  sel (eqb j p) (digit m w j) j

private theorem transfer_mismatch (m w p j c : PTm k) (eq : Γ ⊢[PRAAx] j ≐ c)
    (hc : Γ ⊢[PRAAx] lt c m) (hp : Γ ⊢[PRAAx] neg (c ≐ p))
    (hd : Γ ⊢[PRAAx] neg (digit m w c ≐ c)) :
    Γ ⊢[PRAAx] lt j m ⋏ (neg (j ≐ p) ⋏ neg (digit m w j ≐ j)) :=
  .andI (lt_congr eq.eqSymm (.eqRefl _) hc)
    (.andI (.impI (.impE hp.wk (eq.wk.eqSymm.eqTrans Prf.hyp0)))
      (.impI (.impE hd.wk
        ((digit_congr (.eqRefl _) (.eqRefl _) eq.wk).eqSymm.eqTrans (Prf.hyp0.eqTrans eq.wk)))))

/-- Every nonidentity permutation has a computed mismatch in an
unchanged column. The witness is an actual iPRA term. -/
theorem outside_mismatch_spec (m w p : PTm k)
    (hw : Γ ⊢[PRAAx] lt w (horizon m)) (hPerm : Γ ⊢[PRAAx] permutationBit m w ≐ one)
    (hne : Γ ⊢[PRAAx] neg (w ≐ identityWord m)) :
    let j := outsideMismatch m w p
    Γ ⊢[PRAAx] lt j m ⋏ (neg (j ≐ p) ⋏ neg (digit m w j ≐ j)) := by
  let c := mismatch m w
  have failed := all_fail (f := matchBody) (different_word_fails m w hw hne)
  have hc : Γ ⊢[PRAAx] lt c m := failed.andE₁
  have hBad : Γ ⊢[PRAAx] neg (digit m w c ≐ c) := AnalyticNumberTheory.Valuation.ne_of_eqb_zero
    ((match_body_at m w c).eqSymm.eqTrans failed.andE₂)
  refine .orE (eq_or_ne c p) ?_ ?_
  · let Δ := (c ≐ p) :: Γ
    let d := digit m w c
    have found : Δ ⊢[PRAAx] c ≐ p := Prf.hyp0
    have hd : Δ ⊢[PRAAx] lt d m := digit_bound _ _ _ hc.wk
    have hOther : Δ ⊢[PRAAx] neg (d ≐ p) :=
      .impI (.impE hBad.wk.wk (Prf.hyp0.eqTrans found.wk.eqSymm))
    have hMiss : Δ ⊢[PRAAx] neg (digit m w d ≐ d) :=
      .impI (.impE hBad.wk.wk (digit_injective m w d c hPerm.wk.wk hd.wk hc.wk.wk Prf.hyp0))
    exact transfer_mismatch _ _ _ _ _ (sel_one (eqb_of_eq found)) hd hOther hMiss
  · exact transfer_mismatch _ _ _ _ _ (sel_zero (eqb_of_ne Prf.hyp0)) hc.wk Prf.hyp0 hBad.wk

/-- Every retained determinant term other than the identity has a
literal zero factor in the original coded carrying matrix. -/
theorem nonidentity_pivot_factor_zero (P C F a p m r : PTm k)
    (hr : Γ ⊢[PRAAx] lt r (count m)) (hne : Γ ⊢[PRAAx] neg (r ≐ identityRank m)) :
    let w := wordCode m r
    let j := outsideMismatch m w p
    Γ ⊢[PRAAx] lt j m ⋏ (cell (pivotMatrix P C F a p m) (digit m w j) j ≐ zeroVector P) := by
  let w := wordCode m r
  have valid : Γ ⊢[PRAAx] permutationBit m w ≐ one :=
    (checker_reflection m w).iffMpr (retained_valid m r hr)
  have diff : Γ ⊢[PRAAx] neg (w ≐ identityWord m) := by
    refine .impI (.impE hne.wk ?_)
    exact retained_position_unique m r (identityRank m) hr.wk (identity_rank_bound m).wk
      (Prf.hyp0.eqTrans (identity_rank_word m).wk.eqSymm)
  have hit := outside_mismatch_spec m w p (retained_bound m r hr) valid diff
  exact .andI hit.andE₁ ((pivot_other_column_at P C F a p m _ _
    (digit_bound _ _ _ hit.andE₁) hit.andE₁ hit.andE₂.andE₁).eqTrans
      (sel_zero (eqb_of_ne hit.andE₂.andE₂)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotPermutation
