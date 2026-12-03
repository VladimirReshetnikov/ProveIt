import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalOuterExponentialTelescope

/-!
# Quantitative loss from a complete harmonic mesh block

Each consecutive block from a positive integer to twice that integer
reduces the fractional gain product by at least the factor 256/257.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterGainBlocks

open_ipra
open LeanProofs.IPRA.Analysis
open NonprincipalOuterExponentialTelescope
  (strideProduct strideF stride_zero stride_succ subst_strideProduct gainNumerator gainDenominator
    subst_gainNumerator subst_gainDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private def splitLaw (A m k : PTm n) : Fm PTm n :=
  strideProduct A (m+k) ≐ strideProduct A m * strideProduct (A+num 128*m) k

ipra_subst splitLaw

private theorem split_step (A m k : PTm n) (ih : Γ ⊢[PRAAx] splitLaw A m k) :
    Γ ⊢[PRAAx] splitLaw A m (succ k) := by
  have shift : Γ ⊢[PRAAx] A+num 128*(m+k) ≐ (A+num 128*m)+num 128*k := by ipra_ring
  have base := (congrAp2 (Γ := Γ) strideF (add_succ m k) (.eqRefl A)).eqTrans (stride_succ A (m+k))
  have prod := congrMul ih shift
  have group : Γ ⊢[PRAAx]
      (strideProduct A m*strideProduct (A+num 128*m) k)*((A+num 128*m)+num 128*k) ≐
      strideProduct A m*(strideProduct (A+num 128*m) k*((A+num 128*m)+num 128*k)) := by ipra_ring
  exact base.eqTrans (prod.eqTrans (group.eqTrans
    (congrMul (.eqRefl _) (stride_succ _ _).eqSymm)))

/-- Exact concatenation of successive stride-product blocks. -/
theorem stride_split (A m k : PTm n) : Γ ⊢[PRAAx]
    strideProduct A (m+k) ≐ strideProduct A m * strideProduct (A+num 128*m) k := by
  have all : Γ ⊢[PRAAx] .all (splitLaw (Syn.shift A) (Syn.shift m) (var 0)) := by
    ipra_qfind [subst_splitLaw]
    · exact (congrAp2 strideF (add_zero m) (.eqRefl A)).eqTrans
        ((Common.mul_one_right _).eqSymm.eqTrans (congrMul (.eqRefl _) (stride_zero _).eqSymm))
    · exact split_step _ _ _ Prf.hyp0
  have result : Γ ⊢[PRAAx] splitLaw A m k := by
    ipra_simpa_inst [subst_splitLaw] using all.allE k
  exact result

private def gainLaw (Q W i : PTm n) : Fm PTm n :=
  le (Q+i) W ⟶ le ((num 128*W+i)*gainNumerator Q i) ((num 128*W)*gainDenominator Q i)

ipra_subst gainLaw

private theorem gain_step (Q W i : PTm n) (hi : Γ ⊢[PRAAx] le (Q+succ i) W)
    (ih : Γ ⊢[PRAAx] le ((num 128*W+i)*gainNumerator Q i) ((num 128*W)*gainDenominator Q i)) :
    Γ ⊢[PRAAx] le ((num 128*W+succ i)*gainNumerator Q (succ i))
      ((num 128*W)*gainDenominator Q (succ i)) := by
  let X := num 128*W
  let B := num 128*(Q+i)
  let P := gainNumerator Q i
  let D := gainDenominator Q i
  have hQi : Γ ⊢[PRAAx] le (Q+i) W :=
    le_trans (le_congr (.eqRefl _) (add_succ Q i).eqSymm (le_succ_self _)) hi
  have hBX : Γ ⊢[PRAAx] le B (X+i) :=
    le_trans (mul_le_mul_left (num 128) hQi) (le_add_right X i)
  have factor : Γ ⊢[PRAAx] le ((X+succ i)*B) ((X+i)*(B+one)) := by
    refine le_of_eq_add (d := monus (X+i) B) ?_
    ipra_lc natEq (eq_add_of_le hBX)
  have small : Γ ⊢[PRAAx] le ((X+succ i)*(P*B)) (((X+i)*P)*(B+one)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right P factor)
  have large : Γ ⊢[PRAAx] le (((X+i)*P)*(B+one)) (X*(D*(B+one))) :=
    le_congr (.eqRefl _) (by dsimp only [X,D]; ipra_ring) (mul_le_mul_right (B+one) ih)
  have pnext : Γ ⊢[PRAAx] gainNumerator Q (succ i) ≐ P*B :=
    (stride_succ _ _).eqTrans (congrMul (.eqRefl _) (by dsimp only [B]; ipra_ring))
  have dnext : Γ ⊢[PRAAx] gainDenominator Q (succ i) ≐ D*(B+one) :=
    (stride_succ _ _).eqTrans (congrMul (.eqRefl _) (by dsimp only [B]; ipra_ring))
  exact le_congr (congrMul (.eqRefl _) pnext.eqSymm) (congrMul (.eqRefl _) dnext.eqSymm)
    (le_trans small large)

/-- The cleared loss over any finite block, with W an upper bound
on its final mesh index. -/
theorem block_gain_bound (Q W k : PTm n) (hk : Γ ⊢[PRAAx] le (Q+k) W) :
    Γ ⊢[PRAAx] le ((num 128*W+k)*gainNumerator Q k) ((num 128*W)*gainDenominator Q k) := by
  have all : Γ ⊢[PRAAx] .all (gainLaw (Syn.shift Q) (Syn.shift W) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,le_QF _ _⟩) [subst_gainLaw]
    · refine .impI ?_
      have eP : (le (Q+zero) W :: Γ) ⊢[PRAAx] gainNumerator Q zero ≐ one := stride_zero _
      have eD : (le (Q+zero) W :: Γ) ⊢[PRAAx] gainDenominator Q zero ≐ one := stride_zero _
      exact le_congr (congrMul (add_zero _).eqSymm eP.eqSymm) (congrMul (.eqRefl _) eD.eqSymm) (le_refl _)
    · refine .impI (gain_step _ _ _ Prf.hyp0 ?_)
      exact Prf.hyp0.wk.impE (le_trans
        (le_congr (.eqRefl _) (add_succ _ _).eqSymm (le_succ_self _)) Prf.hyp0)
  have law : Γ ⊢[PRAAx] gainLaw Q W k := by
    ipra_simpa_inst [subst_gainLaw] using Prf.allE k all
  exact law.impE hk

/-- Every full dyadic mesh block reduces the fractional gain by at
least 256/257, expressed without division. -/
theorem dyadic_block_gain (Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (num 257*gainNumerator Q Q) (num 256*gainDenominator Q Q) :=
  Common.mul_cancel_le hQ
    (le_congr (by ipra_ring) (by ipra_ring) (block_gain_bound Q (Q+Q) Q (le_refl _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterGainBlocks
