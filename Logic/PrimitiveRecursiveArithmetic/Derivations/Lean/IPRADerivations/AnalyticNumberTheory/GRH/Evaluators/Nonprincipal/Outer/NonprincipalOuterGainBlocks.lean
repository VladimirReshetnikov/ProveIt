import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterExponentialTelescope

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
  (strideProduct strideProductAt strideFAt stride_zero_at stride_succ_at gainNumerator gainDenominator
    gainNumeratorAt gainDenominatorAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private def splitLawAt (f : ℕ) (A m k : PTm n) : Fm PTm n :=
  strideProductAt f A (m+k) ≐ strideProductAt f A m * strideProductAt f (A+succ (num f)*m) k

ipra_subst splitLawAt

private theorem split_step_at (f : ℕ) (A m k : PTm n) (ih : Γ ⊢[PRAAx] splitLawAt f A m k) :
    Γ ⊢[PRAAx] splitLawAt f A m (succ k) := by
  have shift : Γ ⊢[PRAAx] A+succ (num f)*(m+k) ≐ (A+succ (num f)*m)+succ (num f)*k := by ipra_ring
  have base := (congrAp2 (Γ := Γ) (strideFAt f) (add_succ m k) (.eqRefl A)).eqTrans (stride_succ_at f A (m+k))
  have prod := congrMul ih shift
  have group : Γ ⊢[PRAAx]
      (strideProductAt f A m*strideProductAt f (A+succ (num f)*m) k)*((A+succ (num f)*m)+succ (num f)*k) ≐
      strideProductAt f A m*(strideProductAt f (A+succ (num f)*m) k*((A+succ (num f)*m)+succ (num f)*k)) := by ipra_ring
  exact base.eqTrans (prod.eqTrans (group.eqTrans
    (congrMul (.eqRefl _) (stride_succ_at f _ _).eqSymm)))

/-- Exact concatenation of successive stride-product blocks. -/
theorem stride_split_at (f : ℕ) (A m k : PTm n) : Γ ⊢[PRAAx]
    strideProductAt f A (m+k) ≐ strideProductAt f A m * strideProductAt f (A+succ (num f)*m) k := by
  have all : Γ ⊢[PRAAx] .all (splitLawAt f (Syn.shift A) (Syn.shift m) (var 0)) := by
    ipra_qfind [subst_splitLawAt]
    · exact (congrAp2 (strideFAt f) (add_zero m) (.eqRefl A)).eqTrans
        ((Common.mul_one_right _).eqSymm.eqTrans (congrMul (.eqRefl _) (stride_zero_at f _).eqSymm))
    · exact split_step_at f _ _ _ Prf.hyp0
  have result : Γ ⊢[PRAAx] splitLawAt f A m k := by
    ipra_simpa_inst [subst_splitLawAt] using all.allE k
  exact result

private def gainLawAt (f : ℕ) (Q W i : PTm n) : Fm PTm n :=
  le (Q+i) W ⟶ le ((succ (num f)*W+i)*gainNumeratorAt f Q i) ((succ (num f)*W)*gainDenominatorAt f Q i)

ipra_subst gainLawAt

private theorem gain_step_at (f : ℕ) (Q W i : PTm n) (hi : Γ ⊢[PRAAx] le (Q+succ i) W)
    (ih : Γ ⊢[PRAAx] le ((succ (num f)*W+i)*gainNumeratorAt f Q i) ((succ (num f)*W)*gainDenominatorAt f Q i)) :
    Γ ⊢[PRAAx] le ((succ (num f)*W+succ i)*gainNumeratorAt f Q (succ i))
      ((succ (num f)*W)*gainDenominatorAt f Q (succ i)) := by
  let X := succ (num f)*W
  let B := succ (num f)*(Q+i)
  let P := gainNumeratorAt f Q i
  let D := gainDenominatorAt f Q i
  have hQi : Γ ⊢[PRAAx] le (Q+i) W :=
    le_trans (le_congr (.eqRefl _) (add_succ Q i).eqSymm (le_succ_self _)) hi
  have hBX : Γ ⊢[PRAAx] le B (X+i) :=
    le_trans (mul_le_mul_left (succ (num f)) hQi) (le_add_right X i)
  have factor : Γ ⊢[PRAAx] le ((X+succ i)*B) ((X+i)*(B+one)) := by
    refine le_of_eq_add (d := monus (X+i) B) ?_
    ipra_lc natEq (eq_add_of_le hBX)
  have small : Γ ⊢[PRAAx] le ((X+succ i)*(P*B)) (((X+i)*P)*(B+one)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right P factor)
  have large : Γ ⊢[PRAAx] le (((X+i)*P)*(B+one)) (X*(D*(B+one))) :=
    le_congr (.eqRefl _) (by dsimp only [X,D]; ipra_ring) (mul_le_mul_right (B+one) ih)
  have pnext : Γ ⊢[PRAAx] gainNumeratorAt f Q (succ i) ≐ P*B :=
    (stride_succ_at f _ _).eqTrans (congrMul (.eqRefl _) (by dsimp only [B]; ipra_ring))
  have dnext : Γ ⊢[PRAAx] gainDenominatorAt f Q (succ i) ≐ D*(B+one) :=
    (stride_succ_at f _ _).eqTrans (congrMul (.eqRefl _) (by dsimp only [B]; ipra_ring))
  exact le_congr (congrMul (.eqRefl _) pnext.eqSymm) (congrMul (.eqRefl _) dnext.eqSymm)
    (le_trans small large)

/-- The cleared loss over any finite block, with W an upper bound
on its final mesh index. -/
theorem block_gain_bound_at (f : ℕ) (Q W k : PTm n) (hk : Γ ⊢[PRAAx] le (Q+k) W) :
    Γ ⊢[PRAAx] le ((succ (num f)*W+k)*gainNumeratorAt f Q k) ((succ (num f)*W)*gainDenominatorAt f Q k) := by
  have all : Γ ⊢[PRAAx] .all (gainLawAt f (Syn.shift Q) (Syn.shift W) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,le_QF _ _⟩) [subst_gainLawAt]
    · refine .impI ?_
      have eP : (le (Q+zero) W :: Γ) ⊢[PRAAx] gainNumeratorAt f Q zero ≐ one := stride_zero_at f _
      have eD : (le (Q+zero) W :: Γ) ⊢[PRAAx] gainDenominatorAt f Q zero ≐ one := stride_zero_at f _
      exact le_congr (congrMul (add_zero _).eqSymm eP.eqSymm) (congrMul (.eqRefl _) eD.eqSymm) (le_refl _)
    · refine .impI (gain_step_at f _ _ _ Prf.hyp0 ?_)
      exact Prf.hyp0.wk.impE (le_trans
        (le_congr (.eqRefl _) (add_succ _ _).eqSymm (le_succ_self _)) Prf.hyp0)
  have law : Γ ⊢[PRAAx] gainLawAt f Q W k := by
    ipra_simpa_inst [subst_gainLawAt] using Prf.allE k all
  exact law.impE hk

/-- Every full dyadic mesh block reduces the fractional gain by at
least the fraction `2(f+1)/(2(f+1)+1)`. -/
theorem dyadic_block_gain_at (f : ℕ) (Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (succ (two*succ (num f))*gainNumeratorAt f Q Q) ((two*succ (num f))*gainDenominatorAt f Q Q) :=
  Common.mul_cancel_le hQ
    (le_congr (by ipra_ring) (by ipra_ring) (block_gain_bound_at f Q (Q+Q) Q (le_refl _)))

theorem stride_split (A m k : PTm n) : Γ ⊢[PRAAx]
    strideProduct A (m+k) ≐ strideProduct A m * strideProduct (A+num 128*m) k :=
  stride_split_at 127 A m k

theorem block_gain_bound (Q W k : PTm n) (hk : Γ ⊢[PRAAx] le (Q+k) W) :
    Γ ⊢[PRAAx] le ((num 128*W+k)*gainNumerator Q k) ((num 128*W)*gainDenominator Q k) :=
  block_gain_bound_at 127 Q W k hk

theorem dyadic_block_gain (Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (num 257*gainNumerator Q Q) (num 256*gainDenominator Q Q) :=
  Common.mul_cancel_le hQ
    (le_congr (by ipra_ring) (by ipra_ring) (block_gain_bound Q (Q+Q) Q (le_refl _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterGainBlocks
