import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedVerticalContourClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourPrecision

/-! # Actual left-quotient guards from a single real root clearance -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourClearance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GeneratedExponentTables (block subst_block)
open NonprincipalExponentTaylorSplit (roots status subst_roots subst_status)
open RetainedHorizontalContourGeometry (centered)
open RetainedLeftContourFold (queryRows query_lookup subst_queryRows)
open RetainedHorizontalContourFold (denominatorGuard)
open RetainedHorizontalContourClearance
  (rootGapDenominator subst_rootGapDenominator value_nonzero_of_root_norms)
open RetainedVerticalContourClearance
  (realGuard subst_realGuard realGapNumerator subst_realGapNumerator real_guard_at factor_real_lower root_norms_of_real_guard)
open RetainedContourFoldPrecision (columnBounds factorBounds)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (reciprocal bound_congr normNumerator subst_normNumerator)
open GaussianRationalLowerBounds (inverse_bound)
open GaussianRationalReconstruction (evaluate_congr)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem left_column_bounds (R J S L U i B A : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (gap : Γ ⊢[PRAAx] le (A*rootGapDenominator S (entry R i))
      (B*realGapNumerator J L S (entry R i))) :
    Γ ⊢[PRAAx] columnBounds R (queryRows J S L U) (two*U) i B A := by
  refine .allI (.impI ?_)
  let s (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let Δ := lt j (two*s U) :: Γ.map Fm.shift
  let z := centered (s J) (s L) (s S) j (s U)
  let r := entry (s R) (s i)
  have gap' : Δ ⊢[PRAAx] le (s A*rootGapDenominator (s S) r) (s B*realGapNumerator (s J) (s L) (s S) r) := by
    simpa only [Δ,s,r,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,subst_rootGapDenominator,subst_realGapNumerator,
      subst_entry] using gap.shift.wk
  have hA' : Δ ⊢[PRAAx] le one (s A) := (Order.shift_one_le hA).wk
  have hB' : Δ ⊢[PRAAx] le one (s B) := (Order.shift_one_le hB).wk
  have lo := factor_real_lower (s J) (s L) (s S) j (s U) r (s A) (s B) (Order.shift_one_le hS).wk hB' gap'
  have inv := inverse_bound _ _ _ hA' hB' lo
  have e := query_lookup (Γ := Δ) (s J) (s S) (s L) (s U) j Prf.hyp0
  have eq : Δ ⊢[PRAAx] reciprocal (qsub (entry (queryRows (s J) (s S) (s L) (s U)) j) r) ≐
      reciprocal (qsub z r) := by
    ipra_congr (reciprocal (qsub (var 0) (var 1)) : PTm 2) with [e,.eqRefl r] using [z]
  simpa only [s,j,Δ,Syn.shift,subst_queryRows,r,PTm.subst_mul,two,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) inv

theorem left_factor_bounds (R J S L U B A : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hg : Γ ⊢[PRAAx] realGuard R J L S A B) :
    Γ ⊢[PRAAx] factorBounds R (queryRows J S L U) (two*U) B A := by
  refine .allI (.impI ?_)
  let s (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  have hg' : Δ ⊢[PRAAx] realGuard (s R) (s J) (s L) (s S) (s A) (s B) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_realGuard] using hg.shift.wk
  have out := left_column_bounds (s R) (s J) (s S) (s L) (s U) i (s B) (s A)
    (Order.shift_one_le hS).wk (Order.shift_one_le hA).wk (Order.shift_one_le hB).wk
    (real_guard_at _ _ _ _ _ _ i hg' Prf.hyp0)
  simpa only [s,i,Δ,Syn.shift,subst_length,subst_queryRows,PTm.subst_mul,two,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using out

/-- A successful split and a single certified real gap for all
returned roots give the exact left Horner denominator guard. -/
theorem left_denominator_guard (q ordinal J k S L U A B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hg : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] realGuard (roots (sndT T) q (fstT T) J k) J L S A B) :
    Γ ⊢[PRAAx] denominatorGuard (buffer q ordinal J k) (queryRows J S L U) (two*U) := by
  refine .allI (.impI ?_)
  let s (p : PTm n) := Syn.shift p
  let j : PTm (n+1) := var 0
  let Δ := lt j (two*s U) :: Γ.map Fm.shift
  let T := entry (block (s q)) (s ordinal)
  let R := roots (sndT T) (s q) (fstT T) (s J) (s k)
  let z := centered (s J) (s L) (s S) j (s U)
  have hss : Δ ⊢[PRAAx] status (sndT T) (s q) (fstT T) (s J) (s k) ≐ one := by
    simpa only [Δ,s,T,Syn.shift,Fm.shift,Fm.subst_eq,subst_status,subst_block,subst_fstT,subst_sndT,
      subst_entry,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hs.shift.wk
  have hgs : Δ ⊢[PRAAx] realGuard R (s J) (s L) (s S) (s A) (s B) := by
    simpa only [Δ,s,R,T,Syn.shift,Fm.shift,subst_realGuard,subst_roots,subst_block,subst_fstT,subst_sndT,
      subst_entry] using hg.shift.wk
  have hr := root_norms_of_real_guard R (s J) (s L) (s S) j (s U) (s A) (s B)
    (Order.shift_one_le hS).wk (Order.shift_one_le hA).wk (Order.shift_one_le hB).wk hgs
  have hn := value_nonzero_of_root_norms (s q) (s ordinal) (s J) (s k) z hss hr
  have ev := evaluate_congr (.eqRefl (buffer (s q) (s ordinal) (s J) (s k)))
    (query_lookup (Γ := Δ) (s J) (s S) (s L) (s U) j Prf.hyp0)
  simpa only [Δ,s,j,z,Syn.shift,PTm.subst_mul,two,subst_queryRows,RetainedTaylorRightEdgeSplitMargin.buffer,
    GaussianTaylorSplitCore.subst_returnedPolynomial,NonprincipalExponentTaylorSplit.subst_source,
    QuadraticTaylorSplit.subst_horizon,QuadraticTaylorSplit.subst_splitStage,subst_block,
    subst_fstT,subst_sndT,subst_entry,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,
    GaussianRationalReciprocal.normNumerator,GaussianRationalProductWitness.normNumerator]
    using le_congr (.eqRefl one) (GaussianRationalProductWitness.normNumerator_congr ev).eqSymm hn

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourClearance
