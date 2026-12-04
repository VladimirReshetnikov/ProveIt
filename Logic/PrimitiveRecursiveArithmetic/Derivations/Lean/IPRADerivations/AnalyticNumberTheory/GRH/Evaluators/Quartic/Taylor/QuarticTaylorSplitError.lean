import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorSplitProgram
import IPRADerivations.Analysis.Polynomials.Coefficients.Operations.GaussianPolynomialCoefficientDifferences

/-!
# Coefficient error after restoring the original leading coefficient

The actual monic factorization error is scaled by the Gaussian L1 norm
of the selected leading coefficient. The reference is the trimmed
scheduled table, which has the same Horner value as the original table.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorSplitError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (canonicalCoefficients canonical_coefficient_at qmul_congr qsub_congr)
open GaussianRationalMonicNormalization (head inverse normalized)
open GaussianRationalCoefficientScaling (scaled scaled_lookup scaled_length)
open GaussianRationalReciprocal (normNumerator)
open GaussianCoefficientL1 (coefficientNorm subCoefficients sub_lookup)
open GaussianRationalL1 (qL1 qL1_nonnegative)
open GaussianRationalSumSegments (entriesEqual)
open RationalArithmetic (multiply)
open RationalArgmin (rationalLE)
open QuarticTaylorSplitProgram

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unscale_entry (C i : PTm n) (hc : Γ ⊢[PRAAx] canonicalCoefficients C)
    (hhead : Γ ⊢[PRAAx] le one (normNumerator (head C)))
    (hi : Γ ⊢[PRAAx] lt i (length C)) :
    Γ ⊢[PRAAx] entry (scaled (normalized C) (head C)) i ≐ entry C i := by
  have hidx := lt_congr (.eqRefl _) (GaussianRationalMonicNormalization.normalized_length C).eqSymm hi
  exact (scaled_lookup _ _ _ hidx).eqTrans
    ((qmul_congr (.eqRefl _) (GaussianRationalMonicNormalization.normalized_lookup _ _ hi)).eqTrans
      ((GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm.eqTrans
        ((qmul_congr (GaussianRationalMonicNormalization.head_times_inverse C hhead) (.eqRefl _)).eqTrans
          ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
            (GaussianReciprocalHorner.qmul_one_right _ (canonical_coefficient_at C i hc hi))))))

private theorem difference_after_unscaling (C D N : PTm n)
    (hN : Γ ⊢[PRAAx] length C ≐ N) (hc : Γ ⊢[PRAAx] canonicalCoefficients C)
    (hhead : Γ ⊢[PRAAx] le one (normNumerator (head C))) :
    Γ ⊢[PRAAx] coefficientNorm (subCoefficients C (scaled D (head C)) N) ≐
      coefficientNorm (subCoefficients (scaled (normalized C) (head C)) (scaled D (head C)) N) := by
  let A := subCoefficients C (scaled D (head C)) N
  let B := subCoefficients (scaled (normalized C) (head C)) (scaled D (head C)) N
  refine GaussianPolynomialNormBuffers.norm_entries A B N
    (GaussianCoefficientL1.zip_length _ _ _ _) (GaussianCoefficientL1.zip_length _ _ _ _) ?_
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  have hN' : Γ.map Fm.shift ⊢[PRAAx] length (Syn.shift C) ≐ Syn.shift N := by
    simpa only [Fm.shift,Fm.subst_eq,LeanProofs.IPRA.Foundations.SequenceComposition.subst_length,Syn.shift] using hN.shift
  have hc' : Γ.map Fm.shift ⊢[PRAAx] canonicalCoefficients (Syn.shift C) := by
    simpa only [Fm.shift,GaussianRationalSyntheticDivision.subst_canonicalCoefficients,Syn.shift] using hc.shift
  have hhead' : Γ.map Fm.shift ⊢[PRAAx] le one (normNumerator (head (Syn.shift C))) := by
    simpa only [Fm.shift,subst_le,GaussianRationalReciprocal.subst_normNumerator,
      GaussianRationalMonicNormalization.subst_head,Syn.shift,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hhead.shift
  have hu := unscale_entry (Syn.shift C) (var 0) hc'.wk hhead'.wk
    (lt_congr (.eqRefl _) hN'.wk.eqSymm hi)
  have h := (sub_lookup (Syn.shift C) (scaled (Syn.shift D) (head (Syn.shift C))) (Syn.shift N) (var 0) hi).eqTrans
    ((qsub_congr hu.eqSymm (.eqRefl _)).eqTrans (sub_lookup _ _ _ _ hi).eqSymm)
  simpa only [A,B,Δ,Syn.shift,GaussianCoefficientL1.subst_subCoefficients,
    GaussianRationalCoefficientScaling.subst_scaled,GaussianRationalMonicNormalization.subst_normalized,
    GaussianRationalMonicNormalization.subst_head] using h

private theorem unscale_coefficient_error (C D P N η : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ N) (hD : Γ ⊢[PRAAx] length D ≐ N)
    (hc : Γ ⊢[PRAAx] canonicalCoefficients C)
    (hhead : Γ ⊢[PRAAx] le one (normNumerator (head C)))
    (hscale : Γ ⊢[PRAAx] P ≐ scaled D (head C))
    (herr : Γ ⊢[PRAAx] rationalLE (coefficientNorm (subCoefficients (normalized C) D N)) η) :
    Γ ⊢[PRAAx] rationalLE (coefficientNorm (subCoefficients C P N))
      (multiply (qL1 (head C)) η) := by
  have hn : Γ ⊢[PRAAx] coefficientNorm (subCoefficients C P N) ≐
      coefficientNorm (subCoefficients C (scaled D (head C)) N) := by
    ipra_congr (coefficientNorm (subCoefficients (var 0) (var 1) (var 2)) : PTm 3)
      with [.eqRefl _,hscale,.eqRefl _]
  have he := hn.eqTrans (difference_after_unscaling C D N hC hc hhead)
  have hb := GaussianPolynomialCoefficientDifferences.scaled_difference_norm (normalized C) D N (head C)
    ((GaussianRationalMonicNormalization.normalized_length C).eqTrans hC) hD
  exact RationalArgmin.transitive (RationalArgmin.rationalLE_congr he.eqSymm (.eqRefl _) hb)
    (RationalArithmetic.multiply_monotone _ _ _ (qL1_nonnegative _) herr)

/-- The same unscaling budget for any supplied descending source table. -/
theorem returned_coefficient_error_for (S bound t : PTm n)
    (h : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S bound ≐ one)
    (hd : Γ ⊢[PRAAx] le one (GaussianTaylorSplitCore.degree S bound)) :
    Γ ⊢[PRAAx] rationalLE
      (coefficientNorm (subCoefficients (GaussianTaylorSplitCore.trim S bound)
        (GaussianTaylorSplitCore.returnedPolynomial S bound t) (succ (GaussianTaylorSplitCore.degree S bound))))
      (multiply (qL1 (GaussianTaylorSplitCore.lead S bound)) (GaussianFactorBudget.eta one (pw two t))) := by
  let C := GaussianTaylorSplitCore.trim S bound
  let D := GaussianTaylorSplitCore.returnedMonic S bound t
  let N := succ (GaussianTaylorSplitCore.degree S bound)
  have hC : Γ ⊢[PRAAx] length C ≐ N := GaussianRationalPolynomialDegree.trimmed_length _ _
  have hc : Γ ⊢[PRAAx] canonicalCoefficients C := GaussianRationalPolynomialDegree.trimmed_canonical _ _
  have hD : Γ ⊢[PRAAx] length D ≐ N := GaussianTaylorSplitCore.returned_monic_length S bound t h
  have hlead : Γ ⊢[PRAAx] GaussianTaylorSplitCore.returnedLead S bound t ≐ head C :=
    GaussianTaylorSplitCore.success_lead S bound t h
  have hscale : Γ ⊢[PRAAx] GaussianTaylorSplitCore.returnedPolynomial S bound t ≐ scaled D (head C) := by
    change Γ ⊢[PRAAx] scaled D (GaussianTaylorSplitCore.returnedLead S bound t) ≐ scaled D (head C)
    ipra_congr (scaled (var 0) (var 1) : PTm 2) with [.eqRefl D,hlead]
  exact unscale_coefficient_error C D _ N _ hC hD hc (GaussianTaylorSplitCore.lead_positive S bound h)
    hscale (GaussianTaylorSplitCore.coefficient_error S bound t h hd)

/-- For a successful positive-degree input, the literal output polynomial
has an L1 coefficient error at most the original lead norm times (2^{-t}). -/
theorem returned_coefficient_error (m J k t : PTm n)
    (h : Γ ⊢[PRAAx] status m J k ≐ one)
    (hd : Γ ⊢[PRAAx] le one (degree m J k)) :
    Γ ⊢[PRAAx] rationalLE
      (coefficientNorm (subCoefficients (trim m J k) (returnedPolynomial m J k t) (succ (degree m J k))))
      (multiply (qL1 (lead m J k)) (GaussianFactorBudget.eta one (pw two t))) := by
  let C := trim m J k
  let D := returnedMonic m J k t
  let N := succ (degree m J k)
  have hC : Γ ⊢[PRAAx] length C ≐ N := GaussianRationalPolynomialDegree.trimmed_length _ _
  have hc : Γ ⊢[PRAAx] canonicalCoefficients C := GaussianRationalPolynomialDegree.trimmed_canonical _ _
  have hD : Γ ⊢[PRAAx] length D ≐ N := returned_monic_length m J k t h
  have hlead : Γ ⊢[PRAAx] returnedLead m J k t ≐ head C := success_lead m J k t h
  have hscale : Γ ⊢[PRAAx] returnedPolynomial m J k t ≐ scaled D (head C) := by
    change Γ ⊢[PRAAx] scaled D (returnedLead m J k t) ≐ scaled D (head C)
    ipra_congr (scaled (var 0) (var 1) : PTm 2) with [.eqRefl D,hlead]
  exact unscale_coefficient_error C D _ N _ hC hD hc (lead_positive m J k h)
    hscale (coefficient_error m J k t h hd)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorSplitError
