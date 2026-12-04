import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowMinorSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowVaryingSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowWeightedCauchyBinet
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalCommonDenominator

/-!
# A denominator bound for the weighted terminal Gram determinant

A nonzero canonical Gaussian rational minor with raw denominator at most
`D` has squared modulus at least `1 / D²`. Summing this pointwise
inequality gives a lower bound from the actual increasing nonzero minor
support and its original natural row weights.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramDenominatorBound

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet scalar_det_canonical subst_scalarDet)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero represents scalar_congr scalar_add_same positive_product)
open LeanProofs.IPRA.Analysis.GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteRoots (norm_positive_of_nonzero_representation)
open LeanProofs.IPRA.Analysis.GaussianRationalCommonDenominator (hasDen represents_at commonNumerator)
open LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder (normSq eval_re_code)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalLE rationalLE_congr)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization
  (normalize subst_normalize normalize_preserves_value normalize_integer)
open LeanProofs.IPRA.Analysis.RationalNormalForm (normalize_well_formed)
open LeanProofs.IPRA.Analysis.RationalGaussianRealPart (realBody real_sum real_zero_represents)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarData subst_scalarData)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open TerminalRowSpanWeight (validityData)
open TerminalRowVaryingSupport (supportProduct omega_product_le_terminal_support)
open TerminalRowMultiplicity (digitRows subst_digitRows rowBase rowLength)
open TerminalRowIncreasing (increasingWordBit increasing_rows_bit_cases)
open TerminalRowMinor (rowMinor subst_rowMinor minorNonzeroBit minor_nonzero_reflection)
open TerminalRowMinorSupport (minorSupportBit subst_minorSupportBit minorSupportWeightB support_weight_at)
open TerminalRowExtensionBound (selectionData)
open TerminalRowOrdering (rowProduct)
open TerminalRowWeightedGram (weightedGram)
open TerminalRowWeightedCauchyBinet
  (weightedBody weighted_gram_cauchy_binet weighted_body_represents_of weighted_body_skipped)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def minorValue (A b N u : PTm n) : PTm n :=
  scalarDet (rowMinor A (digitRows b N u) N) N

/-- Only increasing, nonzero minors need satisfy the common raw denominator bound. -/
def minorDenominatorBound (A b N D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (pw b N)) ⟶
    (minorSupportBit (Syn.shift A) (Syn.shift b) (Syn.shift N) (var 0) ≐ one) ⟶
    le (rawDen (minorValue (Syn.shift A) (Syn.shift b) (Syn.shift N) (var 0))) (Syn.shift D))

/-- Each bounded word evaluates to an actual minor represented at the same positive scale. -/
def minorCommonDenominator (A b N E : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (pw b N)) ⟶
    hasDen (minorValue (Syn.shift A) (Syn.shift b) (Syn.shift N) (var 0)) (Syn.shift E))

/-- The same once-counted natural support used in the terminal extension estimate. -/
def supportMass (w : PTm 2) (A b N x : PTm n) : PTm n :=
  ap2 (sumF (minorSupportWeightB w)) (pw b N) (pairT A (selectionData b N x))

private def fraction (a E : PTm n) : PTm n := normalize (ZT.ofNat a) E

ipra_subst fraction

private theorem fraction_add (a c E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] RationalArithmetic.add (fraction a E) (fraction c E) ≐ fraction (a+c) E := by
  have addRep := scalar_add_same (fraction a E) (fraction c E) (ZT.ofNat a) (ZT.ofNat c) E hE
    (normalize_preserves_value _ _ hE) (normalize_preserves_value _ _ hE)
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (RationalArithmetic.add_guard _ _) (normalize_well_formed _ _ hE)
    addRep (normalize_preserves_value _ _ hE) hE hE
  ipra_lc

private def fractionBody (t : PTm 2) : PTm 2 :=
  fraction (inst2 t (var 0) (fstT (var 1))) (sndT (var 1))

private theorem fraction_congr {a c E : PTm n} (h : Γ ⊢[PRAAx] a ≐ c) :
    Γ ⊢[PRAAx] fraction a E ≐ fraction c E := by
  ipra_congr (fraction (var 0) (var 1) : PTm 2) with [h, .eqRefl E] using [subst_fraction]

private theorem fraction_body_at (t : PTm 2) (i z E : PTm n) :
    Γ ⊢[PRAAx] inst2 (fractionBody t) i (pairT z E) ≐ fraction (inst2 t i z) E := by
  show Γ ⊢[PRAAx] Syn.subst ![i, pairT z E] (fractionBody t) ≐ _
  simp only [fractionBody, subst_inst2, subst_fraction, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (fraction (inst2 t (var 0) (var 1)) (var 2) : PTm 3)
    with [.eqRefl i, fst_pair z E, snd_pair z E] using [subst_inst2, subst_fraction]

private def fractionSumLaw (t : PTm 2) (N z E : PTm n) : Fm PTm n :=
  RationalFiniteSum.sum (fractionBody t) N (pairT z E) ≐ fraction (ap2 (sumF t) N z) E

ipra_subst fractionSumLaw [RationalFiniteSum.subst_sum, subst_pairT, subst_fraction, subst_ap2]

private theorem fraction_sum (t : PTm 2) (N z E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] fractionSumLaw t N z E := by
  have all : Γ ⊢[PRAAx] .all (fractionSumLaw t (var 0) (Syn.shift z) (Syn.shift E)) := by
    ipra_qfind (by trivial) [subst_fractionSumLaw]
    · exact (RationalFiniteSum.sum_zero _ _).eqTrans
        ((normalize_integer (ZT.ofNat zero) _ E hE (by ipra_lc)).eqSymm.eqTrans
          (fraction_congr (sum_zero t z).eqSymm))
    · let j : PTm (n+1) := var 0
      let z' := Syn.shift z
      let E' := Syn.shift E
      let Δ := fractionSumLaw t j z' E' :: Γ.map Fm.shift
      have hE' : Δ ⊢[PRAAx] le one E' := (Order.shift_one_le hE).wk
      have ih : Δ ⊢[PRAAx] fractionSumLaw t j z' E' := Prf.hyp0
      exact (RationalFiniteSum.sum_succ _ _ _).eqTrans
        ((RationalAlgebra.add_congr ih (fraction_body_at t j z' E')).eqTrans
          ((fraction_add _ _ E' hE').eqTrans (fraction_congr (sum_succ t j z').eqSymm)))
  simpa only [subst_fractionSumLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N

private theorem support_at (w : PTm 2) (A b N x u : PTm n) :
    Γ ⊢[PRAAx] inst2 (minorSupportWeightB w) u (pairT A (selectionData b N x)) ≐
      rowProduct w (digitRows b N u) N x * minorSupportBit A b N u := by
  let y := selectionData b N x
  have hb : Γ ⊢[PRAAx] rowBase y ≐ b := fst_pair _ _
  have htail : Γ ⊢[PRAAx] sndT y ≐ pairT N x := snd_pair _ _
  have hN : Γ ⊢[PRAAx] rowLength y ≐ N := (congrFst htail).eqTrans (fst_pair _ _)
  have hx : Γ ⊢[PRAAx] sndT (sndT y) ≐ x := (congrSnd htail).eqTrans (snd_pair _ _)
  have rows : Γ ⊢[PRAAx] digitRows (rowBase y) (rowLength y) u ≐ digitRows b N u := by
    ipra_congr (digitRows (var 0) (var 1) (var 2) : PTm 3)
      with [hb, hN, .eqRefl u] using [subst_digitRows]
  have test : Γ ⊢[PRAAx] minorSupportBit A (rowBase y) (rowLength y) u ≐ minorSupportBit A b N u := by
    ipra_congr (minorSupportBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl A, hb, hN, .eqRefl u] using [subst_minorSupportBit]
  exact (support_weight_at w A y u).eqTrans (congrMul (congrAp2 _ hN (congrPairT rows hx)) test)

private theorem fraction_le_of_cleared (a E r c F : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hF : Γ ⊢[PRAAx] le one F)
    (hr : Γ ⊢[PRAAx] RationalArithmetic.represents r (ZT.ofNat c) F)
    (h : Γ ⊢[PRAAx] le (F*a) (c*E)) :
    Γ ⊢[PRAAx] rationalLE (fraction a E) r :=
  GaussianRationalMetric.comparison_of_cleared _ _ _ _ _ _ hE hF
    (normalize_preserves_value _ _ hE) hr h

private theorem zero_fraction_le (a E r c F : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hF : Γ ⊢[PRAAx] le one F)
    (hr : Γ ⊢[PRAAx] RationalArithmetic.represents r (ZT.ofNat c) F)
    (ha : Γ ⊢[PRAAx] a ≐ zero) : Γ ⊢[PRAAx] rationalLE (fraction a E) r :=
  fraction_le_of_cleared a E r c F hE hF hr
    (le_congr (mul_eq_zero_of_right ha).eqSymm (.eqRefl _) (zero_le _))

private def supportFractionSummand (w : PTm 2) (A b N x D u : PTm n) : Fm PTm n :=
  rationalLE
    (fraction (inst2 (minorSupportWeightB w) u (pairT A (selectionData b N x))) (D*D))
    (fstT (inst2 (weightedBody w) u (scalarData A x N b)))

private theorem support_fraction_le_summand (w : PTm 2) (A b N x D u g e : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (he : Γ ⊢[PRAAx] le one e)
    (hRep : Γ ⊢[PRAAx] represents (minorValue A b N u) g e)
    (hBound : Γ ⊢[PRAAx] (minorSupportBit A b N u ≐ one) ⟶ le e D) :
    Γ ⊢[PRAAx] supportFractionSummand w A b N x D u := by
  let P := digitRows b N u
  let d := minorValue A b N u
  let c := rowProduct w P N x
  let k := normSq g
  let a := inst2 (minorSupportWeightB w) u (pairT A (selectionData b N x))
  let r := fstT (inst2 (weightedBody w) u (scalarData A x N b))
  have aEq := support_at (Γ := Γ) w A b N x u
  have hDD := positive_product D D hD hD
  have hee : Γ ⊢[PRAAx] le one (e*e) := positive_product e e he he
  refine .orE (increasing_rows_bit_cases P N) ?_ ?_
  · have off : _ :: Γ ⊢[PRAAx] increasingWordBit b N u ≐ zero := Prf.hyp0
    have hre := congrFst (weighted_body_skipped w A b N x u off)
    have hzero : _ :: Γ ⊢[PRAAx] a ≐ zero :=
      aEq.wk.eqTrans (mul_eq_zero_of_right (mul_eq_zero_of_left off))
    exact rationalLE_congr (.eqRefl _) hre.eqSymm
      (zero_fraction_le a (D*D) (fstT qzero) zero one hDD.wk (le_refl _)
        (real_zero_represents _) hzero)
  · have on : _ :: Γ ⊢[PRAAx] increasingWordBit b N u ≐ one := Prf.hyp0
    have repr : _ :: Γ ⊢[PRAAx] RationalArithmetic.represents r (ZT.ofNat (c*k)) (e*e) :=
      scalar_congr (.eqRefl _) (ZT.derive (eval_re_code _ _))
        (.eqRefl _) (weighted_body_represents_of w A b N x u g e on he.wk hRep.wk).andE₁
    refine .orE (eq_or_ne d qzero) ?_ ?_
    · let Δ := (d ≐ qzero) :: (increasingWordBit b N u ≐ one) :: Γ
      have hzero : Δ ⊢[PRAAx] minorNonzeroBit A P N ≐ zero :=
        Common.eqb_compl_zero_of_eq Prf.hyp0
      exact zero_fraction_le a (D*D) r (c*k) (e*e) hDD.wk.wk hee.wk.wk repr.wk
        (aEq.wk.wk.eqTrans (mul_eq_zero_of_right (mul_eq_zero_of_right hzero)))
    · let Δ := neg (d ≐ qzero) :: (increasingWordBit b N u ≐ one) :: Γ
      have hne : Δ ⊢[PRAAx] neg (d ≐ qzero) := Prf.hyp0
      have nz := (minor_nonzero_reflection A P N).iffMpr hne
      have kept : Δ ⊢[PRAAx] minorSupportBit A b N u ≐ one :=
        (congrMul on.wk nz).eqTrans (one_mul one)
      have ha : Δ ⊢[PRAAx] a ≐ c :=
        aEq.wk.wk.eqTrans ((congrMul (.eqRefl _) kept).eqTrans (by ipra_ring))
      have den := Prf.impE hBound.wk.wk kept
      have norm := norm_positive_of_nonzero_representation d g e (scalar_det_canonical _ _) he.wk.wk hRep.wk.wk hne
      have cnorm : Δ ⊢[PRAAx] le c (c*k) :=
        le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left c norm)
      have cleared : Δ ⊢[PRAAx] le ((e*e)*a) ((c*k)*(D*D)) :=
        le_congr ((congrMul (.eqRefl _) ha).eqTrans (mul_comm _ _)).eqSymm (.eqRefl _)
          (le_trans (mul_le_mul_left c (Common.mul_le_mul den den)) (mul_le_mul_right (D*D) cnorm))
      exact fraction_le_of_cleared a (D*D) r (c*k) (e*e) hDD.wk.wk hee.wk.wk repr.wk cleared

private theorem support_fraction_le_from_summands (w : PTm 2) (A b N x D : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D)
    (h : lt (var 0) (Syn.shift (pw b N)) :: Γ.map Fm.shift ⊢[PRAAx]
      supportFractionSummand w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (Syn.shift D) (var 0)) :
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat (supportMass w A b N x)) (D*D))
      (fstT (scalarDet (weightedGram w A b N x) N)) := by
  let t := minorSupportWeightB w
  let M := pw b N
  let z := pairT A (selectionData b N x)
  let E := D*D
  let y := scalarData A x N b
  have hE := positive_product D D hD hD
  have compare : Γ ⊢[PRAAx] RationalFiniteSum.termwiseLE (fractionBody t) (realBody (weightedBody w)) M (pairT z E) y := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    unfold RationalFiniteSum.term realBody
    rw [shift_pairT]
    rw [show inst2 (fstT (weightedBody w)) (var 0) (Syn.shift y) =
      fstT (inst2 (weightedBody w) (var 0) (Syn.shift y)) from subst_fstT _ _]
    have read := fraction_body_at (Γ := Δ) t (var 0) (Syn.shift z) (Syn.shift E)
    apply rationalLE_congr read.eqSymm (.eqRefl _)
    simpa only [Δ, M, t, supportFractionSummand, z, y, E, Syn.shift, subst_pairT, selectionData, subst_scalarData, PTm.subst_mul] using h
  exact rationalLE_congr (fraction_sum t M z E hE)
    ((real_sum (weightedBody w) M y).eqSymm.eqTrans
      (congrFst (weighted_gram_cauchy_binet w A b N x hb)).eqSymm)
    (RationalFiniteSum.sum_monotone _ _ _ _ _ compare)

/-- The natural support mass divided by the squared raw denominator bound is a
real lower bound for the determinant of the actual weighted Gram matrix. -/
theorem support_fraction_le_weighted_gram (w : PTm 2) (A b N x D : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D)
    (hBound : Γ ⊢[PRAAx] minorDenominatorBound A b N D) :
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat (supportMass w A b N x)) (D*D))
      (fstT (scalarDet (weightedGram w A b N x) N)) := by
  refine support_fraction_le_from_summands w A b N x D hb hD ?_
  let Δ := lt (var 0) (Syn.shift (pw b N)) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let b' := Syn.shift b
  let N' := Syn.shift N
  let D' := Syn.shift D
  let d := minorValue A' b' N' (var 0)
  have cert : Δ ⊢[PRAAx] (minorSupportBit A' b' N' (var 0) ≐ one) ⟶ le (rawDen d) D' :=
    Prf.impE hBound.allOpen.wk Prf.hyp0
  exact support_fraction_le_summand w A' b' N' (Syn.shift x) D' (var 0) (rawGaussian d) (rawDen d)
    (Order.shift_one_le hD).wk (raw_den_positive d) (raw_represents d) cert

/-- A common represented minor denominator charges its square directly in the real Gram estimate. -/
theorem support_fraction_le_weighted_gram_of_common_denominator (w : PTm 2) (A b N x D : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D)
    (hBound : Γ ⊢[PRAAx] minorCommonDenominator A b N D) :
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat (supportMass w A b N x)) (D*D))
      (fstT (scalarDet (weightedGram w A b N x) N)) := by
  refine support_fraction_le_from_summands w A b N x D hb hD ?_
  let Δ := lt (var 0) (Syn.shift (pw b N)) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let b' := Syn.shift b
  let N' := Syn.shift N
  let D' := Syn.shift D
  let d := minorValue A' b' N' (var 0)
  have positive : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk
  have cert : Δ ⊢[PRAAx] hasDen d D' := Prf.impE hBound.allOpen.wk Prf.hyp0
  exact support_fraction_le_summand w A' b' N' (Syn.shift x) D' (var 0) (commonNumerator d D') D'
    positive positive (represents_at d D' cert) (.impI (le_refl _))

private theorem factorial_fraction_le_from_support (w : PTm 2) (A b N x D p : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hMass : Γ ⊢[PRAAx] le p (factorial N * supportMass w A b N x))
    (hSupport : Γ ⊢[PRAAx] rationalLE (fraction (supportMass w A b N x) (D*D))
      (fstT (scalarDet (weightedGram w A b N x) N))) :
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat p) (factorial N * (D*D)))
      (fstT (scalarDet (weightedGram w A b N x) N)) := by
  let E := D*D
  let m := supportMass w A b N x
  have hE := positive_product D D hD hD
  have hf : Γ ⊢[PRAAx] le one (factorial N) := Order.zero_lt_of_eq_succ (Primes.fact_pos N)
  refine RationalArgmin.transitive (?_ : Γ ⊢[PRAAx] rationalLE
    (fraction p (factorial N * E)) (fraction m E)) hSupport
  exact fraction_le_of_cleared p (factorial N * E) (fraction m E) m E
    (positive_product _ _ hf hE) hE (normalize_preserves_value _ _ hE)
    (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left E hMass))

/-- Any natural lower bound on the factorial-scaled support transfers to the
actual weighted Gram determinant with the same factorial and raw denominator cost. -/
theorem factorial_fraction_le_weighted_gram (w : PTm 2) (A b N x D p : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D)
    (hBound : Γ ⊢[PRAAx] minorDenominatorBound A b N D)
    (hMass : Γ ⊢[PRAAx] le p (factorial N * supportMass w A b N x)) :
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat p) (factorial N * (D*D)))
      (fstT (scalarDet (weightedGram w A b N x) N)) :=
  factorial_fraction_le_from_support w A b N x D p hD hMass
    (support_fraction_le_weighted_gram w A b N x D hb hD hBound)

/-- A natural factorial-scaled support bound with a common represented minor denominator. -/
theorem factorial_fraction_le_weighted_gram_of_common_denominator (w : PTm 2) (A b N x D p : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hD : Γ ⊢[PRAAx] le one D)
    (hBound : Γ ⊢[PRAAx] minorCommonDenominator A b N D)
    (hMass : Γ ⊢[PRAAx] le p (factorial N * supportMass w A b N x)) :
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat p) (factorial N * (D*D)))
      (fstT (scalarDet (weightedGram w A b N x) N)) :=
  factorial_fraction_le_from_support w A b N x D p hD hMass
    (support_fraction_le_weighted_gram_of_common_denominator w A b N x D hb hD hBound)

/-- The product of the actual codimension cuts gives a real Gram determinant
lower bound after charging the factorial and squared denominator costs. -/
theorem omega_product_fraction_le_weighted_gram (w : PTm 2) (A b N x D : PTm n)
    (hA : Γ ⊢[PRAAx] shape A b N) (hb : Γ ⊢[PRAAx] le one b)
    (hD : Γ ⊢[PRAAx] le one D) (hBound : Γ ⊢[PRAAx] minorDenominatorBound A b N D) :
    Γ ⊢[PRAAx] rationalLE
      (normalize (ZT.ofNat (supportProduct w A b N x)) (factorial N * (D*D)))
      (fstT (scalarDet (weightedGram w A b N (validityData A b N x)) N)) :=
  factorial_fraction_le_weighted_gram w A b N (validityData A b N x) D _ hb hD hBound
    (omega_product_le_terminal_support w A b N x hA hb)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramDenominatorBound
