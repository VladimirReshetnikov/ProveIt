import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDiskFactorPartition
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalRootLogDerivative
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteLowerProduct

/-! # The complementary polynomial for the original horizontal mask -/

set_option autoImplicit false
set_option maxHeartbeats 710000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalDiskOutsidePolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)
open GaussianRationalFilteredProduct (selectedPrefix complement)
open GaussianRationalBlockSums (selectedBody filteredData subst_filteredData selected_body_at)
open GaussianRationalReconstruction (factors factors_zero factors_succ reconstruct reconstruct_length)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity)
open CountedDiskBlaschkeFactorization (linearProduct)
open RetainedHorizontalCostFold (diskData subst_diskData countBody diskCount)
open RetainedHorizontalDiskSelectedRoots (normalizedRoot subst_normalizedRoot selectedRoots)
open RetainedHorizontalDiskFactorPartition (factorBody factorData subst_factorData factor_body_at
  fullLinearProduct omittedLinearProduct linear_partition)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def omitMask (top : Bool) : PTm 2 := complement (countBody top)

def omittedCount (J R a : PTm n) (top : Bool) : PTm n :=
  rank (omitMask top) (length R) (diskData J R a)

ipra_subst omittedCount [rank,subst_length,subst_diskData]

private def rootData (J R : PTm n) : PTm n := pairT J R

ipra_subst rootData

private def rootBody (top : Bool) : PTm 2 :=
  normalizedRoot (fstT (var 1)) (entry (sndT (var 1)) (var 0)) top

private theorem root_body_at (J R i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (rootBody top) i (rootData J R) ≐ normalizedRoot J (entry R i) top := by
  simp only [rootBody,inst2,subst_normalizedRoot,subst_fstT,subst_sndT,subst_entry,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (normalizedRoot (var 0) (var 1) top : PTm 2)
    with [fst_pair J R,entry_congr (snd_pair J R) (.eqRefl i)] using [rootData,subst_normalizedRoot]

private def reverseBody (top : Bool) : PTm 2 :=
  inst2 (selectedBody (omitMask top) (rootBody top)) (monus (fstT (var 1)) (succ (var 0))) (sndT (var 1))

private def omittedData (J R a : PTm n) (top : Bool) : PTm n :=
  pairT (omittedCount J R a top) (filteredData (length R) (diskData J R a) (rootData J R))

ipra_subst omittedData [subst_omittedCount,subst_filteredData,subst_length,subst_diskData,subst_rootData]

private def reversedOmitted (J R a : PTm n) (top : Bool) : PTm n :=
  sequence (reverseBody top) (omittedCount J R a top) (omittedData J R a top)

ipra_subst reversedOmitted [LeanProofs.IPRA.Foundations.MasterCertificate.subst_sequence,
  subst_omittedCount,subst_omittedData]

private theorem double_index (N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] monus N (succ (monus N (succ i))) ≐ i :=
  (congrMonus (LeanProofs.IPRA.AnalyticNumberTheory.Totatives.split_lt hi) (.eqRefl _)).eqTrans (add_monus' _ _)

private theorem reversed_omitted_entry (J R a i : PTm n) (top : Bool)
    (hi : Γ ⊢[PRAAx] lt i (omittedCount J R a top)) :
    let N := omittedCount J R a top
    let j := sel (omitMask top) i (length R) (diskData J R a)
    Γ ⊢[PRAAx] entry (reversedOmitted J R a top) (monus N (succ i)) ≐ normalizedRoot J (entry R j) top := by
  intro N j
  let K := omitMask top
  let f := rootBody top
  let x := filteredData (length R) (diskData J R a) (rootData J R)
  let k := monus N (succ i)
  have decode := sequence_decode (reverseBody top) (x := omittedData J R a top) (Common.monus_succ_lt N i hi)
  have read : Γ ⊢[PRAAx] inst2 (reverseBody top) k (omittedData J R a top) ≐
      inst2 (selectedBody K f) i x := by
    change Γ ⊢[PRAAx] Syn.subst ![k, omittedData J R a top] (reverseBody top) ≐ _
    simp only [reverseBody,subst_inst2,PTm.subst_monus,PTm.subst_succ,subst_fstT,subst_sndT,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrInst2 (selectedBody K f)
      ((congrMonus (fst_pair N x) (.eqRefl (succ k))).eqTrans (double_index N i hi))
      (snd_pair N x)
  exact decode.eqTrans (read.eqTrans
    ((selected_body_at K f (length R) (diskData J R a) (rootData J R) i).eqTrans (root_body_at J R j top)))

private theorem reversed_omitted_product (J R a z : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] GaussianRationalReconstruction.product (reversedOmitted J R a top) (omittedCount J R a top) z ≐
      omittedLinearProduct J R a z top := by
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let K := omitMask top
  let f := factorBody top
  let N := omittedCount J R a top
  let V := reversedOmitted (s J) (s R) (s a) top
  let m := omittedCount (s J) (s R) (s a) top
  let y := s z
  let x := filteredData (length (s R)) (diskData (s J) (s R) (s a)) (factorData (s J) (s R) y)
  let S := reversedOmitted J R a top
  let data := filteredData (length R) (diskData J R a) (factorData J R z)
  let E := factors V m y i ≐ qprod (selectedBody K f) i x
  have proven : Γ ⊢[PRAAx] E.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have start := (factors_zero (Γ := Γ) S N z).eqTrans
        (product_zero (selectedBody K f) data).eqSymm
      simpa [E,V,m,y,i,x,S,N,data,s,Syn.subst_inst_shift] using start
    · simp [E,V,m,y,i,x,s,subst_repl_shift]
      refine .impI ?_
      let Δ := lt i m :: E :: Γ.map Fm.shift
      have hi : Δ ⊢[PRAAx] lt i m := .hyp0
      have e := reversed_omitted_entry (s J) (s R) (s a) i top hi
      have fAt := (selected_body_at (Γ := Δ) K f (length (s R)) (diskData (s J) (s R) (s a))
        (factorData (s J) (s R) y) i).eqTrans (factor_body_at (s J) (s R) y _ top)
      have hit := (qsub_congr (.eqRefl y) e).eqTrans fAt.eqSymm
      have step := (factors_succ (Γ := Δ) V m y i).eqTrans
        ((qmul_congr hit (Prf.hyp1 : Δ ⊢[PRAAx] E)).eqTrans
          ((qmul_commutative _ _).eqTrans (product_succ (selectedBody K f) i x).eqSymm))
      rw [show Syn.shift (omittedCount J R a top) = omittedCount (s J) (s R) (s a) top by
        simp only [s,Syn.shift,subst_omittedCount]]
      simpa [Δ,E,V,m,y,i,x,s] using step
  simpa [E,V,m,y,i,x,S,N,data,s,Syn.subst_inst_shift,GaussianRationalReconstruction.product,
    omittedLinearProduct,selectedPrefix,omittedCount,omitMask,K,f,rank] using proven

/-- The omitted factors retain the original normalized leading coefficient. -/
def outsidePolynomial (J R a lead : PTm n) (top : Bool) : PTm n :=
  let N := omittedCount J R a top
  scaled (reconstruct (reversedOmitted J R a top) N N) lead

ipra_subst outsidePolynomial [GaussianRationalCoefficientScaling.subst_scaled,
  GaussianRationalReconstruction.subst_reconstruct, subst_reversedOmitted, subst_omittedCount]

theorem outside_length (J R a lead : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] length (outsidePolynomial J R a lead top) ≐ succ (omittedCount J R a top) :=
  (scaled_length _ _).eqTrans (reconstruct_length _ _ _)

theorem outside_product (J R a lead z : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] evaluate (outsidePolynomial J R a lead top) z ≐ qmul lead (omittedLinearProduct J R a z top) :=
  (evaluation_linearity _ _ _).eqTrans (qmul_congr (.eqRefl _)
    ((GaussianRationalReconstruction.product_evaluation _ _ _).eqTrans (reversed_omitted_product J R a z top)))

/-- The exact full normalized factor product supplies the selected
factorization with its computed complementary polynomial. -/
theorem selected_factorization_of_full_product (J R a lead f z : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] f ≐ qmul lead (fullLinearProduct J R z top)) :
    Γ ⊢[PRAAx] f ≐ qmul (evaluate (outsidePolynomial J R a lead top) z)
      (linearProduct (selectedRoots J R a top) (diskCount J R a top) z) :=
  h.eqTrans ((qmul_congr (.eqRefl _) (linear_partition J R a z top)).eqTrans
    ((qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans
      ((qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr (outside_product J R a lead z top).eqSymm (.eqRefl _)))))


open GaussianRationalBlockSums (maskedPrefix filtered_sum)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFiniteSumReversal (reverse_body_at sum_reverse)
open GaussianRationalRootLogDerivative (rootSum scaled_log_derivative)
open GaussianRationalReciprocal (reciprocal subst_reciprocal normNumerator)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qsub_congr)

private def chartPoleData (J R z : PTm n) : PTm n := pairT (pairT J R) z

ipra_subst chartPoleData

private def chartPoleBody (top : Bool) : PTm 2 :=
  let p := fstT (var 1)
  reciprocal (qsub (sndT (var 1)) (normalizedRoot (fstT p) (entry (sndT p) (var 0)) top))

private theorem chart_pole_at (J R z i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (chartPoleBody top) i (chartPoleData J R z) ≐
      reciprocal (qsub z (normalizedRoot J (entry R i) top)) := by
  simp only [inst2,chartPoleBody,subst_reciprocal,subst_qsub,subst_normalizedRoot,subst_entry,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) (pairT J R) z
  ipra_congr (reciprocal (qsub (var 0) (normalizedRoot (var 1) (entry (var 2) (var 3)) top)) : PTm 4)
    with [snd_pair _ _,p.fstE,p.sndE,.eqRefl i] using [chartPoleData,subst_normalizedRoot]

/-- The original omitted occurrences contribute their signed Gaussian poles
in the normalized report chart. -/
def omittedChartPoleSum (J R a z : PTm n) (top : Bool) : PTm n :=
  maskedPrefix (omitMask top) (chartPoleBody top) (diskData J R a) (chartPoleData J R z) (length R)

ipra_subst omittedChartPoleSum [GaussianRationalBlockSums.subst_maskedPrefix,subst_diskData,
  subst_chartPoleData,subst_length]

private theorem omitted_chart_sum (J R a z : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] omittedChartPoleSum J R a z top ≐
      rootSum (reversedOmitted J R a top) (omittedCount J R a top) z := by
  let N := omittedCount J R a top
  let K := omitMask top
  let p := diskData J R a
  let x := chartPoleData J R z
  let t := GaussianRationalRootLogDerivative.rootBody
  let U := reversedOmitted J R a top
  refine ((filtered_sum K (chartPoleBody top) (length R) p x).eqSymm.eqTrans ?_).eqTrans
    (sum_reverse t N (pairT U z))
  change Γ ⊢[PRAAx] sum (selectedBody K (chartPoleBody top)) N (filteredData (length R) p x) ≐
    sum (GaussianRationalFiniteSumReversal.reverseBody t) N (pairT N (pairT U z))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (s N) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (omittedCount (s J) (s R) (s a) top) := by
    have h : Δ ⊢[PRAAx] lt i (s N) := Prf.hyp0
    simpa only [N,s,Syn.shift,subst_omittedCount] using h
  let j := sel (omitMask top) i (length (s R)) (diskData (s J) (s R) (s a))
  let U' := reversedOmitted (s J) (s R) (s a) top
  let N' := omittedCount (s J) (s R) (s a) top
  have left : Δ ⊢[PRAAx] inst2 (selectedBody K (chartPoleBody top)) i
      (s (filteredData (length R) p x)) ≐
        reciprocal (qsub (s z) (normalizedRoot (s J) (entry (s R) j) top)) := by
    simpa only [j,s,K,p,x,Syn.shift,subst_filteredData,subst_diskData,subst_chartPoleData,subst_length] using
      (selected_body_at (Γ := Δ) K (chartPoleBody top) (length (s R))
        (diskData (s J) (s R) (s a)) (chartPoleData (s J) (s R) (s z)) i).eqTrans
        (chart_pole_at (s J) (s R) (s z) j top)
  have L := reversed_omitted_entry (s J) (s R) (s a) i top hi
  have right : Δ ⊢[PRAAx] inst2 (GaussianRationalFiniteSumReversal.reverseBody t) i (s (pairT N (pairT U z))) ≐
        reciprocal (qsub (s z) (normalizedRoot (s J) (entry (s R) j) top)) := by
    have re : Δ ⊢[PRAAx] reciprocal (qsub (s z) (entry U' (monus N' (succ i)))) ≐
        reciprocal (qsub (s z) (normalizedRoot (s J) (entry (s R) j) top)) := by
      ipra_congr (reciprocal (var 0) : PTm 1) with [qsub_congr (.eqRefl _) L]
    simpa only [s,N,U,N',U',t,Syn.shift,subst_pairT,subst_omittedCount,subst_reversedOmitted,GaussianRationalFiniteSumReversal.data] using
      (reverse_body_at (Γ := Δ) t i N' (pairT U' (s z))).eqTrans
      ((GaussianRationalRootLogDerivative.term_at U' (s z) (monus N' (succ i))).eqTrans re)
  exact left.eqTrans right.eqSymm

/-- The actual omitted-pole row is the logarithmic derivative of the
computed complementary polynomial. The chart uses the original mark. -/
theorem omitted_chart_log_derivative (J R a lead z : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] le one (normNumerator (evaluate (outsidePolynomial J R a lead top) z))) :
    let P := outsidePolynomial J R a lead top
    Γ ⊢[PRAAx] qmul (GaussianRationalHornerDerivative.evaluate P z) (reciprocal (evaluate P z)) ≐
      omittedChartPoleSum J R a z top :=
  (scaled_log_derivative (reversedOmitted J R a top) (omittedCount J R a top) z lead h).eqTrans
    (omitted_chart_sum J R a z top).eqSymm


open GaussianRationalTravelScaling (radius inverse inverse_radius)
open GaussianRationalHorner (canonical qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply)
open GaussianRationalSyntheticDivision (qone qmul_zero_right)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalBlockSums (maskBody mask_zero mask_kept)
open RetainedHorizontalCostFold (count_body_at)
open RetainedHorizontalCostDiskMask (center diskBit disk_bit_cases)

private def inverseRadius : PTm n := inverse (num 63) (num 32)

@[simp] private theorem subst_inverseRadius {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (inverseRadius : PTm n) = inverseRadius := by
  simp only [inverseRadius,GaussianRationalTravelScaling.subst_inverse,PTm.subst_num]

private theorem chart_factor (J z r : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] qsub (normalizedRoot J z top) (normalizedRoot J r top) ≐ qmul inverseRadius (qsub z r) := by
  change Γ ⊢[PRAAx] qsub (qmul inverseRadius (qsub z (center J top)))
    (qmul inverseRadius (qsub r (center J top))) ≐ qmul inverseRadius (qsub z r)
  refine (GaussianRationalRoundedPower.multiplication_difference _ _ _).eqTrans (qmul_congr (.eqRefl _) ?_)
  exact GaussianNameArithmetic.sum_difference_cancel_right z r (GaussianRationalMetric.qnegative (center J top))

/-- Reciprocal rescaling from the chart to the original centered query. -/
theorem chart_pole_to_physical (J z r G : PTm n) (top : Bool)
    (hG : Γ ⊢[PRAAx] le one G) (h : Γ ⊢[PRAAx] lower (qsub z r) one G) :
    Γ ⊢[PRAAx] reciprocal (qsub z r) ≐ qmul inverseRadius
      (reciprocal (qsub (normalizedRoot J z top) (normalizedRoot J r top))) := by
  let a := qsub z r
  let x := qsub (normalizedRoot J z top) (normalizedRoot J r top)
  let u : PTm n := inverseRadius
  let d : PTm n := radius (num 63) (num 32)
  have hdu : Γ ⊢[PRAAx] qmul d u ≐ qone :=
    (qmul_commutative _ _).eqTrans
      (inverse_radius _ _ (Common.one_le_succ (num 62)) (Common.one_le_succ (num 31)))
  have hxa : Γ ⊢[PRAAx] x ≐ qmul u a := chart_factor J z r top
  have ea : Γ ⊢[PRAAx] qmul d x ≐ a :=
    (qmul_congr (.eqRefl _) hxa).eqTrans
      (GaussianRationalInvertibleNorm.qmul_roundtrip _ _ _ hdu (GaussianRationalMetric.qsub_canonical _ _))
  have ha := GaussianRationalLowerBounds.norm_positive a one G (le_refl one) hG h
  have hn : Γ ⊢[PRAAx] neg (x ≐ qzero) := .impI
    (.impE (GaussianRationalRootLogDerivative.nonzero_of_norm_positive a ha).wk
      (ea.wk.eqSymm.eqTrans ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _))))
  have hx := GaussianRationalFiniteRoots.norm_positive_of_nonzero x
    (GaussianRationalMetric.qsub_canonical _ _) hn
  let b := qmul u (reciprocal x)
  have inv : Γ ⊢[PRAAx] qmul a b ≐ qone :=
    (qmul_congr ea.eqSymm (.eqRefl _)).eqTrans ((qmul_shuffle d x u (reciprocal x)).eqTrans
      ((qmul_congr hdu (GaussianRationalReciprocal.reciprocal_identity x hx)).eqTrans
        (GaussianReciprocalHorner.qmul_one_right qone GaussianRationalSyntheticDivision.qone_canonical)))
  have original := GaussianRationalReciprocal.reciprocal_identity a ha
  have roundtrip := GaussianRationalInvertibleNorm.qmul_roundtrip (reciprocal a) a b
    ((qmul_commutative _ _).eqTrans original) (GaussianRationalHorner.qmul_canonical _ _)
  exact ((qmul_congr (.eqRefl _) inv).eqTrans
    (GaussianReciprocalHorner.qmul_one_right _ (GaussianRationalReciprocal.reciprocal_canonical _))).eqSymm.eqTrans roundtrip

private def physicalPoleBody : PTm 2 :=
  reciprocal (qsub (sndT (var 1)) (entry (sndT (fstT (var 1))) (var 0)))

private theorem physical_pole_at (J R z i : PTm n) :
    Γ ⊢[PRAAx] inst2 physicalPoleBody i (chartPoleData J R z) ≐ reciprocal (qsub z (entry R i)) := by
  simp only [inst2,physicalPoleBody,subst_reciprocal,subst_qsub,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) (pairT J R) z
  ipra_congr (reciprocal (qsub (var 0) (entry (var 1) (var 2))) : PTm 3)
    with [snd_pair _ _,p.sndE,.eqRefl i] using [chartPoleData]

/-- The unweighted signed exterior row at an original centered query. -/
def omittedPhysicalPoleSum (J R a z : PTm n) (top : Bool) : PTm n :=
  maskedPrefix (omitMask top) physicalPoleBody (diskData J R a) (chartPoleData J R z) (length R)

ipra_subst omittedPhysicalPoleSum [GaussianRationalBlockSums.subst_maskedPrefix,subst_diskData,
  subst_chartPoleData,subst_length]

/-- All original returned poles clear the query at the given denominator. -/
def poleClearance (R z G : PTm n) : Fm PTm n := .all
  (lt (var 0) (length (Syn.shift R)) ⟶
    lower (qsub (Syn.shift z) (entry (Syn.shift R) (var 0))) one (Syn.shift G))

ipra_subst poleClearance [subst_length,GaussianRationalLowerBounds.subst_lower,Syn.subst_shift,Syn.shift_subst,
  one,PTm.subst_succ,PTm.subst_zero]

theorem pole_clearance_at (R z G i : PTm n)
    (h : Γ ⊢[PRAAx] poleClearance R z G) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] lower (qsub z (entry R i)) one G := by
  have p := h.allE i
  simp only [Fm.subst_imp,subst_lt,subst_length,GaussianRationalLowerBounds.subst_lower,subst_qsub,subst_entry,one,
    PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at p
  exact p.impE hi

private theorem omit_complement_at (J R a i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (omitMask top) i (diskData J R a) ≐ monus one (diskBit J R a (entry R i) top) := by
  unfold omitMask
  rw [GaussianRationalFilteredProduct.complement_entry]
  exact congrMonus (.eqRefl _) ((RetainedHorizontalContourGeometry.top_span _).eqTrans (count_body_at J R a i top))

private theorem masked_physical_chart_at (J R a z G i : PTm n) (top : Bool)
    (hG : Γ ⊢[PRAAx] le one G) (h : Γ ⊢[PRAAx] lower (qsub z (entry R i)) one G) :
    Γ ⊢[PRAAx] inst2 (maskBody (omitMask top) physicalPoleBody) i
      (pairT (diskData J R a) (chartPoleData J R z)) ≐ qmul inverseRadius
        (inst2 (maskBody (omitMask top) (chartPoleBody top)) i
          (pairT (diskData J R a) (chartPoleData J R (normalizedRoot J z top)))) := by
  let K := omitMask top
  let r := entry R i
  let p := diskData J R a
  let x := chartPoleData J R z
  let y := chartPoleData J R (normalizedRoot J z top)
  have cut := omit_complement_at (Γ := Γ) J R a i top
  refine .orE (disk_bit_cases J R a r top) ?_ ?_
  · let Δ := (diskBit J R a r top ≐ zero) :: Γ
    have nz : Δ ⊢[PRAAx] neg (inst2 K i p ≐ zero) := by
      have hh : Δ ⊢[PRAAx] diskBit J R a r top ≐ zero := Prf.hyp0
      have e := cut.wk.eqTrans (monus_eq_of_right_zero hh)
      exact .impI (succ_ne_zero (e.wk.eqSymm.eqTrans Prf.hyp0))
    have orig := (mask_kept K physicalPoleBody p x i nz).eqTrans (physical_pole_at J R z i)
    have chart := (mask_kept K (chartPoleBody top) p y i nz).eqTrans
      (chart_pole_at J R (normalizedRoot J z top) i top)
    exact orig.eqTrans ((chart_pole_to_physical J z r G top hG.wk h.wk).eqTrans
      (qmul_congr (.eqRefl _) chart.eqSymm))
  · let Δ := (diskBit J R a r top ≐ one) :: Γ
    have hh : Δ ⊢[PRAAx] diskBit J R a r top ≐ one := Prf.hyp0
    have ez := cut.wk.eqTrans (monus_eq_zero_of_eq hh)
    exact (mask_zero K physicalPoleBody p x i ez).eqTrans
      (((qmul_congr (.eqRefl _) (mask_zero K (chartPoleBody top) p y i ez)).eqTrans (qmul_zero_right _)).eqSymm)

/-- Exact rescaling of the signed exterior row, retaining the original
omitted occurrences at every query. -/
theorem omitted_physical_chart (J R a z G : PTm n) (top : Bool)
    (hG : Γ ⊢[PRAAx] le one G) (hg : Γ ⊢[PRAAx] poleClearance R z G) :
    Γ ⊢[PRAAx] omittedPhysicalPoleSum J R a z top ≐
      qmul inverseRadius (omittedChartPoleSum J R a (normalizedRoot J z top) top) := by
  let K := omitMask top
  let N := length R
  let f := maskBody K physicalPoleBody
  let g := maskBody K (chartPoleBody top)
  let p := diskData J R a
  let x := pairT p (chartPoleData J R z)
  let y := pairT p (chartPoleData J R (normalizedRoot J z top))
  change Γ ⊢[PRAAx] sum f N x ≐ qmul inverseRadius (sum g N y)
  refine (GaussianRationalFiniteSum.sum_congr_bounded f (multiplyBody g) N x (pairT inverseRadius y)
    (.allI (.impI ?_))).eqTrans (sum_multiply g inverseRadius N y)
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (s N) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (length (s R)) := by
    have h0 : Δ ⊢[PRAAx] lt i (s N) := Prf.hyp0
    simpa only [N,s,Syn.shift,subst_length] using h0
  have hp : Δ ⊢[PRAAx] poleClearance (s R) (s z) (s G) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_poleClearance] using hg.shift.wk
  have cell := masked_physical_chart_at (s J) (s R) (s a) (s z) (s G) i top (Order.shift_one_le hG).wk
    (pole_clearance_at _ _ _ _ hp hi)
  have mul := multiply_body_at (Γ := Δ) g inverseRadius i
    (pairT (diskData (s J) (s R) (s a)) (chartPoleData (s J) (s R) (normalizedRoot (s J) (s z) top)))
  simpa only [f,g,K,p,x,y,s,Δ,i,Syn.shift,subst_pairT,subst_diskData,subst_chartPoleData,
    subst_normalizedRoot,subst_inverseRadius] using cell.eqTrans mul.eqSymm

/-- The unweighted literal exterior row is the physically scaled
logarithmic derivative of the computed complementary polynomial. -/
theorem omitted_physical_log_derivative (J R a lead z G : PTm n) (top : Bool)
    (hG : Γ ⊢[PRAAx] le one G) (hg : Γ ⊢[PRAAx] poleClearance R z G)
    (h : Γ ⊢[PRAAx] le one (normNumerator
      (evaluate (outsidePolynomial J R a lead top) (normalizedRoot J z top)))) :
    let w := normalizedRoot J z top
    let P := outsidePolynomial J R a lead top
    Γ ⊢[PRAAx] omittedPhysicalPoleSum J R a z top ≐ qmul inverseRadius
      (qmul (GaussianRationalHornerDerivative.evaluate P w) (reciprocal (evaluate P w))) :=
  (omitted_physical_chart J R a z G top hG hg).eqTrans
    (qmul_congr (.eqRefl _) (omitted_chart_log_derivative J R a lead _ top h).eqSymm)


/-- Read one physical masked pole as a Gaussian scale by the complement
of the report's original binary disk predicate. -/
theorem omitted_physical_pole_at (J R a z i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (maskBody (omitMask top) physicalPoleBody) i
      (pairT (diskData J R a) (chartPoleData J R z)) ≐
      GaussianRationalNaturalScale.natScale (monus one (diskBit J R a (entry R i) top))
        (reciprocal (qsub z (entry R i))) := by
  open GaussianRationalNaturalScale (natScale_congr natScale_zero natScale_one_canonical) in
  let K := omitMask top
  let r := entry R i
  let p := diskData J R a
  let x := chartPoleData J R z
  let u := diskBit J R a r top
  let w := reciprocal (qsub z r)
  have cut := omit_complement_at (Γ := Γ) J R a i top
  refine .orE (disk_bit_cases J R a r top) ?_ ?_
  · let Δ := (u ≐ zero) :: Γ
    have hh : Δ ⊢[PRAAx] u ≐ zero := Prf.hyp0
    have mark : Δ ⊢[PRAAx] monus one u ≐ one := monus_eq_of_right_zero hh
    have e := cut.wk.eqTrans mark
    have nz : Δ ⊢[PRAAx] neg (inst2 K i p ≐ zero) :=
      .impI (succ_ne_zero (e.wk.eqSymm.eqTrans Prf.hyp0))
    exact ((mask_kept K physicalPoleBody p x i nz).eqTrans (physical_pole_at J R z i)).eqTrans
      (((natScale_congr mark (.eqRefl w)).eqTrans
        (natScale_one_canonical w (GaussianRationalReciprocal.reciprocal_canonical _))).eqSymm)
  · let Δ := (u ≐ one) :: Γ
    have hh : Δ ⊢[PRAAx] u ≐ one := Prf.hyp0
    have mark : Δ ⊢[PRAAx] monus one u ≐ zero := monus_eq_zero_of_eq hh
    exact (mask_zero K physicalPoleBody p x i (cut.wk.eqTrans mark)).eqTrans
      (((natScale_congr mark (.eqRefl w)).eqTrans (natScale_zero w)).eqSymm)


open GaussianDominantPairAlgebra (radiusNumerator radius_represents radius_numerator_norm)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower_from_representation lower_congr product_lower norm_positive)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)

private theorem inverse_radius_lower : Γ ⊢[PRAAx] lower (inverseRadius : PTm n) one (num 63) := by
  let D : PTm n := num 63
  let A : PTm n := num 32
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_succ (num 62)
  have hA : Γ ⊢[PRAAx] le one A := Common.one_le_succ (num 31)
  have prod := mul_le_mul_left (D*D) (positive_product A A hA hA)
  exact lower_from_representation _ _ _ _ _ hD hD (radius_represents A D hD)
    (le_congr (by ipra_ring)
      (congrMul (.eqRefl _) (radius_numerator_norm A).eqSymm) prod)

private theorem chart_factor_lower (J z r G : PTm n) (top : Bool)
    (hG : Γ ⊢[PRAAx] le one G) (h : Γ ⊢[PRAAx] lower (qsub z r) one G) :
    Γ ⊢[PRAAx] lower (qsub (normalizedRoot J z top) (normalizedRoot J r top)) one (num 63*G) :=
  lower_congr (chart_factor J z r top).eqSymm (one_mul one) (.eqRefl _)
    (product_lower _ _ _ _ _ _ (Common.one_le_succ (num 62)) hG inverse_radius_lower h)

/-- The actual complementary polynomial has a positive denominator norm
whenever its original leading coefficient and all poles clear the query. -/
theorem outside_norm_positive (J R a lead z G : PTm n) (top : Bool)
    (hG : Γ ⊢[PRAAx] le one G) (hg : Γ ⊢[PRAAx] poleClearance R z G)
    (hLead : Γ ⊢[PRAAx] le one (normNumerator lead)) :
    Γ ⊢[PRAAx] le one (normNumerator
      (evaluate (outsidePolynomial J R a lead top) (normalizedRoot J z top))) := by
  let w := normalizedRoot J z top
  let P := outsidePolynomial J R a lead top
  let N := length R
  let B := num 63*G
  let D := rawDen lead
  let f := factorBody top
  let x := factorData J R w
  let full := qmul lead (fullLinearProduct J R w top)
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (Common.one_le_succ (num 62)) hG
  have hD : Γ ⊢[PRAAx] le one D := raw_den_positive lead
  have hf : Γ ⊢[PRAAx] GaussianRationalFiniteLowerProduct.factorsLower f N x B := by
    refine .allI (.impI ?_)
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh N) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (length (sh R)) := by
      have h0 : Δ ⊢[PRAAx] lt i (sh N) := Prf.hyp0
      simpa only [sh,N,Syn.shift,subst_length] using h0
    have hp : Δ ⊢[PRAAx] poleClearance (sh R) (sh z) (sh G) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_poleClearance] using hg.shift.wk
    have lowerFactor := chart_factor_lower (sh J) (sh z) (entry (sh R) i) (sh G) top
      (Order.shift_one_le hG).wk (pole_clearance_at _ _ _ _ hp hi)
    simpa only [f,w,x,B,Δ,sh,i,Syn.shift,subst_factorData,subst_normalizedRoot,
      PTm.subst_mul,PTm.subst_num] using
      lower_congr (factor_body_at (sh J) (sh R) (normalizedRoot (sh J) (sh z) top) i top).eqSymm
        (.eqRefl _) (.eqRefl _) lowerFactor
  have lowerLead : Γ ⊢[PRAAx] lower lead one D :=
    lower_from_representation _ _ _ _ _ hD hD (raw_represents lead)
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (D*D) hLead))
  have hBN : Γ ⊢[PRAAx] le one (pw B N) := pw_one_le hB N
  have lowerFull : Γ ⊢[PRAAx] lower full one (D*pw B N) :=
    lower_congr (.eqRefl _) (one_mul one) (.eqRefl _)
      (product_lower _ _ _ _ _ _ hD hBN lowerLead
        (GaussianRationalFiniteLowerProduct.uniform_product_lower f N x B hB hf))
  have hFull := norm_positive full one _ (le_refl one) (positive_product _ _ hD hBN) lowerFull
  have eq := selected_factorization_of_full_product (Γ := Γ) J R a lead full w top (.eqRefl _)
  have hEval : Γ ⊢[PRAAx] neg (evaluate P w ≐ qzero) := .impI
    (.impE (GaussianRationalRootLogDerivative.nonzero_of_norm_positive full hFull).wk
      (eq.wk.eqTrans ((qmul_congr Prf.hyp0 (.eqRefl _)).eqTrans
        (GaussianRationalSyntheticDivision.qmul_zero_left _))))
  exact GaussianRationalFiniteRoots.norm_positive_of_nonzero (evaluate P w)
    (GaussianRationalHorner.horner_canonical _ _ _) hEval

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalDiskOutsidePolynomial
