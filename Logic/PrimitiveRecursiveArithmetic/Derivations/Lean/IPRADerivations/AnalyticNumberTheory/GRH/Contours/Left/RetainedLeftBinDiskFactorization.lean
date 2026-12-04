import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinDiskCount
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFilteredProduct

/-! # Compute the complement of the exact counted left-bin factors -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinDiskFactorization

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel)
open GaussianRationalHorner (evaluate subst_evaluate qmul subst_qmul qzero canonical)
open GaussianRationalMetric (qsub qsub_canonical qnormSq)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiniteProduct (qprod product_index_congr product_congr_bounded product_zero product_succ)
open GaussianRationalFilteredProduct (selectedPrefix complement partition_product)
open GaussianRationalBlockSums (selectedBody filteredData subst_filteredData selected_body_at)
open GaussianRationalReconstruction (factors factors_zero factors_succ reconstruct reconstruct_length subst_reconstruct)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity subst_scaled)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalLowerBounds (lower)
open CountedDiskBlaschkeFactorization (linearBody linearProduct linear_at)
open CountedDiskCauchyUnitCircle (unitCircleCap)
open RetainedHorizontalReflectedCenter (sourceFactorization)
open RetainedHorizontalReportCharge (denominator upperNumerator)
open RetainedLeftBinDiskCount (binCount subst_binCount binaryMask subst_binaryMask selectedRadius rank_eq_bin_count
  selectedRoots subst_selectedRoots selected_entry normalizedRoot rootBody root_body_at
  factorBody factorData subst_factorData factor_body_at fullLinearProduct subst_fullLinearProduct
  native_count_of_selected_chart selectedRadiusAt selected_chart_count_power)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The returned split polynomial has its full affine product at this bin. -/
def fullProductLaw (P R center lead : PTm n) : Fm PTm n :=
  .all (evaluate (Syn.shift P) (var 0) ≐
    qmul (Syn.shift lead) (fullLinearProduct (Syn.shift R) (Syn.shift center) (var 0)))

theorem full_product_at (P R center lead z : PTm n) (h : Γ ⊢[PRAAx] fullProductLaw P R center lead) :
    Γ ⊢[PRAAx] evaluate P z ≐ qmul lead (fullLinearProduct R center z) := by
  simpa only [fullProductLaw,Fm.subst_eq,subst_evaluate,subst_qmul,subst_fullLinearProduct,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE z

private theorem selected_product (mask : PTm 2) (R p center z : PTm n)
    (binary : Γ ⊢[PRAAx] binaryMask mask R p) :
    Γ ⊢[PRAAx] selectedPrefix mask factorBody (length R) p (factorData R center z) (length R) ≐
      linearProduct (selectedRoots mask R p center) (binCount mask R p) z := by
  refine (product_index_congr _ (rank_eq_bin_count mask R p binary) (.eqRefl _)).eqTrans ?_
  refine product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (s (binCount mask R p)) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (binCount mask (s R) (s p)) := by
    simpa only [Δ,i,s,Syn.shift,subst_binCount] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s (binCount mask R p)))
  have left := (selected_body_at (Γ := Δ) mask factorBody (length (s R)) (s p) (factorData (s R) (s center) (s z)) i).eqTrans
    (factor_body_at (s R) (s center) (s z) _)
  have right := (linear_at (selectedRoots mask (s R) (s p) (s center)) (s z) i).eqTrans
    (qsub_congr (.eqRefl _) (selected_entry mask (s R) (s p) (s center) i hi))
  simpa only [Δ,i,s,Syn.shift,subst_filteredData,subst_length,subst_factorData,subst_pairT,
    subst_selectedRoots] using left.eqTrans right.eqSymm

def omittedLinearProduct (mask : PTm 2) (R p center z : PTm n) : PTm n :=
  selectedPrefix (complement mask) factorBody (length R) p (factorData R center z) (length R)

theorem linear_partition (mask : PTm 2) (R p center z : PTm n)
    (binary : Γ ⊢[PRAAx] binaryMask mask R p) :
    Γ ⊢[PRAAx] fullLinearProduct R center z ≐
      qmul (linearProduct (selectedRoots mask R p center) (binCount mask R p) z)
        (omittedLinearProduct mask R p center z) := by
  refine (partition_product mask factorBody (length R) p (factorData R center z) (.allI (.impI ?_))).eqTrans
    (qmul_congr (selected_product mask R p center z binary) (.eqRefl _))
  let s (t : PTm n) := Syn.shift t
  have e := factor_body_at (Γ := lt (var 0) (Syn.shift (length R)) :: Γ.map Fm.shift) (s R) (s center) (s z) (var 0)
  exact GaussianRationalHorner.canonical_congr
    (by simpa only [s,Syn.shift,subst_factorData] using e) (qsub_canonical _ _)

def omittedCount (mask : PTm 2) (R p : PTm n) : PTm n := rank (complement mask) (length R) p

ipra_subst omittedCount [rank,subst_length]

private def reverseBody (mask : PTm 2) : PTm 2 :=
  inst2 (selectedBody (complement mask) rootBody) (monus (fstT (var 1)) (succ (var 0))) (sndT (var 1))

private def omittedData (mask : PTm 2) (R p center : PTm n) : PTm n :=
  pairT (omittedCount mask R p) (filteredData (length R) p (pairT center R))

ipra_subst omittedData [subst_omittedCount,subst_filteredData,subst_length,subst_pairT]

private def reversedOmitted (mask : PTm 2) (R p center : PTm n) : PTm n :=
  sequence (reverseBody mask) (omittedCount mask R p) (omittedData mask R p center)

ipra_subst reversedOmitted [subst_sequence,subst_omittedCount,subst_omittedData]

private theorem double_index (N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] monus N (succ (monus N (succ i))) ≐ i :=
  (congrMonus (LeanProofs.IPRA.AnalyticNumberTheory.Totatives.split_lt hi) (.eqRefl _)).eqTrans (add_monus' _ _)

private theorem reversed_omitted_entry (mask : PTm 2) (R p center i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (omittedCount mask R p)) :
    let N := omittedCount mask R p
    let j := sel (complement mask) i (length R) p
    Γ ⊢[PRAAx] entry (reversedOmitted mask R p center) (monus N (succ i)) ≐ normalizedRoot center (entry R j) := by
  intro N j
  let K := complement mask
  let x := filteredData (length R) p (pairT center R)
  let k := monus N (succ i)
  have decode := sequence_decode (reverseBody mask) (x := omittedData mask R p center) (Common.monus_succ_lt N i hi)
  have read : Γ ⊢[PRAAx] inst2 (reverseBody mask) k (omittedData mask R p center) ≐ inst2 (selectedBody K rootBody) i x := by
    change Γ ⊢[PRAAx] Syn.subst ![k, omittedData mask R p center] (reverseBody mask) ≐ _
    simp only [reverseBody,subst_inst2,PTm.subst_monus,PTm.subst_succ,subst_fstT,subst_sndT,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrInst2 (selectedBody K rootBody)
      ((congrMonus (fst_pair N x) (.eqRefl (succ k))).eqTrans (double_index N i hi)) (snd_pair N x)
  exact decode.eqTrans (read.eqTrans
    ((selected_body_at K rootBody (length R) p (pairT center R) i).eqTrans (root_body_at R center j)))

private theorem reversed_omitted_product (mask : PTm 2) (R p center z : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalReconstruction.product (reversedOmitted mask R p center) (omittedCount mask R p) z ≐
      omittedLinearProduct mask R p center z := by
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let K := complement mask
  let N := omittedCount mask R p
  let V := reversedOmitted mask (s R) (s p) (s center)
  let m := omittedCount mask (s R) (s p)
  let y := s z
  let x := filteredData (length (s R)) (s p) (factorData (s R) (s center) y)
  let S := reversedOmitted mask R p center
  let data := filteredData (length R) p (factorData R center z)
  let E := factors V m y i ≐ qprod (selectedBody K factorBody) i x
  have proven : Γ ⊢[PRAAx] E.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have start := (factors_zero (Γ := Γ) S N z).eqTrans (product_zero (selectedBody K factorBody) data).eqSymm
      simpa [E,V,m,y,i,x,S,N,data,s,Syn.subst_inst_shift] using start
    · simp [E,V,m,y,i,x,s,subst_repl_shift]
      refine .impI ?_
      let Δ := lt i m :: E :: Γ.map Fm.shift
      have hi : Δ ⊢[PRAAx] lt i m := .hyp0
      have e := reversed_omitted_entry mask (s R) (s p) (s center) i hi
      have fAt := (selected_body_at (Γ := Δ) K factorBody (length (s R)) (s p) (factorData (s R) (s center) y) i).eqTrans
        (factor_body_at (s R) (s center) y _)
      have hit := (qsub_congr (.eqRefl y) e).eqTrans fAt.eqSymm
      have step := (factors_succ (Γ := Δ) V m y i).eqTrans
        ((qmul_congr hit (Prf.hyp1 : Δ ⊢[PRAAx] E)).eqTrans
          ((qmul_commutative _ _).eqTrans (product_succ (selectedBody K factorBody) i x).eqSymm))
      rw [show Syn.shift (omittedCount mask R p) = omittedCount mask (s R) (s p) by simp only [s,Syn.shift,subst_omittedCount]]
      simpa [Δ,E,V,m,y,i,x,s] using step
  simpa [E,V,m,y,i,x,S,N,data,s,Syn.subst_inst_shift,GaussianRationalReconstruction.product,
    omittedLinearProduct,selectedPrefix,omittedCount,K,rank] using proven

/-- The actual omitted factors keep the original leading coefficient. -/
def outsidePolynomial (mask : PTm 2) (R p center lead : PTm n) : PTm n :=
  let N := omittedCount mask R p
  scaled (reconstruct (reversedOmitted mask R p center) N N) lead

ipra_subst outsidePolynomial [subst_scaled,subst_reconstruct,subst_reversedOmitted,subst_omittedCount]

theorem outside_length (mask : PTm 2) (R p center lead : PTm n) :
    Γ ⊢[PRAAx] length (outsidePolynomial mask R p center lead) ≐ succ (omittedCount mask R p) :=
  (scaled_length _ _).eqTrans (reconstruct_length _ _ _)

theorem outside_product (mask : PTm 2) (R p center lead z : PTm n) :
    Γ ⊢[PRAAx] evaluate (outsidePolynomial mask R p center lead) z ≐ qmul lead (omittedLinearProduct mask R p center z) :=
  (evaluation_linearity _ _ _).eqTrans (qmul_congr (.eqRefl _)
    ((GaussianRationalReconstruction.product_evaluation _ _ _).eqTrans (reversed_omitted_product mask R p center z)))

theorem selected_factorization_of_full_product (mask : PTm 2) (R p center lead f z : PTm n)
    (binary : Γ ⊢[PRAAx] binaryMask mask R p) (h : Γ ⊢[PRAAx] f ≐ qmul lead (fullLinearProduct R center z)) :
    Γ ⊢[PRAAx] f ≐ qmul (evaluate (outsidePolynomial mask R p center lead) z)
      (linearProduct (selectedRoots mask R p center) (binCount mask R p) z) :=
  h.eqTrans ((qmul_congr (.eqRefl _) (linear_partition mask R p center z binary)).eqTrans
    ((qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans
      ((qmul_associative _ _ _).eqSymm.eqTrans
        (qmul_congr (outside_product mask R p center lead z).eqSymm (.eqRefl _)))))

private theorem factorization_on_circle (mask : PTm 2) (P R p center lead : PTm n)
    (binary : Γ ⊢[PRAAx] binaryMask mask R p) (h : Γ ⊢[PRAAx] fullProductLaw P R center lead) :
    Γ ⊢[PRAAx] sourceFactorization P (outsidePolynomial mask R p center lead)
      (selectedRoots mask R p center) (binCount mask R p) := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let z : PTm (n+1) := var 0
  let Δ := (canonical z ⋏ qnormSq z ≐ fraction one one) :: Γ.map Fm.shift
  have b : Δ ⊢[PRAAx] binaryMask mask (s R) (s p) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_binaryMask] using binary.shift.wk
  have eq := selected_factorization_of_full_product mask (s R) (s p) (s center) (s lead) (evaluate (s P) z) z b h.allOpen.wk
  simpa only [Δ,z,s,Syn.shift,subst_outsidePolynomial,subst_selectedRoots,subst_binCount] using eq

/-- The full returned split on a live signed bin pays the original count
charge at the same split and local contour center. -/
theorem native_count_of_full_chart (mask : PTm 2) (q j R p center P lead : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (binary : Γ ⊢[PRAAx] binaryMask mask R p) (radius : Γ ⊢[PRAAx] selectedRadius mask R p center)
    (h : Γ ⊢[PRAAx] fullProductLaw P R center lead)
    (hcap : Γ ⊢[PRAAx] unitCircleCap P (num 200*q*(j+num 8)*(j+num 8)))
    (hlower : Γ ⊢[PRAAx] lower (evaluate P qzero) one (num 8)) :
    Γ ⊢[PRAAx] le (denominator q j (num 16)*binCount mask R p) (num 45*upperNumerator q j (num 16)) :=
  native_count_of_selected_chart mask q j R p center P (outsidePolynomial mask R p center lead) (omittedCount mask R p)
    hq binary radius (outside_length mask R p center lead)
    (factorization_on_circle mask P R p center lead binary h)
    (selected_factorization_of_full_product mask R p center lead (evaluate P qzero) qzero binary
      (full_product_at P R center lead qzero h)) hcap hlower

/-- The literal returned product proves the disk power comparison at an
arbitrary certified selected radius, keeping the same original mask and count. -/
theorem full_chart_count_power_at_radius (mask : PTm 2) (q j R p center P lead A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B)
    (binary : Γ ⊢[PRAAx] binaryMask mask R p) (radius : Γ ⊢[PRAAx] selectedRadiusAt mask R p center A B)
    (h : Γ ⊢[PRAAx] fullProductLaw P R center lead)
    (hcap : Γ ⊢[PRAAx] unitCircleCap P (num 200*q*(j+num 8)*(j+num 8)))
    (hlower : Γ ⊢[PRAAx] lower (evaluate P qzero) one (num 8)) :
    Γ ⊢[PRAAx] le (pw B (binCount mask R p))
      (RetainedHorizontalReportCharge.chargeArgument q j*pw A (binCount mask R p)) :=
  selected_chart_count_power mask q j R p center P (outsidePolynomial mask R p center lead) (omittedCount mask R p)
    A B hB binary radius (outside_length mask R p center lead)
    (factorization_on_circle mask P R p center lead binary h)
    (selected_factorization_of_full_product mask R p center lead (evaluate P qzero) qzero binary
      (full_product_at P R center lead qzero h)) hcap hlower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinDiskFactorization
