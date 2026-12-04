import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDiskFactorPartition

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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalDiskOutsidePolynomial
