import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDiskSelectedRoots
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Counting.CountedDiskBlaschkeFactorization
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFilteredProduct

/-! # Partition the exact outer-chart factors by the original disk mask -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalDiskFactorPartition

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel)
open GaussianRationalHorner (canonical canonical_congr qmul)
open GaussianRationalMetric (qsub subst_qsub qsub_canonical)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalFiniteProduct (qprod subst_qprod product_index_congr product_congr_bounded)
open GaussianRationalFilteredProduct (selectedPrefix complement partition_product)
open GaussianRationalBlockSums (filteredData subst_filteredData selectedBody selected_body_at)
open CountedDiskBlaschkeFactorization (linearBody linearProduct linear_at)
open RetainedHorizontalCostFold (diskData subst_diskData countBody diskCount subst_diskCount)
open RetainedHorizontalDiskSelectedRoots
  (normalizedRoot subst_normalizedRoot selectedRoots subst_selectedRoots selected_entry rank_eq_disk_count)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorData (J R z : PTm n) : PTm n := pairT (pairT J R) z

ipra_subst factorData

def factorBody (top : Bool) : PTm 2 :=
  let p := fstT (var 1)
  qsub (sndT (var 1)) (normalizedRoot (fstT p) (entry (sndT p) (var 0)) top)

theorem factor_body_at (J R z i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (factorBody top) i (factorData J R z) ≐ qsub z (normalizedRoot J (entry R i) top) := by
  simp only [factorBody,inst2,subst_qsub,subst_normalizedRoot,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) (pairT J R) z
  apply qsub_congr (snd_pair _ _)
  ipra_congr (normalizedRoot (var 0) (var 1) top : PTm 2)
    with [p.fstE,entry_congr p.sndE (.eqRefl i)] using [factorData,subst_normalizedRoot]

private theorem selected_product (J R a z : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] selectedPrefix (countBody top) (factorBody top) (length R) (diskData J R a)
      (factorData J R z) (length R) ≐
        linearProduct (selectedRoots J R a top) (diskCount J R a top) z := by
  refine (product_index_congr _ (rank_eq_disk_count J R a top) (.eqRefl _)).eqTrans ?_
  refine product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (s (diskCount J R a top)) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (diskCount (s J) (s R) (s a) top) := by
    simpa only [Δ,i,s,Syn.shift,subst_diskCount] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s (diskCount J R a top)))
  have left := (selected_body_at (Γ := Δ) (countBody top) (factorBody top) (length (s R))
    (diskData (s J) (s R) (s a)) (factorData (s J) (s R) (s z)) i).eqTrans
      (factor_body_at (s J) (s R) (s z) (sel (countBody top) i (length (s R)) (diskData (s J) (s R) (s a))) top)
  have right := (linear_at (selectedRoots (s J) (s R) (s a) top) (s z) i).eqTrans
    (qsub_congr (.eqRefl _) (selected_entry (s J) (s R) (s a) i top hi))
  simpa only [Δ,i,s,Syn.shift,subst_filteredData,subst_length,subst_diskData,subst_factorData,subst_pairT,
    subst_selectedRoots,RetainedHorizontalDiskSelectedRoots.selectedIndex] using left.eqTrans right.eqSymm

/-- The product of factors over the original returned root occurrences,
after normalizing at the signed center and radius (63/32). -/
def fullLinearProduct (J R z : PTm n) (top : Bool) : PTm n :=
  qprod (factorBody top) (length R) (factorData J R z)

ipra_subst fullLinearProduct [subst_qprod,subst_length,subst_factorData]

/-- The complementary product uses exactly those occurrences omitted by
the strict original disk bit. -/
def omittedLinearProduct (J R a z : PTm n) (top : Bool) : PTm n :=
  selectedPrefix (complement (countBody top)) (factorBody top) (length R) (diskData J R a)
    (factorData J R z) (length R)

theorem linear_partition (J R a z : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] fullLinearProduct J R z top ≐
      qmul (linearProduct (selectedRoots J R a top) (diskCount J R a top) z)
        (omittedLinearProduct J R a z top) := by
  refine (partition_product (countBody top) (factorBody top) (length R) (diskData J R a)
    (factorData J R z) (.allI (.impI ?_))).eqTrans
      (qmul_congr (selected_product J R a z top) (.eqRefl _))
  let s (t : PTm n) := Syn.shift t
  have e := factor_body_at (Γ := lt (var 0) (Syn.shift (length R)) :: Γ.map Fm.shift)
    (s J) (s R) (s z) (var 0) top
  simpa only [s,Syn.shift,subst_factorData] using canonical_congr e (qsub_canonical _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalDiskFactorPartition
