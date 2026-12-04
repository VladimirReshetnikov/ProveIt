import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDiskRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostFold
import IPRADerivations.Foundations.FilteredEnumerationCode

/-! # Exact selected occurrences in the original horizontal outer chart -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalDiskSelectedRoots

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_spec)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (subst_sel sel_congr)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Common (congrSg)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open GaussianRationalHorner (qmul canonical qmul_canonical canonical_congr)
open GaussianRationalMetric (qsub bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalTravelScaling (inverse)
open RetainedHorizontalCostDiskMask (center subst_center diskBit disk_bit_cases)
open RetainedHorizontalCostFold (diskData subst_diskData countBody count_body_at diskCount subst_diskCount)
open RetainedHorizontalDiskRadius (selected_root_in_outer_chart)
open RetainedRadiusMark (radiusMark radius_mark_in_range)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The chart coordinate of a returned root in the exact (63/32) disk. -/
def normalizedRoot (J r : PTm n) (top : Bool) : PTm n :=
  qmul (inverse (num 63) (num 32)) (qsub r (center J top))

ipra_subst normalizedRoot [GaussianRationalTravelScaling.subst_inverse,
  GaussianRationalMetric.subst_qsub, subst_center, PTm.subst_num]

theorem rank_eq_disk_count (J R a : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] rank (countBody top) (length R) (diskData J R a) ≐ diskCount J R a top := by
  refine sum_congr_bounded (sgB (countBody top)) (countBody top) _ _ _ (.allI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let B := diskBit (s J) (s R) (s a) (entry (s R) i) top
  let Δ := lt i (s (length R)) :: Γ.map Fm.shift
  rw [show Syn.shift (diskData J R a) = diskData (s J) (s R) (s a) by simp only [s,Syn.shift,subst_diskData],
    inst2_sgB]
  have h := count_body_at (Γ := Δ) (s J) (s R) (s a) i top
  refine (congrSg h).eqTrans (.eqTrans ?_ h.eqSymm)
  have sg_bit : Δ ⊢[PRAAx] sg B ≐ B := by
    refine .orE (disk_bit_cases (s J) (s R) (s a) (entry (s R) i) top) ?_ ?_
    · exact (congrSg Prf.hyp0).eqTrans (sg_zero.eqTrans Prf.hyp0.eqSymm)
    · exact (congrSg Prf.hyp0).eqTrans ((sg_succ zero).eqTrans Prf.hyp0.eqSymm)
  exact sg_bit

def selectedIndex (J R a k : PTm n) (top : Bool) : PTm n :=
  sel (countBody top) k (length R) (diskData J R a)

ipra_subst selectedIndex [subst_sel,subst_length,subst_diskData]

private def selectedBody (top : Bool) : PTm 2 :=
  let p := fstT (var 1)
  let R := sndT p
  let j := sel (countBody top) (var 0) (length R) (var 1)
  normalizedRoot (fstT p) (entry R j) top

/-- Enumerate the exact picked occurrences in the outer chart. -/
def selectedRoots (J R a : PTm n) (top : Bool) : PTm n :=
  sequence (selectedBody top) (diskCount J R a top) (diskData J R a)

ipra_subst selectedRoots [LeanProofs.IPRA.Foundations.MasterCertificate.subst_sequence,
  subst_diskCount,subst_diskData]

theorem selected_length (J R a : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] length (selectedRoots J R a top) ≐ diskCount J R a top :=
  sequence_length _ _ _

theorem selected_index_kept (J R a k : PTm n) (top : Bool)
    (hk : Γ ⊢[PRAAx] lt k (diskCount J R a top)) :
    let i := selectedIndex J R a k top
    Γ ⊢[PRAAx] lt i (length R) ⋏ (diskBit J R a (entry R i) top ≐ one) := by
  intro i
  have rankBound := lt_congr (.eqRefl _) (rank_eq_disk_count J R a top).eqSymm hk
  have spec := sel_spec (countBody top) rankBound
  refine .andI spec.andE₁ ?_
  let r := entry R i
  refine .orE (disk_bit_cases J R a r top) ?_ Prf.hyp0
  exact .botE _ (.impE spec.andE₂.andE₁.wk ((count_body_at J R a i top).wk.eqTrans Prf.hyp0))

theorem selected_entry (J R a k : PTm n) (top : Bool)
    (hk : Γ ⊢[PRAAx] lt k (diskCount J R a top)) :
    Γ ⊢[PRAAx] entry (selectedRoots J R a top) k ≐
      normalizedRoot J (entry R (selectedIndex J R a k top)) top := by
  refine (sequence_decode (selectedBody top) (x := diskData J R a) hk).eqTrans ?_
  simp only [selectedBody,selectedIndex,inst2,subst_normalizedRoot,subst_entry,subst_sel,subst_length,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) (pairT J R) a
  have hlen : Γ ⊢[PRAAx] length (sndT (fstT (diskData J R a))) ≐ length R := by
    ipra_congr (length (var 0) : PTm 1) with [p.sndE] using [diskData,subst_length]
  have index := sel_congr (countBody top) (.eqRefl k) hlen (.eqRefl (diskData J R a))
  ipra_congr (normalizedRoot (var 0) (var 1) top : PTm 2)
    with [p.fstE,entry_congr p.sndE index] using [diskData,subst_normalizedRoot]

/-- Every entry of the compact chart table is canonical and satisfies
the sharp radius needed by the outer-circle count. -/
theorem selected_entry_bounds (J R a k : PTm n) (top : Bool)
    (ha : Γ ⊢[PRAAx] le a (length R)) (hk : Γ ⊢[PRAAx] lt k (diskCount J R a top)) :
    let r := entry (selectedRoots J R a top) k
    Γ ⊢[PRAAx] canonical r ⋏ bounded r (num 44) (num 45) := by
  intro r
  have eq := selected_entry J R a k top hk
  have hit := (selected_index_kept J R a k top hk).andE₂
  exact .andI (canonical_congr eq (qmul_canonical _ _))
    (bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (selected_root_in_outer_chart J R a _ top ha hit))

theorem computed_selected_entry_bounds (J R k : PTm n) (top : Bool)
    (hk : Γ ⊢[PRAAx] lt k (diskCount J R (radiusMark J R top) top)) :
    let r := entry (selectedRoots J R (radiusMark J R top) top) k
    Γ ⊢[PRAAx] canonical r ⋏ bounded r (num 44) (num 45) :=
  selected_entry_bounds J R _ k top (radius_mark_in_range J R top) hk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalDiskSelectedRoots
