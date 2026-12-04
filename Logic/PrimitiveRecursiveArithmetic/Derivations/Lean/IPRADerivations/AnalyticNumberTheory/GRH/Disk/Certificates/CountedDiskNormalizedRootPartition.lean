import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFilteredProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Counting.CountedDiskBlaschkeCount
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Counting.CountedDiskBlaschkeFactorization
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorSchedule
import IPRADerivations.Foundations.BoundedSyntax

/-! The weak counted-circle test partitions an actual normalized root
packet and its linear product, with each occurrence kept once. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskNormalizedRootPartition

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit bit_subst bounded_reflection bit_zero_iff)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_spec)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open ComplexLogarithmRemainder (normSq)
open CountedDiskBlaschkeCount (rootRadii)
open CountedDiskBlaschkeFactorization (linearBody linearProduct linear_at)
open CountedDiskMercatorFactor (outsideCut outside_of_not_inside)
open CountedDiskMercatorSchedule (outsideRoots)
open GaussianRationalBlockSums (selectedBody filteredData selected_body_at)
open GaussianRationalFilteredProduct (selectedPrefix complement complement_entry partition_product)
open GaussianRationalFiniteProduct (product_index_congr product_congr_bounded)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalHorner (canonical canonical_congr qmul)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (bounded bounded_iff qsub_canonical)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (canonicalCoefficients subst_canonicalCoefficients qmul_congr qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def insideTest : BFm 1 :=
  .le ((num 15*num 15)*normSq (rawGaussian (var 0)))
    ((num 14*num 14)*(rawDen (var 0)*rawDen (var 0)))

def insideBit (u : PTm n) : PTm n := bit insideTest ![u]

private theorem inside_iff (u : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (bounded u (num 14) (num 15)) ((LeanProofs.IPRA.Foundations.BoundedSyntax.formula insideTest).subst ![u]) := by
  simpa only [le, insideTest, BFm.le, LeanProofs.IPRA.Foundations.BoundedSyntax.formula, Fm.subst_eq, PTm.subst_monus,
    ConciseIPRA.PTm.subst_zero, PTm.subst_mul, PTm.subst_num, Syn.subst_var,
    Matrix.cons_val_zero, GaussianRationalL1.subst_rawDen, GaussianRationalL1.subst_rawGaussian,
    ComplexLogarithmRemainder.subst_normSq] using
    (bounded_iff u (rawGaussian u) (rawDen u) (num 14) (num 15)
      (raw_den_positive u) (Common.one_le_succ (num 14)) (raw_represents u))

theorem inside_bit_one (u : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (insideBit u ≐ one) (bounded u (num 14) (num 15)) :=
  (bounded_reflection _ _).iffTrans (inside_iff u).iffSymm

theorem inside_bit_zero (u : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (insideBit u ≐ zero) (neg (bounded u (num 14) (num 15))) :=
  by
    have e := bit_zero_iff (Γ := Γ) insideTest ![u]
    have c := inside_iff (Γ := Γ) u
    exact Prf.iffI (.impI (.impI (e.wk.wk.iffMp Prf.hyp1 |>.impE (c.wk.wk.iffMp Prf.hyp0))))
      (.impI (e.wk.iffMpr (.impI (Prf.hyp1.impE (c.wk.wk.iffMpr Prf.hyp0)))))

def mask : PTm 2 := insideBit (entry (var 1) (var 0))

theorem mask_entry (R i : PTm n) : inst2 mask i R = insideBit (entry R i) := by
  rw [mask, insideBit]
  unfold inst2
  rw [bit_subst]
  congr 1
  funext j
  fin_cases j
  change Syn.subst ![i,R] (entry (var 1) (var 0)) = entry R i
  simp only [subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

def listBody (K : PTm 2) : PTm 2 :=
  entry (var 1) (sel K (var 0) (length (var 1)) (var 1))

def filtered (K : PTm 2) (R : PTm n) : PTm n :=
  sequence (listBody K) (rank K (length R) R) R

def selected (R : PTm n) : PTm n := filtered mask R
def outward (R : PTm n) : PTm n := filtered (complement mask) R

ipra_subst filtered [rank]
ipra_subst selected
ipra_subst outward

theorem filtered_length (K : PTm 2) (R : PTm n) :
    Γ ⊢[PRAAx] length (filtered K R) ≐ rank K (length R) R :=
  sequence_length _ _ _

private theorem list_body_at (K : PTm 2) (R i : PTm n) :
    inst2 (listBody K) i R = entry R (sel K i (length R) R) := by
  simp only [listBody, inst2, subst_entry, LeanProofs.IPRA.Foundations.SequenceComposition.subst_length,
    LeanProofs.IPRA.Foundations.FilteredEnumerationCode.subst_sel, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem filtered_entry (K : PTm 2) (R i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (length (filtered K R))) :
    Γ ⊢[PRAAx] entry (filtered K R) i ≐ entry R (sel K i (length R) R) := by
  simpa only [filtered, list_body_at] using
    (sequence_decode (listBody K) (x := R) (lt_congr (.eqRefl _) (filtered_length _ _) hi))

private theorem entry_canonical (R i : PTm n) (h : Γ ⊢[PRAAx] canonicalCoefficients R)
    (hi : Γ ⊢[PRAAx] lt i (length R)) : Γ ⊢[PRAAx] canonical (entry R i) := by
  have h' := h.allE i
  have read : Γ ⊢[PRAAx] lt i (length R) ⟶ canonical (entry R i) := by
    simpa only [Fm.subst_imp, subst_lt, LeanProofs.IPRA.Foundations.SequenceComposition.subst_length,
      Syn.inst_zero, Syn.subst_inst_shift,
      subst_entry, GaussianRationalHorner.subst_canonical, Syn.subst_var] using h'
  exact read.impE hi

theorem filtered_canonical (K : PTm 2) (R : PTm n) (h : Γ ⊢[PRAAx] canonicalCoefficients R) :
    Γ ⊢[PRAAx] canonicalCoefficients (filtered K R) := by
  refine .allI (.impI ?_)
  let S := Syn.shift R
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (filtered K S)) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (length (filtered K S)) := Prf.hyp0
  have hs := sel_spec K (lt_congr (.eqRefl _) (filtered_length K S) hi)
  have hcan : Δ ⊢[PRAAx] canonicalCoefficients S := by simpa only [Δ, S, Fm.shift, Syn.shift, subst_canonicalCoefficients] using (h.shift.wk (ψ := lt i (length (filtered K S))))
  simpa [Δ, S, i, Syn.shift] using canonical_congr (filtered_entry K S i hi)
    (entry_canonical _ _ hcan hs.andE₁)

private theorem selected_inside (R i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length (selected R))) :
    Γ ⊢[PRAAx] bounded (entry (selected R) i) (num 14) (num 15) := by
  let u := entry R (sel mask i (length R) R)
  have hs := sel_spec mask (lt_congr (.eqRefl _) (filtered_length mask R) hi)
  have hn := hs.andE₂.andE₁
  rw [mask_entry] at hn
  have h : Γ ⊢[PRAAx] insideBit u ≐ one := by
    refine .orE (LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases insideTest ![u]) ?_ Prf.hyp0
    exact .botE _ (.impE hn.wk Prf.hyp0)
  exact bound_congr (filtered_entry mask R i hi).eqSymm (.eqRefl _) (.eqRefl _)
    ((inside_bit_one u).iffMp h)

theorem selected_radii (R : PTm n) (h : Γ ⊢[PRAAx] canonicalCoefficients R) :
    Γ ⊢[PRAAx] rootRadii (selected R) (length (selected R)) := by
  refine .allI (.impI ?_)
  let S := Syn.shift R
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (selected S)) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (length (selected S)) := Prf.hyp0
  have hcan : Δ ⊢[PRAAx] canonicalCoefficients S := by simpa only [Δ, S, Fm.shift, Syn.shift, subst_canonicalCoefficients] using (h.shift.wk (ψ := lt i (length (selected S))))
  simpa [Δ, S, i, selected, Syn.shift] using Prf.andI (entry_canonical _ _ (filtered_canonical mask S hcan) hi)
    (selected_inside S i hi)

theorem outward_radii (R : PTm n) : Γ ⊢[PRAAx] outsideRoots (outward R) := by
  refine .allI (.impI ?_)
  let S := Syn.shift R
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (outward S)) :: Γ.map Fm.shift
  let k := sel (complement mask) i (length S) S
  let u := entry S k
  have hi : Δ ⊢[PRAAx] lt i (length (outward S)) := Prf.hyp0
  have hn := (sel_spec (complement mask)
    (lt_congr (.eqRefl _) (filtered_length (complement mask) S) hi)).andE₂.andE₁
  rw [complement_entry, mask_entry] at hn
  have hz : Δ ⊢[PRAAx] insideBit u ≐ zero := by
    refine .orE (LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases insideTest ![u]) Prf.hyp0 ?_
    have hne : (insideBit u ≐ one) :: Δ ⊢[PRAAx] neg (insideBit u ≐ zero) := by
      exact .impI (succ_ne_zero' _ ((Prf.hyp1 (φ := insideBit u ≐ one)).eqSymm.eqTrans Prf.hyp0))
    exact .botE _ (hn.wk.impE (eqb_of_ne hne))
  have cut := outside_of_not_inside u ((inside_bit_zero u).iffMp hz)
  have eq := filtered_entry (complement mask) S i hi
  have cut' : Δ ⊢[PRAAx] outsideCut (entry (outward S) i) := by
    have h := Prf.eqSubst (outsideCut (var 0) : Fm PTm 1) ![u] ![entry (outward S) i]
      (fun j => by fin_cases j; exact eq.eqSymm) (by simpa [outsideCut] using cut)
    simpa [outsideCut] using h
  simpa [Δ, S, i, Syn.shift] using cut'

private theorem selected_linear (K : PTm 2) (R z : PTm n) :
    Γ ⊢[PRAAx] selectedPrefix K linearBody (length R) R (pairT R z) (length R) ≐
      linearProduct (filtered K R) (length (filtered K R)) z := by
  let U := filtered K R
  have rows : Γ ⊢[PRAAx] termsEqual (selectedBody K linearBody) linearBody
      (length U) (filteredData (length R) R (pairT R z)) (pairT U z) := by
    refine .allI (.impI ?_)
    let S := Syn.shift R
    let j : PTm (n+1) := var 0
    let y := Syn.shift z
    let Δ := lt j (length (filtered K S)) :: Γ.map Fm.shift
    have hj : Δ ⊢[PRAAx] lt j (length (filtered K S)) := Prf.hyp0
    have eq := (selected_body_at (Γ := Δ) K linearBody (length S) S (pairT S y) j).eqTrans
      (linear_at S y (sel K j (length S) S))
    simpa [Δ, S, j, y, U, Syn.shift] using eq.eqTrans
      ((linear_at (filtered K S) y j).eqTrans
        (qsub_congr (.eqRefl _) (filtered_entry K S j hj))).eqSymm
  exact (product_index_congr _ (filtered_length K R).eqSymm (.eqRefl _)).eqTrans
    (product_congr_bounded _ _ _ _ _ rows)

theorem linear_partition (R z : PTm n) :
    Γ ⊢[PRAAx] linearProduct R (length R) z ≐
      qmul (linearProduct (selected R) (length (selected R)) z)
        (linearProduct (outward R) (length (outward R)) z) := by
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (length R)) ⟶
      canonical (inst2 linearBody (var 0) (Syn.shift (pairT R z)))) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift (length R)) :: Γ.map Fm.shift
    simpa [Δ, Syn.shift] using canonical_congr (linear_at (Γ := Δ) (Syn.shift R) (Syn.shift z) (var 0))
      (qsub_canonical _ _)
  exact (partition_product mask linearBody (length R) R (pairT R z) rows).eqTrans
    (qmul_congr (selected_linear mask R z) (selected_linear (complement mask) R z))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskNormalizedRootPartition
