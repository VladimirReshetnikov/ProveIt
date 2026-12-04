import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDiskRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinDiskCount
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalWideChart

/-! The original disk radius and rational membership test at a bin center. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinMask

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open ComplexLogarithmRemainder (normSq subst_normSq)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents subst_rawDen subst_rawGaussian)
open GaussianRationalMetric (qsub bounded_iff bounded subst_qsub)
open GaussianRationalReciprocal (bounded_product)
open GaussianRationalTravelScaling (inverse)
open RetainedHorizontalCostDiskMask (radiusNumerator radiusDenominator subst_radiusNumerator subst_radiusDenominator)
open RetainedHorizontalDiskRadius (radius_upper)
open RetainedHorizontalWideChart (binCenter subst_binCenter)
open RetainedLeftBinDiskCount (normalizedRoot binaryMask subst_binaryMask selectedRadius)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Compare the squared distance to the same candidate radius used on the
horizontal disks, with both positive denominators cleared. -/
def diskBit (R c a r : PTm n) : PTm n :=
  let z := qsub c r
  let A := radiusNumerator R a
  let B := radiusDenominator R
  let D := rawDen z
  ltBit (B*B*normSq (rawGaussian z)) (A*A*(D*D))

ipra_subst diskBit [subst_ltBit, subst_qsub, subst_normSq, subst_rawGaussian, subst_rawDen,
  subst_radiusNumerator, subst_radiusDenominator]

def data (R c a : PTm n) : PTm n := pairT (pairT c R) a

ipra_subst data

def mask : PTm 2 :=
  let P := fstT (var 1)
  let R := sndT P
  diskBit R (fstT P) (sndT (var 1)) (entry R (var 0))

theorem mask_at (R c a i : PTm n) :
    Γ ⊢[PRAAx] inst2 mask i (data R c a) ≐ diskBit R c a (entry R i) := by
  simp only [mask,inst2,subst_diskBit,subst_fstT,subst_sndT,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) (pairT c R) a
  ipra_congr (diskBit (var 0) (var 1) (var 2) (entry (var 0) (var 3)) : PTm 4)
    with [p.sndE,p.fstE,snd_pair _ _,.eqRefl i] using [data,subst_diskBit,subst_entry]

private theorem root_radius (R c a r : PTm n) (ha : Γ ⊢[PRAAx] le a (length R))
    (h : Γ ⊢[PRAAx] diskBit R c a r ≐ one) :
    Γ ⊢[PRAAx] bounded (normalizedRoot c r) (num 44) (num 45) := by
  let z := qsub c r
  let A := radiusNumerator R a
  let B := radiusDenominator R
  have pos : Γ ⊢[PRAAx] le one B :=
    positive_product _ _ (Common.one_le_succ (num 319))
      (le_trans Common.one_le_two (le_add_left two (length R)))
  have raw := le_of_lt ((lt_bit_one_iff _ _).iffMp h)
  have bound := (bounded_iff z (rawGaussian z) (rawDen z) A B (raw_den_positive z) pos (raw_represents z)).iffMpr raw
  have d40 : Γ ⊢[PRAAx] le one (num 40) := Common.one_le_succ (num 39)
  have d63 : Γ ⊢[PRAAx] le one (num 63) := Common.one_le_succ (num 62)
  have d45 : Γ ⊢[PRAAx] le one (num 45) := Common.one_le_succ (num 44)
  have hrc := distance_symmetric c r (num 77) (num 40) d40
    (distance_radius_mono c r A B (num 77) (num 40) pos d40 (radius_upper R a ha) bound)
  have inv := GaussianDominantPairAlgebra.radius_bounded (Γ := Γ) (num 32) (num 63) d63
  have scaled := bounded_product (inverse (num 63) (num 32)) (qsub r c) _ _ _ _ d63 d40 inv hrc
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ d63 d40) d45
    (le_congr (.eqRefl _) (by ipra_ring) (le_refl _)) scaled

/-- Every live original occurrence has a binary disk membership bit. -/
theorem binary_mask (R c a : PTm n) : Γ ⊢[PRAAx] binaryMask mask R (data R c a) := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  have e := mask_at (Γ := Δ) (s R) (s c) (s a) i
  have bit : Δ ⊢[PRAAx] diskBit (s R) (s c) (s a) (entry (s R) i) ≐ zero ⋎
      diskBit (s R) (s c) (s a) (entry (s R) i) ≐ one := lt_bit_cases _ _
  have out : Δ ⊢[PRAAx] inst2 mask i (data (s R) (s c) (s a)) ≐ zero ⋎
      inst2 mask i (data (s R) (s c) (s a)) ≐ one :=
    .orE bit (.orI₁ (e.wk.eqTrans Prf.hyp0)) (.orI₂ (e.wk.eqTrans Prf.hyp0))
  simpa only [Δ,s,i,Syn.shift,subst_data] using out

/-- Every selected original occurrence lies within `44/45` in the
normalized bin coordinate. -/
theorem selected_radius (R c a : PTm n) (ha : Γ ⊢[PRAAx] le a (length R)) :
    Γ ⊢[PRAAx] selectedRadius mask R (data R c a) c := by
  refine .allI (.impI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := (inst2 mask i (s (data R c a)) ≐ one) :: lt i (length (s R)) :: Γ.map Fm.shift
  have a' : Δ ⊢[PRAAx] le (s a) (length (s R)) := by
    simpa only [Δ,s,Syn.shift,subst_length] using (Order.shift_le ha).wk.wk
  have hit : Δ ⊢[PRAAx] inst2 mask i (data (s R) (s c) (s a)) ≐ one := by
    simpa only [Δ,s,Syn.shift,subst_data] using (Prf.hyp0 : Δ ⊢[PRAAx] inst2 mask i (s (data R c a)) ≐ one)
  exact root_radius (s R) (s c) (s a) (entry (s R) i) a'
    ((mask_at (s R) (s c) (s a) i).eqSymm.eqTrans hit)

private def dataBody (top : Bool) : PTm 2 :=
  let X := var 1
  let j := var 0
  let P := sndT X
  data (fstT P) (binCenter (fstT X) j top) (entry (sndT P) j)

/-- Read each radius choice against the same returned roots and the
matching signed bin center. -/
def dataTable (J R A : PTm n) (top : Bool) : PTm n :=
  sequence (dataBody top) (succ J) (pairT J (pairT R A))

ipra_subst dataTable [subst_sequence]

theorem data_at (J R A j : PTm n) (top : Bool) (hj : Γ ⊢[PRAAx] lt j (succ J)) :
    Γ ⊢[PRAAx] entry (dataTable J R A top) j ≐ data R (binCenter J j top) (entry A j) := by
  refine (sequence_decode (dataBody top) hj).eqTrans ?_
  simp only [dataBody,inst2,subst_data,subst_binCenter,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have p := snd_pair (Γ := Γ) J (pairT R A)
  ipra_congr (data (var 0) (binCenter (var 1) (var 3) top) (entry (var 2) (var 3)) : PTm 4)
    with [p.fstE,fst_pair J (pairT R A),p.sndE,.eqRefl j]
    using [subst_data,subst_binCenter,subst_entry]

/-- Transport the checked binary mask through an exact parameter read. -/
theorem binary_mask_congr (mask : PTm 2) (R : PTm n) {p p' : PTm n}
    (he : Γ ⊢[PRAAx] p ≐ p') (h : Γ ⊢[PRAAx] binaryMask mask R p) : Γ ⊢[PRAAx] binaryMask mask R p' := by
  have result := Prf.eqSubst (Ax := PRAAx) (Γ := Γ) (binaryMask mask (var 0) (var 1) : Fm PTm 2)
    ![R,p] ![R,p'] (fun i => by fin_cases i; exact .eqRefl R; exact he) (by simpa only
      [subst_binaryMask,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using h)
  simpa only [subst_binaryMask,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using result

/-- Every live bin parameter read from the actual computed table gives a
binary mask for the original occurrence list. -/
theorem table_binary_at (J R A j : PTm n) (top : Bool) (hj : Γ ⊢[PRAAx] lt j (succ J)) :
    Γ ⊢[PRAAx] binaryMask mask R (entry (dataTable J R A top) j) :=
  binary_mask_congr mask R (data_at J R A j top hj).eqSymm
    (binary_mask R (binCenter J j top) (entry A j))

def radiusTableInRange (J R A : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift J)) ⟶ le (entry (Syn.shift A) (var 0)) (length (Syn.shift R)))

theorem radius_table_at (J R A j : PTm n) (h : Γ ⊢[PRAAx] radiusTableInRange J R A)
    (hj : Γ ⊢[PRAAx] lt j (succ J)) : Γ ⊢[PRAAx] le (entry A j) (length R) := by
  have rule : Γ ⊢[PRAAx] lt j (succ J) ⟶ le (entry A j) (length R) := by
    simpa only [radiusTableInRange,Fm.subst_imp,subst_lt,subst_le,subst_entry,subst_length,
      PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE j
  exact rule.impE hj

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinMask
