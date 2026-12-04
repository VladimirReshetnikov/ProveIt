import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.RetainedDiskCountCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDiskCenterCount
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReflectedCenter
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFilteredProduct

/-! # Count the exact returned occurrences of a signed left bin -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinDiskCount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_spec)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (subst_sel)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Common (congrSg)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open GaussianRationalBlockSums (filteredData subst_filteredData selectedBody selected_body_at)
open GaussianRationalHorner (canonical qmul qzero evaluate qmul_canonical canonical_congr)
open GaussianRationalMetric (bounded qsub subst_qsub)
open GaussianRationalTravelScaling (inverse subst_inverse)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalLowerBounds (lower)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalFiniteProduct (qprod subst_qprod)
open CountedDiskBlaschkeFactorization (linearProduct)
open CountedDiskBlaschkeRemainderPolynomial (remainderBuffer)
open CountedDiskCauchyUnitCircle (unitCircleCap)
open RetainedHorizontalReflectedCenter
  (canonicalRoots sourceFactorization remainder_center_cap remainder_center_value)
open RetainedHorizontalDiskCenterCount (center_product_bound_at_radius count_power_of_center_at_radius)
open RetainedHorizontalReportCharge (chargeArgument denominator upperNumerator)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal fold used by the weighted left mark. -/
def binCount (mask : PTm 2) (R p : PTm n) : PTm n := ap2 (sumF mask) (length R) p

ipra_subst binCount [subst_ap2, subst_length]

private theorem subst_under {m : ℕ} (σ : Fin n → PTm m) (t : PTm n) :
    Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t) := by
  rw [Syn.subst_shift, Syn.shift_subst]
  simp

def binaryMask (mask : PTm 2) (R p : PTm n) : Fm PTm n :=
  let i : PTm (n+1) := var 0
  .all (lt i (length (Syn.shift R)) ⟶
    (inst2 mask i (Syn.shift p) ≐ zero ⋎ inst2 mask i (Syn.shift p) ≐ one))

ipra_subst binaryMask [subst_under,subst_length,subst_inst2,one]

/-- The original (63/32) chart coordinate for one returned root. -/
def normalizedRoot (center r : PTm n) : PTm n :=
  qmul (inverse (num 63) (num 32)) (qsub r center)

ipra_subst normalizedRoot [subst_inverse, subst_qsub, PTm.subst_num]

def factorData (R center z : PTm n) : PTm n := pairT (pairT center R) z

ipra_subst factorData

def factorBody : PTm 2 :=
  let data := fstT (var 1)
  qsub (sndT (var 1)) (normalizedRoot (fstT data) (entry (sndT data) (var 0)))

theorem factor_body_at (R center z i : PTm n) :
    Γ ⊢[PRAAx] inst2 factorBody i (factorData R center z) ≐ qsub z (normalizedRoot center (entry R i)) := by
  simp only [factorBody,inst2,subst_qsub,subst_normalizedRoot,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) (pairT center R) z
  apply qsub_congr (snd_pair _ _)
  ipra_congr (normalizedRoot (var 0) (var 1) : PTm 2)
    with [p.fstE,entry_congr p.sndE (.eqRefl i)] using [factorData,subst_normalizedRoot]

/-- The full returned factor product on the original normalized disk. -/
def fullLinearProduct (R center z : PTm n) : PTm n := qprod factorBody (length R) (factorData R center z)

ipra_subst fullLinearProduct [subst_qprod,subst_length,subst_factorData]

/-- The radius restriction only concerns roots selected by this bin mask. -/
def selectedRadius (mask : PTm 2) (R p center : PTm n) : Fm PTm n :=
  let i : PTm (n+1) := var 0
  .all (lt i (length (Syn.shift R)) ⟶ (inst2 mask i (Syn.shift p) ≐ one ⟶
    bounded (normalizedRoot (Syn.shift center) (entry (Syn.shift R) i)) (num 44) (num 45)))

ipra_subst selectedRadius [subst_under,subst_length,subst_inst2,subst_normalizedRoot,subst_entry,
  GaussianRationalMetric.subst_bounded,PTm.subst_num,one]

/-- A rational radius bound for the occurrences selected by the literal mask. -/
def selectedRadiusAt (mask : PTm 2) (R p center A B : PTm n) : Fm PTm n :=
  let i : PTm (n+1) := var 0
  .all (lt i (length (Syn.shift R)) ⟶ (inst2 mask i (Syn.shift p) ≐ one ⟶
    bounded (normalizedRoot (Syn.shift center) (entry (Syn.shift R) i)) (Syn.shift A) (Syn.shift B)))

ipra_subst selectedRadiusAt [subst_under,subst_length,subst_inst2,subst_normalizedRoot,subst_entry,
  GaussianRationalMetric.subst_bounded,one]

private theorem binary_at (mask : PTm 2) (R p i : PTm n)
    (binary : Γ ⊢[PRAAx] binaryMask mask R p) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] inst2 mask i p ≐ zero ⋎ inst2 mask i p ≐ one := by
  have h : Γ ⊢[PRAAx] lt i (length R) ⟶
      (inst2 mask i p ≐ zero ⋎ inst2 mask i p ≐ one) := by
    simpa only [binaryMask,Fm.subst_imp,Fm.subst_or,Fm.subst_eq,subst_lt,subst_length,subst_inst2,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,PTm.subst_zero,PTm.subst_succ,one]
      using binary.allE i
  exact h.impE hi

theorem rank_eq_bin_count (mask : PTm 2) (R p : PTm n)
    (binary : Γ ⊢[PRAAx] binaryMask mask R p) :
    Γ ⊢[PRAAx] rank mask (length R) p ≐ binCount mask R p := by
  refine sum_congr_bounded (sgB mask) mask _ _ _ (.allI (.impI ?_))
  rw [inst2_sgB]
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift (length R)) :: Γ.map Fm.shift
  let bit := inst2 mask i (Syn.shift p)
  have cases : Δ ⊢[PRAAx] bit ≐ zero ⋎ bit ≐ one := by
    simpa only [Δ,i,bit,Syn.shift,subst_length] using
      binary.allOpen.wk.impE (by simpa only [Syn.shift,subst_length] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift (length R))))
  refine .orE cases ?_ ?_
  · exact (congrSg Prf.hyp0).eqTrans (sg_zero.eqTrans Prf.hyp0.eqSymm)
  · exact (congrSg Prf.hyp0).eqTrans ((sg_succ zero).eqTrans Prf.hyp0.eqSymm)

def rootBody : PTm 2 := normalizedRoot (fstT (var 1)) (entry (sndT (var 1)) (var 0))

theorem root_body_at (R center i : PTm n) :
    Γ ⊢[PRAAx] inst2 rootBody i (pairT center R) ≐ normalizedRoot center (entry R i) := by
  simp only [rootBody,inst2,subst_normalizedRoot,subst_fstT,subst_sndT,subst_entry,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (normalizedRoot (var 0) (var 1) : PTm 2)
    with [fst_pair center R,entry_congr (snd_pair center R) (.eqRefl i)] using [subst_normalizedRoot]

/-- The mask compacts the original returned occurrences without dropping
repeated root coordinates. -/
def selectedRoots (mask : PTm 2) (R p center : PTm n) : PTm n :=
  sequence (selectedBody mask rootBody) (binCount mask R p) (filteredData (length R) p (pairT center R))

ipra_subst selectedRoots [LeanProofs.IPRA.Foundations.MasterCertificate.subst_sequence,
  subst_binCount, subst_filteredData, subst_length, subst_pairT]

theorem selected_entry (mask : PTm 2) (R p center k : PTm n)
    (hk : Γ ⊢[PRAAx] lt k (binCount mask R p)) :
    let i := sel mask k (length R) p
    Γ ⊢[PRAAx] entry (selectedRoots mask R p center) k ≐ normalizedRoot center (entry R i) := by
  intro i
  exact (sequence_decode (selectedBody mask rootBody) hk).eqTrans
    ((selected_body_at mask rootBody (length R) p (pairT center R) k).eqTrans (root_body_at R center i))

theorem selected_entry_kept (mask : PTm 2) (R p k : PTm n)
    (binary : Γ ⊢[PRAAx] binaryMask mask R p) (hk : Γ ⊢[PRAAx] lt k (binCount mask R p)) :
    let i := sel mask k (length R) p
    Γ ⊢[PRAAx] lt i (length R) ⋏ (inst2 mask i p ≐ one) := by
  intro i
  have spec := sel_spec mask (lt_congr (.eqRefl _) (rank_eq_bin_count mask R p binary).eqSymm hk)
  refine .andI spec.andE₁ (.orE (binary_at mask R p i binary spec.andE₁) ?_ Prf.hyp0)
  exact .botE _ (.impE spec.andE₂.andE₁.wk Prf.hyp0)

private theorem radius_at (mask : PTm 2) (R p center A B i : PTm n)
    (h : Γ ⊢[PRAAx] selectedRadiusAt mask R p center A B) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hit : Γ ⊢[PRAAx] inst2 mask i p ≐ one) :
    Γ ⊢[PRAAx] bounded (normalizedRoot center (entry R i)) A B := by
  have bound : Γ ⊢[PRAAx] lt i (length R) ⟶ (inst2 mask i p ≐ one ⟶
      bounded (normalizedRoot center (entry R i)) A B) := by
    simpa only [selectedRadiusAt,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_length,subst_inst2,
      GaussianRationalMetric.subst_bounded,subst_normalizedRoot,subst_entry,PTm.subst_num,one,
      PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE i
  exact (bound.impE hi).impE hit

private theorem selected_bounds (mask : PTm 2) (R p center A B : PTm n)
    (binary : Γ ⊢[PRAAx] binaryMask mask R p) (radius : Γ ⊢[PRAAx] selectedRadiusAt mask R p center A B) :
    let N := binCount mask R p
    let U := selectedRoots mask R p center
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (canonical (entry (Syn.shift U) (var 0)) ⋏ bounded (entry (Syn.shift U) (var 0)) (Syn.shift A) (Syn.shift B))) := by
  intro N U
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (s N) :: Γ.map Fm.shift
  have binary' : Δ ⊢[PRAAx] binaryMask mask (s R) (s p) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_binaryMask] using binary.shift.wk
  have radius' : Δ ⊢[PRAAx] selectedRadiusAt mask (s R) (s p) (s center) (s A) (s B) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_selectedRadiusAt] using radius.shift.wk
  have hi : Δ ⊢[PRAAx] lt i (binCount mask (s R) (s p)) := by
    simpa only [Δ,N,s,Syn.shift,subst_binCount] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s N))
  have eq := selected_entry mask (s R) (s p) (s center) i hi
  have hit := selected_entry_kept mask (s R) (s p) i binary' hi
  have b := radius_at mask (s R) (s p) (s center) (s A) (s B) _ radius' hit.andE₁ hit.andE₂
  have both := Prf.andI (canonical_congr eq (qmul_canonical _ _)) (bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) b)
  simpa only [Δ,U,s,Syn.shift,subst_selectedRoots] using both

/-- The reflected center and the literal selected product yield the count
comparison at the selected roots' actual rational radius. -/
theorem selected_chart_count_power (mask : PTm 2) (q j R p center P C d A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B)
    (binary : Γ ⊢[PRAAx] binaryMask mask R p) (radius : Γ ⊢[PRAAx] selectedRadiusAt mask R p center A B)
    (hlen : Γ ⊢[PRAAx] length C ≐ succ d)
    (hfactor : Γ ⊢[PRAAx] sourceFactorization P C (selectedRoots mask R p center) (binCount mask R p))
    (hcenter : Γ ⊢[PRAAx] evaluate P qzero ≐ qmul (evaluate C qzero)
      (linearProduct (selectedRoots mask R p center) (binCount mask R p) qzero))
    (hcap : Γ ⊢[PRAAx] unitCircleCap P (num 200*q*(j+num 8)*(j+num 8)))
    (hlower : Γ ⊢[PRAAx] lower (evaluate P qzero) one (num 8)) :
    Γ ⊢[PRAAx] le (pw B (binCount mask R p)) (chargeArgument q j*pw A (binCount mask R p)) := by
  let N := binCount mask R p
  let U := selectedRoots mask R p center
  let M := num 200*q*(j+num 8)*(j+num 8)
  let G := evaluate (remainderBuffer C U d N) qzero
  have b := selected_bounds mask R p center A B binary radius
  have hroots : Γ ⊢[PRAAx] canonicalRoots U N := .allI (.impI (b.allOpen.wk.impE Prf.hyp0).andE₁)
  have e := remainder_center_value C U d N hlen
  have c : Γ ⊢[PRAAx] bounded G M one := remainder_center_cap P C U d N M hlen hroots hfactor hcap
  have power := count_power_of_center_at_radius U N (evaluate P qzero) G M A B hB
    (hcenter.eqTrans (qmul_congr e.eqSymm (.eqRefl _))) hlower c (center_product_bound_at_radius U N A B hB b)
  exact le_congr (.eqRefl _) (by dsimp only [M,chargeArgument]; ipra_ring) power

/-- The exact masked disk count of one signed bin is paid by that bin's
original denominator and upper charge numerator. The chart factorization
uses the compact list computed from the same mask as the count. -/
theorem native_count_of_selected_chart (mask : PTm 2) (q j R p center P C d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (binary : Γ ⊢[PRAAx] binaryMask mask R p) (radius : Γ ⊢[PRAAx] selectedRadius mask R p center)
    (hlen : Γ ⊢[PRAAx] length C ≐ succ d)
    (hfactor : Γ ⊢[PRAAx] sourceFactorization P C (selectedRoots mask R p center) (binCount mask R p))
    (hcenter : Γ ⊢[PRAAx] evaluate P qzero ≐ qmul (evaluate C qzero)
      (linearProduct (selectedRoots mask R p center) (binCount mask R p) qzero))
    (hcap : Γ ⊢[PRAAx] unitCircleCap P (num 200*q*(j+num 8)*(j+num 8)))
    (hlower : Γ ⊢[PRAAx] lower (evaluate P qzero) one (num 8)) :
    Γ ⊢[PRAAx] le (denominator q j (num 16)*binCount mask R p) (num 45*upperNumerator q j (num 16)) := by
  have tight : Γ ⊢[PRAAx] selectedRadiusAt mask R p center (num 44) (num 45) := by
    simpa only [selectedRadiusAt,selectedRadius,Syn.shift,PTm.subst_num] using radius
  exact RetainedDiskCountCharge.disk_count_le_upper_charge q j _ hq
    (selected_chart_count_power mask q j R p center P C d (num 44) (num 45)
      (Common.one_le_succ (num 44)) binary tight hlen hfactor hcenter hcap hlower)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinDiskCount
