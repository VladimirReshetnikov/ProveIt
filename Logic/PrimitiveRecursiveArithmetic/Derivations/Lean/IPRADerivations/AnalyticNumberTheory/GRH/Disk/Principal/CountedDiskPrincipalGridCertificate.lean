import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalClearanceGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalAcceptance

/-! One finite signed-rational certificate bit supplies the original
principal report's active left-vertex clearance. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalGridCertificate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit)
open CountedDiskPrincipalAcceptance (leftRootClearance report_accepts_of_root_clearance)
open CountedDiskPrincipalClearanceGrid (reportCertificateBit report_guard_from_bit)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit_positive)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRightGridFormula (denominatorT firstT denominator_positive subst_denominatorT)
open PrincipalTaylorPrescribedAcceptance (subst_resolutionT)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RightGridAcceptance (gridSyntax verify_grid_syntax)
open RightGridVertexMargin (liftGrid activeVertexContext)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leftVertexSyntax (q J L : PTm n) : BFm (n+2) :=
  let q' := liftGrid q
  let J' := liftGrid J
  let L' := liftGrid L
  let H' := J'+num 8
  let D' := resolutionT q' L' H'
  let S := denominatorT q' L' H' D'
  .imp (.lt (var 1) (two*S)) (.eq (reportCertificateBit q' J' L' S H' (var 1) (var 0)) one)

def leftCertificateBit (q N y : PTm n) : PTm n :=
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  let D := resolutionT q L H
  bit (gridSyntax q L H D (leftVertexSyntax q J L)) var

/-- The report-wide scan supplies the original proof-language root guard
through the finite signed rational source certificate at each left vertex. -/
theorem root_clearance_of_bit (q N y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hcert : Γ ⊢[PRAAx] leftCertificateBit q N y ≐ one) :
    leftRootClearance q N y Γ := by
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  let D := resolutionT q L H
  let S₀ := denominatorT q L H D
  let Δ := activeVertexContext q L H D Γ
  let q' := liftGrid q
  let J' := liftGrid J
  let L' := liftGrid L
  let H' := J'+num 8
  let D' := resolutionT q' L' H'
  let S := denominatorT q' L' H' D'
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let Hlt := lt i (two*S)
  let Δ' := Hlt :: Δ
  let P := reportCertificateBit q' J' L' S H' i j
  have col : Δ' ⊢[PRAAx] lt i (liftGrid (succ (num 4*S₀))) :=
    (hyp2 : Δ ⊢[PRAAx] lt i (liftGrid (succ (num 4*S₀)))).wk
  have row : Δ' ⊢[PRAAx] lt j (liftGrid (succ (two*H*S₀))) :=
    (Prf.hyp1 : Δ ⊢[PRAAx] lt j (liftGrid (succ (two*H*S₀)))).wk
  have active : Δ' ⊢[PRAAx] le (liftGrid (firstT q L H D)) i :=
    (Prf.hyp0 : Δ ⊢[PRAAx] le (liftGrid (firstT q L H D)) i).wk
  have isLeft : Δ' ⊢[PRAAx] Hlt := Prf.hyp0
  have all := (verify_grid_syntax (Γ := Γ) q L H D (leftVertexSyntax q J L)).iffMp hcert
  have here : Δ' ⊢[PRAAx]
      lt i (liftGrid (succ (num 4*S₀))) ⟶ lt j (liftGrid (succ (two*H*S₀))) ⟶
        le (liftGrid (firstT q L H D)) i ⟶ Hlt ⟶ P ≐ one :=
    all.allOpen.allOpen.wk.wk.wk.wk
  have paid := (((here.impE col).impE row).impE active).impE isLeft
  have qpos : Δ' ⊢[PRAAx] le one q' := (Order.shift_one_le (Order.shift_one_le hq)).wk.wk.wk.wk
  have bigL := report_length_paid N hN
  have Lbig : Δ' ⊢[PRAAx] le (num 8) L' := by
    simpa only [Δ',Δ,L',liftGrid,activeVertexContext,Fm.shift,Syn.shift,subst_le,PTm.subst_num]
      using bigL.shift.shift.wk.wk.wk.wk
  have height : liftGrid H = H' := by simp only [liftGrid,H,H',J',Syn.shift,PTm.subst_add,PTm.subst_num]
  have res : liftGrid D = D' := by
    simp only [liftGrid,D,H,H',D',q',J',L',Syn.shift,subst_resolutionT,PTm.subst_add,PTm.subst_num]
  have den : liftGrid S₀ = S := by
    simp only [liftGrid,S₀,S,q',L',Syn.shift,subst_denominatorT]
    exact congrArg₂ (denominatorT q' L') height res
  have he : liftGrid (succ (two*H*S₀)) = succ (two*H'*S) := by
    simp only [liftGrid,Syn.shift,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,PTm.subst_mul,two]
    change succ (two*liftGrid H*liftGrid S₀) = _
    rw [height,den]
  have jtop := le_congr (.eqRefl _) (mul_assoc two H' S) (Order.le_of_lt_succ (he ▸ row))
  have hS := denominator_positive q' L' H' D' qpos
    (le_trans (Common.one_le_succ (num 7)) Lbig) (unit_positive _)
  exact report_guard_from_bit q' J' L' S H' i j hS (le_refl _) jtop
    (report_split_success q' J' L' qpos Lbig) paid

/-- Acceptance of the original finite principal scorer from the one
explicit report-wide certificate bit. -/
theorem report_accepts_of_certificate (q N y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hcert : Γ ⊢[PRAAx] leftCertificateBit q N y ≐ one) :
    Γ ⊢[PRAAx] ReportGridAcceptance.principalAt q N y ≐ one :=
  report_accepts_of_root_clearance q N y hq hN hy (root_clearance_of_bit q N y hq hN hcert)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalGridCertificate
