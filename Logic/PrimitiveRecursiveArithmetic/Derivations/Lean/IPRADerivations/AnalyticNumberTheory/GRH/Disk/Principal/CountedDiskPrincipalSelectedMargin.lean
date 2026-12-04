import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalRootCount
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSelectedFactors

/-! The counted report receives the actual selected root packet and
outward polynomial computed from the original principal split. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalSelectedMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskBlaschkeRemainderPolynomial (remainderBuffer)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSelectedFactors
  (selectedRoots outwardRoots outsidePolynomial outside_length selected_root_radii selected_factorization)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRationalBlaschkeProduct (rootGuard)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRightGridFormula (denominatorT firstT)
open PrincipalTaylorActiveAgreement (sample)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open PrincipalTaylorPrescribedBudget (majorantBits)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original report's raw margin with the actual selected roots,
leaving only the separation and quantitative remainder bounds. -/
theorem report_raw_margin (q N y i j M : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    let t := reportSplitStage q J L
    let c := vertexCenter J S H j
    let w := vertexQuery S i
    let β := majorantBits q J
    let R := selectedRoots q J t c
    let U := outwardRoots q J t c
    let C := outsidePolynomial q J t c
    let G := remainderBuffer C R (length U) (length R)
    (Γ ⊢[PRAAx] le (firstT q L H D) i) →
    (Γ ⊢[PRAAx] le i (two*S)) →
    (Γ ⊢[PRAAx] le j (two*H*S)) →
    (Γ ⊢[PRAAx] rootGuard R (length R) w (unit (separationPrecision L))) →
    (Γ ⊢[PRAAx] bounded (evaluate G qzero) M one) →
    (Γ ⊢[PRAAx] le (two*M) (unit β)) →
    (Γ ⊢[PRAAx] lower (evaluate G w) one (unit (num 13*β))) →
    let z := centeredVertex J S H i j
    Γ ⊢[PRAAx] lower (sample q J L i S j (S*H) S z) (num 23) (num 16*D) := by
  intro J L H D S t c w β R U C G hl hr hj hsep hcap hbudget hrem z
  have hs := report_split_success q J L hq (report_length_paid N hN)
  exact CountedDiskPrincipalRootCount.report_raw_margin q N y i j C R (length U) (length R) M hq hN
    hl hr hj (outside_length q J t c) (selected_root_radii q J t c) hsep
    (selected_factorization q J t c qzero hs) (selected_factorization q J t c w hs)
    hcap hbudget hrem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalSelectedMargin
