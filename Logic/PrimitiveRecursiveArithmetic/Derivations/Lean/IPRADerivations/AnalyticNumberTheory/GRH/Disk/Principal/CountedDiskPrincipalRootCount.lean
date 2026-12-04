import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSplitCenter

/-! The exact principal returned chart gives the original counted
root budget with the original remainder cap. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalRootCount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskBlaschkeCount (rootRadii count_of_center_with_reserve)
open CountedDiskBlaschkeFactorization (linearProduct)
open CountedDiskBlaschkeRemainderPolynomial (remainderBuffer remainder_factorization)
open CountedDiskPrincipalSplitCenter (reference_center_lower report_split_success)
open CountedDiskPrincipalSplitChart (reference reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskRationalBlaschkeProduct (rootGuard)
open CountedGridResolutionTerm (majorantT resolutionT)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate qmul qzero positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open GaussianRootSchedule (binary_length_correct)
open OneSidedReportScaleTerms (reportJT reportHT reportLT)
open PrincipalRightGridFormula (denominatorT firstT)
open PrincipalTaylorActiveAgreement (sample)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open PrincipalTaylorPrescribedBudget (majorantBits)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem report_height_lower (q y : PTm n) :
    Γ ⊢[PRAAx] le (unit (num 14)) (reportJT q y) := by
  let R := reportHT y
  let a : PTm n := pw (num 10) (num 6)
  let b := pw (q+num 20) two
  let c := pw (y+R+one) (num 3)
  have qpos : Γ ⊢[PRAAx] le one (q+num 20) := le_trans (Common.one_le_succ (num 19)) (le_add_left _ _)
  have ypos : Γ ⊢[PRAAx] le one (y+R+one) := le_add_left _ _
  have hb : Γ ⊢[PRAAx] le one b := pw_one_le qpos _
  have hc : Γ ⊢[PRAAx] le one c := pw_one_le ypos _
  have small : Γ ⊢[PRAAx] le (unit (num 14)) a :=
    le_congr (pw_numeral 2 14).eqSymm (pw_numeral 10 6).eqSymm
      (le_of_eq_add (d := num 983616) (by ipra_ring))
  have ab : Γ ⊢[PRAAx] le a (a*b) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left a hb)
  have abc : Γ ⊢[PRAAx] le (a*b) (a*b*c) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (a*b) hc)
  exact le_trans small (le_trans ab (le_trans abc (le_add_left (a*b*c) (R+num 10))))

/-- The literal report height alone pays the reserve needed by the
center-based count, for every modulus and cutoff. -/
theorem report_majorant_bits (q y : PTm n) :
    Γ ⊢[PRAAx] le (num 36) (majorantBits q (reportJT q y)) := by
  let J := reportJT q y
  let H := J+num 8
  let V := H+num 8
  let M := two*majorantT q H
  have hV : Γ ⊢[PRAAx] le (unit (num 14)) V :=
    le_trans (report_height_lower q y) (le_trans (le_add_right J (num 8)) (le_add_right H (num 8)))
  have mag : Γ ⊢[PRAAx] le (unit (num 8)) (num 512*succ q) :=
    le_trans (le_congr (pw_numeral 2 8).eqSymm (.eqRefl _) (le_of_eq_add (d := num 256) (by ipra_ring)))
      (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 512) (Common.one_le_succ q)))
  have exp : Γ ⊢[PRAAx] unit (num 36) ≐ unit (num 8)*pw (unit (num 14)) two :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] num 36 ≐ num 8+num 14*two) (.eqRefl two)).eqTrans
      ((pw_add two (num 8) (num 14*two)).eqTrans (congrMul (.eqRefl _) (pw_pow two (num 14) two).eqSymm))
  have prod : Γ ⊢[PRAAx] le (unit (num 36)) M :=
    le_congr exp.eqSymm (by unfold M majorantT V; ipra_ring)
      (le_mul_mono mag (pw_le_pw two hV))
  exact Geometry.HypercubeSplit.exp_le_of_pw_le (le_trans prod (binary_length_correct M).andE₁)

/-- The actual counted reference pays the eleven-root bound from the
exact selected factorization and the original remainder cap at the
center. There is no separate reference lower-margin input. -/
theorem reference_root_count (q N y j C R d n₀ M : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    let P := reference q J (reportSplitStage q J L) (vertexCenter J S H j)
    let β := majorantBits q J
    (Γ ⊢[PRAAx] le j (two*H*S)) →
    (Γ ⊢[PRAAx] length C ≐ succ d) →
    (Γ ⊢[PRAAx] rootRadii R n₀) →
    (Γ ⊢[PRAAx] evaluate P qzero ≐ qmul (evaluate C qzero) (linearProduct R n₀ qzero)) →
    (Γ ⊢[PRAAx] bounded (evaluate (remainderBuffer C R d n₀) qzero) M one) →
    (Γ ⊢[PRAAx] le (two*M) (unit β)) →
    (Γ ⊢[PRAAx] le n₀ (num 11*β)) := by
  intro J L H D S P β hj hC hroots hsource hrem hbudget
  let f := evaluate P qzero
  let g := evaluate (remainderBuffer C R d n₀) qzero
  have atCenter := reference_center_lower q J L j hq (report_length_paid N hN) hj
  have hzero : Γ ⊢[PRAAx] bounded qzero one one := GaussianMonicResidualRadius.zero_bounded _ _ (le_refl _)
  have read := remainder_factorization C R d n₀ f qzero hC hzero hroots hsource
  exact count_of_center_with_reserve R n₀ f g M β hroots read atCenter hrem hbudget (report_majorant_bits q y)

/-- The center budget discharges the counted-root input for the
original left raw margin at each report vertex. -/
theorem report_raw_margin (q N y i j C R d n₀ M : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    let P := reference q J (reportSplitStage q J L) (vertexCenter J S H j)
    let β := majorantBits q J
    let w := vertexQuery S i
    let G := remainderBuffer C R d n₀
    (Γ ⊢[PRAAx] le (firstT q L H D) i) →
    (Γ ⊢[PRAAx] le i (two*S)) →
    (Γ ⊢[PRAAx] le j (two*H*S)) →
    (Γ ⊢[PRAAx] length C ≐ succ d) →
    (Γ ⊢[PRAAx] rootRadii R n₀) →
    (Γ ⊢[PRAAx] rootGuard R n₀ w (unit (separationPrecision L))) →
    (Γ ⊢[PRAAx] evaluate P qzero ≐ qmul (evaluate C qzero) (linearProduct R n₀ qzero)) →
    (Γ ⊢[PRAAx] evaluate P w ≐ qmul (evaluate C w) (linearProduct R n₀ w)) →
    (Γ ⊢[PRAAx] bounded (evaluate G qzero) M one) →
    (Γ ⊢[PRAAx] le (two*M) (unit β)) →
    (Γ ⊢[PRAAx] lower (evaluate G w) one (unit (num 13*β))) →
    let z := centeredVertex J S H i j
    Γ ⊢[PRAAx] lower (sample q J L i S j (S*H) S z) (num 23) (num 16*D) := by
  intro J L H D S P β w G hl hr hj hC hroots hsep hsource hvertex hcap hbudget hrem z
  have hL := report_length_paid N hN
  have count := reference_root_count q N y j C R d n₀ M hq hN hj hC hroots hsource hcap hbudget
  exact CountedDiskPrincipalSplitChart.raw_margin q J L i j C R d n₀ hq hL (report_split_success q J L hq hL)
    hl hr hj ⟨hC,hroots,hsep,count,hrem,hvertex⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalRootCount
