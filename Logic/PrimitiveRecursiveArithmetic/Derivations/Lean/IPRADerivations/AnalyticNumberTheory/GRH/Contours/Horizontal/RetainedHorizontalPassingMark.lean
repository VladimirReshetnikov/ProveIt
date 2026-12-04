import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalExactChargeBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourClearanceReading

/-! # A passing mark at the original horizontal division count -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalPassingMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RetainedHorizontalExactChargeBudget (budget)
open RetainedHorizontalReportCharge (denominator lowerNumerator upperNumerator charge_enclosure)
open RetainedHorizontalCostFold (picked picked_eq_original diskCount sideTotal read_disk_count read_side_total)
open RetainedHorizontalCostBudget (cost_budget_iff)
open RetainedHorizontalCostQuadrature (report_side_cost_error)
open RetainedHorizontalCostSample (roundedNumerator reportPoint)
open RetainedHorizontalCostDiskMask (physicalCenter)
open RetainedSelectedMeshSchedule (safetyDenominator reportHeightDivisions read_report_divisions)
open RetainedRectangleRootSelection (physicalRoot)
open RetainedHorizontalContourClearance (heightGuard)
open RetainedHorizontalContourClearanceReading (report_both_height_guards)
open OneSidedHorizontalMesh (height horizontalDivisions select_horizontal_height_with_slack height_eq_nat_ratio)
open OneSidedHorizontalMean (horizontalCost)
open OneSidedHorizontalContour (reportCharge_ge_one)
open OneSidedLeftMesh (safetyRadius safetyRadius_pos)
open OneSidedSplitPolynomial (splitPolynomial contour_root_caps)
open OneSidedRadiusChoice (radiusChoice radius_between exists_radius)
open StandardArithmetic (eval_mul eval_succ eval_two eval_add)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardGaussian (readGaussian)
open GaussianRationalMetric (qsub)
open scoped BigOperators

variable {n : ℕ}

def valueRounding (R : PTm n) : PTm n := succ (length R)

def quadratureCount (R : PTm n) : PTm n := valueRounding R*safetyDenominator R*safetyDenominator R

/-- The actual comparison at the computed cost precisions. The horizontal
mark still denotes a point of the report's prescribed division count. -/
def accepts (q J R a c b : PTm n) : Fm PTm n :=
  budget q J R a c b (quadratureCount R) (valueRounding R) (num 16)

private theorem picked_subset (J R a : PTm n) (top : Bool) (e : Fin n → ℕ) :
    picked J R a top e ⊆ Finset.range (termValue (length R) e) := by
  rw [picked_eq_original]
  exact Finset.filter_subset _ _

private theorem accepts_of_slack (q J R a c b : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e)
    (hc : let n := termValue (length R) e
      let T := height (termValue J e) (horizontalDivisions n) (termValue b e)
      let α := fun j => physicalRoot (entry R (num j)) J e
      let d := Real.log (1600*(termValue q e : ℝ)*((termValue J e : ℝ)+8)^2)
      horizontalCost (picked J R a true e) α d (safetyRadius n) T +
        horizontalCost (picked J R c false e) α d (safetyRadius n) (-T) ≤ 6304*d) :
    naturalTerms.Holds (accepts q J R a c b) e := by
  let n0 := termValue (length R) e
  let Q := quadratureCount R
  let W := valueRounding R
  let P : PTm n := num 16
  let G := safetyDenominator R
  let B := denominator q J P
  let lo := lowerNumerator q J P
  let hi := upperNumerator q J P
  let α := fun j => physicalRoot (entry R (num j)) J e
  let d := Real.log (1600*(termValue q e : ℝ)*((termValue J e : ℝ)+8)^2)
  let η := safetyRadius n0
  let T := height (termValue J e) (horizontalDivisions n0) (termValue b e)
  let w : ℝ := termValue W e
  let g : ℝ := termValue G e
  let v : ℝ := termValue Q e
  let δ : ℝ := 7/(4*v)
  let points := fun mark top => picked J R mark top e
  let score := fun mark top => (termValue (sideTotal J R mark b Q W top) e : ℝ)
  let mplus : ℝ := (points a true).card
  let mminus : ℝ := (points c false).card
  have hd : 1 ≤ d := reportCharge_ge_one _ _ hq
  have wp : 0 < termValue W e := by
    simp only [W,valueRounding,eval_succ]
    omega
  have wp' : 0 < w := Nat.cast_pos.mpr wp
  have ηread : 1/g = η := (read_report_divisions R zero zero zero e).2.2
  have gp' : 0 < g := one_div_pos.mp (by rw [ηread]; exact safetyRadius_pos _)
  have gp : 0 < termValue G e := Nat.cast_pos.mp gp'
  have vp : 0 < termValue Q e := by
    simp only [Q,quadratureCount,eval_mul]
    exact Nat.mul_pos (Nat.mul_pos wp gp) gp
  have vp' : 0 < v := Nat.cast_pos.mpr vp
  have vc : v = w*g*g := by simp only [v,Q,quadratureCount,eval_mul,Nat.cast_mul,w,W,g,G]
  have mesh (m : ℝ) : v*(m/η^2)*δ^2 = (49/16)*(m/w) := by
    rw [← ηread]
    dsimp only [δ]
    rw [vc]
    field_simp [wp'.ne',gp'.ne']
    ring
  have cost_mesh (m : ℝ) : 49*m*g^2/(16*v) = (49/16)*(m/w) := by
    rw [vc]
    field_simp [wp'.ne',gp'.ne']
  have cost_side (mark : PTm n) (top : Bool) :
      7/4*(850*d+2)+7*score mark top/(4*v*w) ≤
        horizontalCost (points mark top) α d η (if top then T else -T)+
          (49/16)*(((points mark top).card : ℝ)/w)+(7/4)*(((points mark top).card : ℝ)/w) := by
    have read_sum : score mark top/w = ∑ i ∈ Finset.range (termValue Q e), ∑ j ∈ points mark top,
        (termValue (roundedNumerator W G
          (qsub (reportPoint J R b Q (num i) top) (entry R (num j)))) e : ℝ)/termValue W e := by
      simp only [score,w,points,G,read_side_total,Nat.cast_sum,Finset.sum_div]
    have step : δ*(score mark top/w) = 7*score mark top/(4*v*w) := by
      dsimp only [δ]
      ring
    have h := (report_side_cost_error J R b Q W top (points mark top) e d vp wp).2
    change 7/4*(850*d+2)+δ*(∑ i ∈ Finset.range (termValue Q e), ∑ j ∈ points mark top,
        (termValue (roundedNumerator W G
          (qsub (reportPoint J R b Q (num i) top) (entry R (num j)))) e : ℝ)/termValue W e) ≤
      horizontalCost (points mark top) α d η (if top then T else -T)+
        v*(((points mark top).card : ℝ)/η^2)*δ^2+(7/4)*(((points mark top).card : ℝ)/w) at h
    rw [← read_sum,step,mesh] at h
    exact h
  have ca : mplus ≤ n0 := by
    exact Nat.cast_le.mpr (show (picked J R a true e).card ≤ n0 from
      (Finset.card_le_card (picked_subset J R a true e)).trans_eq (Finset.card_range _))
  have cc : mminus ≤ n0 := by
    exact Nat.cast_le.mpr (show (picked J R c false e).card ≤ n0 from
      (Finset.card_le_card (picked_subset J R c false e)).trans_eq (Finset.card_range _))
  have weq : w = (n0 : ℝ)+1 := by simp only [w,W,valueRounding,eval_succ,n0,Nat.cast_add,Nat.cast_one]
  have totalCount : (mplus+mminus)/w ≤ 2 := (div_le_iff₀ wp').2 (by rw [weq]; linarith)
  have hP : termValue P e = 16 := eval_numeral _ _
  have charge := charge_enclosure q J P e hq (by rw [hP]; decide)
  rw [hP] at charge
  have chargeLo : d-1/16 ≤ (termValue lo e : ℝ)/termValue B e := by linarith only [charge.2.2.1,charge.2.2.2]
  have chargeHi : (termValue hi e : ℝ)/termValue B e ≤ d+1/16 := by linarith only [charge.2.1,charge.2.2.2]
  change naturalTerms.Holds (RetainedHorizontalCostBudget.costBudget Q W G B lo hi
    (diskCount J R a true+diskCount J R c false)
    (sideTotal J R a b Q W true+sideTotal J R c b Q W false)) e
  apply (cost_budget_iff Q W G B lo hi _ _ e vp wp (Nat.cast_pos.mp charge.1)).2
  simp only [eval_add,Nat.cast_add,read_disk_count]
  change 7/4*(1700*((termValue hi e : ℝ)/termValue B e)+4)+
      7*(score a true+score c false)/(4*v*w)+49*(mplus+mminus)*g^2/(16*v) ≤
    7200*((termValue lo e : ℝ)/termValue B e)
  rw [cost_mesh]
  have pair := _root_.add_le_add (cost_side a true) (cost_side c false)
  simp only [Bool.false_eq_true,if_false,if_true] at pair
  have combined : 7/4*(1700*d+4)+7*(score a true+score c false)/(4*v*w) ≤
      6304*d+(77/16)*((mplus+mminus)/w) := by
    change horizontalCost (points a true) α d η T + horizontalCost (points c false) α d η (-T) ≤ 6304*d at hc
    linear_combination pair + hc
  linarith only [combined,totalCount,chargeHi,chargeLo,hd]

/-- Some mark of the prescribed report grid passes the computed cost test
and both original horizontal clearance tests. Root caps are those of the
original two end disks. -/
theorem exists_passing_mark_of_caps (q J R a c : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e)
    (htop : (picked J R a true e).card ≤
      45*Real.log (1600*(termValue q e : ℝ)*((termValue J e : ℝ)+8)^2))
    (hbottom : (picked J R c false e).card ≤
      45*Real.log (1600*(termValue q e : ℝ)*((termValue J e : ℝ)+8)^2)) :
    let M := reportHeightDivisions R
    let G := safetyDenominator R
    ∃ b ≤ termValue M e,
      let U := J*M+num b
      naturalTerms.Holds (accepts q J R a c (num b)) e ∧
      naturalTerms.Holds (heightGuard R M U zero one G) e ∧
      naturalTerms.Holds (heightGuard R M zero U one G) e := by
  intro M G
  let A := Finset.range (termValue (length R) e)
  let α := fun j => physicalRoot (entry R (num j)) J e
  let d := Real.log (1600*(termValue q e : ℝ)*((termValue J e : ℝ)+8)^2)
  have hd : 1 ≤ d := reportCharge_ge_one _ _ hq
  have Mread : termValue M e = horizontalDivisions A.card := by
    simp only [A,Finset.card_range,M,(read_report_divisions R zero zero zero e).2.1]
  have Mp : 0 < termValue M e := by
    rw [Mread, horizontalDivisions]
    exact Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos _) _)
  obtain ⟨b,hb,_,separated,cheap⟩ := select_horizontal_height_with_slack
    A (picked J R a true e) (picked J R c false e) α (termValue J e) hd
    (picked_subset J R a true e) (picked_subset J R c false e) htop hbottom
  refine ⟨b, by rwa [Mread],?_⟩
  let U := J*M+num b
  have eq : (termValue U e : ℝ)/termValue M e =
      height (termValue J e) (horizontalDivisions A.card) b := by
    rw [← Mread,height_eq_nat_ratio _ Mp]
    simp only [U,eval_add,eval_mul,eval_numeral]
  have hguard := report_both_height_guards R M U e Mp (by
    intro j hj
    have h := separated j (Finset.mem_range.2 hj)
    have phys : (α j).im = (readGaussian (entry R (num j)) e).im := by
      simp [α,physicalRoot]
    rw [phys] at h
    simpa only [neg_div,eq,A,Finset.card_range] using And.intro h.1.le h.2.le)
  refine ⟨accepts_of_slack q J R a c (num b) e hq ?_, hguard⟩
  simpa only [A,Finset.card_range,eval_numeral] using cheap

/-- Disk-value bounds guarantee a passing original height for any two
indices in the original radius schedule. -/
theorem exists_passing_mark_at_radii (q J R leading a c : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (ha : termValue a e ≤ termValue (length R) e)
    (hc : termValue c e ≤ termValue (length R) e) :
    let n := termValue (length R) e
    let A := Finset.range n
    let α := fun j => physicalRoot (entry R (num j)) J e
    let center := fun top => physicalCenter (termValue J e) top
    let p := splitPolynomial A α (readGaussian leading e)
    (∀ top : Bool, ∀ z ∈ Metric.sphere (center top) (63/32),
      ‖p.eval z‖ ≤ 200*(termValue q e : ℝ)*((termValue J e : ℝ)+8)^2) →
    (∀ top : Bool, 1/8 ≤ ‖p.eval (center top)‖) →
    let M := reportHeightDivisions R
    let G := safetyDenominator R
    ∃ b ≤ termValue M e,
      let U := J*M+num b
      naturalTerms.Holds (accepts q J R a c (num b)) e ∧
      naturalTerms.Holds (heightGuard R M U zero one G) e ∧
      naturalTerms.Holds (heightGuard R M zero U one G) e := by
  intro rootCount A α center p upper lower M G
  have cap (top : Bool) (mark : PTm n) (hmark : termValue mark e ≤ rootCount) :
      ((picked J R mark top e).card : ℝ) ≤
        45*Real.log (1600*(termValue q e : ℝ)*((termValue J e : ℝ)+8)^2) := by
    let D := picked J R mark top e
    have inner : ∀ j ∈ D, ‖center top-α j‖ ≤ (77/40 : ℝ) := by
      intro j hj
      have hh := hj
      rw [show D = picked J R mark top e from rfl,picked_eq_original,Finset.mem_filter] at hh
      have dist : ‖center top-α j‖ < radiusChoice rootCount (termValue mark e) := by
        simpa only [center,α,rootCount] using hh.2
      exact (dist.trans (radius_between hmark).2).le
    exact (contour_root_caps A D ∅ α (readGaussian leading e) (center top)
      (termValue q e) (termValue J e)
      (picked_subset J R mark top e) (Finset.empty_subset A)
      inner (by simp) (upper top) (lower top)).1
  exact exists_passing_mark_of_caps q J R a c e hq (cap true a ha) (cap false c hc)

/-- Starting with the original disk-value hypotheses on the returned split
polynomial, choose its two original admissible radii and a passing original
height mark for the integer budget and the two clearance tests. -/
theorem exists_passing_mark_of_disks (q J R leading : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) :
    let n := termValue (length R) e
    let A := Finset.range n
    let α := fun j => physicalRoot (entry R (num j)) J e
    let center := fun top => physicalCenter (termValue J e) top
    let p := splitPolynomial A α (readGaussian leading e)
    (∀ top : Bool, ∀ z ∈ Metric.sphere (center top) (63/32),
      ‖p.eval z‖ ≤ 200*(termValue q e : ℝ)*((termValue J e : ℝ)+8)^2) →
    (∀ top : Bool, 1/8 ≤ ‖p.eval (center top)‖) →
    let M := reportHeightDivisions R
    let G := safetyDenominator R
    ∃ a ≤ n, ∃ c ≤ n,
      (∀ j < n, ‖center true-α j‖ ≠ radiusChoice n a ∧ ‖center false-α j‖ ≠ radiusChoice n c) ∧
      ∃ b ≤ termValue M e,
        let U := J*M+num b
        naturalTerms.Holds (accepts q J R (num a) (num c) (num b)) e ∧
        naturalTerms.Holds (heightGuard R M U zero one G) e ∧
        naturalTerms.Holds (heightGuard R M zero U one G) e := by
  intro rootCount A α center p upper lower M G
  obtain ⟨a,ha,sa⟩ := exists_radius A α (center true)
  obtain ⟨c,hc,sc⟩ := exists_radius A α (center false)
  have har : a ≤ rootCount := by simpa only [A,Finset.card_range] using ha
  have hcr : c ≤ rootCount := by simpa only [A,Finset.card_range] using hc
  refine ⟨a,har,c,hcr,?_,exists_passing_mark_at_radii q J R leading (num a) (num c) e hq
    (by simpa only [eval_numeral] using har) (by simpa only [eval_numeral] using hcr) upper lower⟩
  intro j hj
  have hmem : j ∈ A := Finset.mem_range.2 hj
  simpa only [A,Finset.card_range] using And.intro (sa j hmem) (sc j hmem)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalPassingMark
