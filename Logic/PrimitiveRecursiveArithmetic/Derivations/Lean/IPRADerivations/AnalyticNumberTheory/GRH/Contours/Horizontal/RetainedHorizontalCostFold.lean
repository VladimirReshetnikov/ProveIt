import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostDiskMask
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostBudget

/-! # Literal bounded sums for the original horizontal marked cost -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RetainedHorizontalCostSample (roundedNumerator reportPoint subst_roundedNumerator subst_reportPoint
  subst_safetyDenominator)
open RetainedHorizontalCostDiskMask (diskBit disk_bit_cases subst_diskBit read_disk_bit physicalCenter)
open RetainedHorizontalCostBudget (costScore costLimit subst_costScore subst_costLimit read_cost_budget)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open RetainedHorizontalCostQuadrature (report_side_cost_error)
open RetainedSelectedMeshSchedule (safetyDenominator read_report_divisions)
open RetainedRectangleRootSelection (physicalRoot)
open OneSidedRadiusChoice (radiusChoice)
open OneSidedHorizontalMean (horizontalCost)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedLeftMesh (safetyRadius)
open GaussianRationalMetric (qsub subst_qsub)
open StandardArithmetic (eval_sumF eval_inst2 eval_eq eval_add eval_zero)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped BigOperators Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem eval_one (e : Fin n → ℕ) : termValue one e = 1 := rfl

def diskData (J R a : PTm n) : PTm n := pairT (pairT J R) a

def countBody (top : Bool) : PTm 2 :=
  let p := fstT (var 1)
  let r := sndT p
  diskBit (fstT p) r (sndT (var 1)) (entry r (var 0)) top

/-- Count the selected occurrences, using their original indices. -/
def diskCount (J R a : PTm n) (top : Bool) : PTm n :=
  ap2 (sumF (countBody top)) (length R) (diskData J R a)

private def rowData (J R a W point : PTm n) : PTm n :=
  pairT (diskData J R a) (pairT W point)

private def rowBody (top : Bool) : PTm 2 :=
  let d := fstT (var 1)
  let p := fstT d
  let R := sndT p
  let r := entry R (var 0)
  let args := sndT (var 1)
  diskBit (fstT p) R (sndT d) r top *
    roundedNumerator (fstT args) (safetyDenominator R) (qsub (sndT args) r)

def rowTotal (J R a W point : PTm n) (top : Bool) : PTm n :=
  ap2 (sumF (rowBody top)) (length R) (rowData J R a W point)

ipra_subst diskData
ipra_subst rowData

@[simp] theorem subst_rowTotal {m : ℕ} (σ : Fin n → PTm m) (J R a W point : PTm n) (top : Bool) :
    Syn.subst σ (rowTotal J R a W point top) =
      rowTotal (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ a) (Syn.subst σ W) (Syn.subst σ point) top := by
  simp only [rowTotal,subst_ap2,LeanProofs.IPRA.Foundations.SequenceComposition.subst_length,subst_rowData]

private def sideData (J R a b Q W : PTm n) : PTm n :=
  pairT (diskData J R a) (pairT (pairT b Q) W)

private def sideBody (top : Bool) : PTm 2 :=
  let d := fstT (var 1)
  let p := fstT d
  let J := fstT p
  let R := sndT p
  let q := sndT (var 1)
  let v := fstT q
  rowTotal J R (sndT d) (sndT q) (reportPoint J R (fstT v) (sndT v) (var 0) top) top

/-- Sum the rounded numerators over the original disk mask and the
auxiliary left-endpoint quadrature nodes. -/
def sideTotal (J R a b Q W : PTm n) (top : Bool) : PTm n :=
  ap2 (sumF (sideBody top)) Q (sideData J R a b Q W)

ipra_subst sideData

@[simp] theorem subst_diskCount {m : ℕ} (σ : Fin n → PTm m) (J R a : PTm n) (top : Bool) :
    Syn.subst σ (diskCount J R a top) =
      diskCount (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ a) top := by
  simp only [diskCount, subst_ap2, LeanProofs.IPRA.Foundations.SequenceComposition.subst_length, subst_diskData]

@[simp] theorem subst_sideTotal {m : ℕ} (σ : Fin n → PTm m) (J R a b Q W : PTm n) (top : Bool) :
    Syn.subst σ (sideTotal J R a b Q W top) =
      sideTotal (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ a)
        (Syn.subst σ b) (Syn.subst σ Q) (Syn.subst σ W) top := by
  simp only [sideTotal, subst_ap2, subst_sideData]

theorem count_body_at (J R a i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (countBody top) i (diskData J R a) ≐ diskBit J R a (entry R i) top := by
  simp only [inst2,countBody,subst_diskBit,subst_fstT,subst_sndT,subst_entry,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) (pairT J R) a
  ipra_congr (diskBit (var 0) (var 1) (var 2) (entry (var 1) (var 3)) top : PTm 4)
    with [p.fstE,p.sndE,snd_pair _ _,.eqRefl i] using [diskData,subst_diskBit]

theorem row_body_at (J R a W point i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (rowBody top) i (rowData J R a W point) ≐
      diskBit J R a (entry R i) top *
        roundedNumerator W (safetyDenominator R) (qsub point (entry R i)) := by
  simp only [inst2,rowBody,PTm.subst_mul,subst_diskBit,subst_safetyDenominator,subst_roundedNumerator,
    subst_qsub,subst_fstT,subst_sndT,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) (diskData J R a) (pairT W point)
  have v := snd_pair (Γ := Γ) (diskData J R a) (pairT W point)
  refine congrMul ?_ ?_
  · ipra_congr (diskBit (var 0) (var 1) (var 2) (entry (var 1) (var 3)) top : PTm 4)
      with [p.fstE.fstE,p.fstE.sndE,p.sndE,.eqRefl i] using [rowData,subst_diskBit]
  · ipra_congr (roundedNumerator (var 0) (safetyDenominator (var 1))
      (qsub (var 2) (entry (var 1) (var 3))) : PTm 4)
      with [v.fstE,p.fstE.sndE,v.sndE,.eqRefl i]
      using [rowData,subst_safetyDenominator,subst_roundedNumerator,subst_qsub]

theorem side_body_at (J R a b Q W i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (sideBody top) i (sideData J R a b Q W) ≐
      rowTotal J R a W (reportPoint J R b Q i top) top := by
  simp only [inst2,sideBody,subst_rowTotal,subst_reportPoint,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) (diskData J R a) (pairT (pairT b Q) W)
  have v := snd_pair (Γ := Γ) (diskData J R a) (pairT (pairT b Q) W)
  ipra_congr (rowTotal (var 0) (var 1) (var 2) (var 3)
    (reportPoint (var 0) (var 1) (var 4) (var 5) (var 6) top) top : PTm 7)
    with [p.fstE.fstE,p.fstE.sndE,p.sndE,v.sndE,v.fstE.fstE,v.fstE.sndE,.eqRefl i]
    using [sideData,subst_rowTotal,subst_reportPoint]

/-- The standard finite set of original occurrences selected by the mask. -/
noncomputable def picked (J R a : PTm n) (top : Bool) (e : Fin n → ℕ) : Finset ℕ :=
  (Finset.range (termValue (length R) e)).filter
    (fun j => termValue (diskBit J R a (entry R (num j)) top) e = 1)

theorem picked_eq_original (J R a : PTm n) (top : Bool) (e : Fin n → ℕ) :
    picked J R a top e = (Finset.range (termValue (length R) e)).filter
      (fun j => ‖physicalCenter (termValue J e) top-physicalRoot (entry R (num j)) J e‖ <
        radiusChoice (termValue (length R) e) (termValue a e)) := by
  ext j
  simp only [picked,Finset.mem_filter,read_disk_bit]

private theorem read_binary (e : Fin n → ℕ) (t : PTm n)
    (cases : ([] : List (Fm PTm n)) ⊢[PRAAx] (t ≐ zero) ⋎ (t ≐ one)) :
    termValue t e = 0 ∨ termValue t e = 1 := by
  have h := naturalTerms_sound cases e (by intro f hf; cases hf)
  change termValue t e = termValue zero e ∨ termValue t e = termValue one e at h
  simpa only [eval_zero,eval_one] using h

private theorem read_bit (J R a r : PTm n) (top : Bool) (e : Fin n → ℕ) :
    termValue (diskBit J R a r top) e = 0 ∨ termValue (diskBit J R a r top) e = 1 :=
  read_binary e _ (disk_bit_cases J R a r top)

theorem read_disk_count (J R a : PTm n) (top : Bool) (e : Fin n → ℕ) :
    termValue (diskCount J R a top) e = (picked J R a top e).card := by
  classical
  simp only [diskCount,eval_sumF,picked,Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [← show termValue (inst2 (countBody top) (num i) (diskData J R a)) e =
      termValue (countBody top) ![i,termValue (diskData J R a) e] from
    by simp only [eval_inst2,eval_numeral], StandardArithmetic.eval_eq e (count_body_at (Γ := []) J R a (num i) top)]
  rcases read_bit J R a (entry R (num i)) top e with h | h <;> simp [h]

theorem read_row_total (J R a W point : PTm n) (top : Bool) (e : Fin n → ℕ) :
    termValue (rowTotal J R a W point top) e =
      ∑ j ∈ picked J R a top e,
        termValue (roundedNumerator W (safetyDenominator R) (qsub point (entry R (num j)))) e := by
  classical
  simp only [rowTotal,eval_sumF,picked,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rw [← show termValue (inst2 (rowBody top) (num j) (rowData J R a W point)) e =
      termValue (rowBody top) ![j,termValue (rowData J R a W point) e] from
    by simp only [eval_inst2,eval_numeral],
    StandardArithmetic.eval_eq e (row_body_at (Γ := []) J R a W point (num j) top), StandardArithmetic.eval_mul]
  rcases read_bit J R a (entry R (num j)) top e with h | h <;> simp [h]

theorem read_side_total (J R a b Q W : PTm n) (top : Bool) (e : Fin n → ℕ) :
    termValue (sideTotal J R a b Q W top) e =
      ∑ i ∈ Finset.range (termValue Q e), ∑ j ∈ picked J R a top e,
        termValue (roundedNumerator W (safetyDenominator R)
          (qsub (reportPoint J R b Q (num i) top) (entry R (num j)))) e := by
  simp only [sideTotal,eval_sumF]
  apply Finset.sum_congr rfl
  intro i _
  rw [← show termValue (inst2 (sideBody top) (num i) (sideData J R a b Q W)) e =
      termValue (sideBody top) ![i,termValue (sideData J R a b Q W) e] from
    by simp only [eval_inst2,eval_numeral],
    StandardArithmetic.eval_eq e (side_body_at (Γ := []) J R a b Q W (num i) top), read_row_total]

/-- The score uses the two exact masked sums at the same mark. -/
def signedCostScore (J R a c b Q W B dhi : PTm n) : PTm n :=
  costScore Q W (safetyDenominator R) B dhi
    (diskCount J R a true+diskCount J R c false)
    (sideTotal J R a b Q W true+sideTotal J R c b Q W false)

ipra_subst signedCostScore [subst_costScore, subst_safetyDenominator, subst_diskCount, subst_sideTotal]

def signedCostSyntax (J R a c b Q W B dlo dhi : PTm n) : BFm n :=
  BFm.le (signedCostScore J R a c b Q W B dhi) (costLimit Q W dlo)

def signedCostBudget (J R a c b Q W B dlo dhi : PTm n) : Fm PTm n :=
  formula (signedCostSyntax J R a c b Q W B dlo dhi)

theorem subst_signedCostSyntax {m : ℕ} (σ : Fin n → PTm m) (J R a c b Q W B dlo dhi : PTm n) :
    (signedCostSyntax J R a c b Q W B dlo dhi).subst σ =
      signedCostSyntax (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ a) (Syn.subst σ c)
        (Syn.subst σ b) (Syn.subst σ Q) (Syn.subst σ W) (Syn.subst σ B)
        (Syn.subst σ dlo) (Syn.subst σ dhi) := by
  simp only [signedCostSyntax, BFm.le, BFm.subst, PTm.subst_monus, subst_signedCostScore, subst_costLimit,
    ConciseIPRA.PTm.subst_zero]

/-- An accepted object budget proves the original paired horizontal cost
bound for the two strict report disks, at the supplied original mark. -/
theorem signed_cost_budget_sound (J R a c b Q W B dlo dhi : PTm n) (e : Fin n → ℕ)
    (d : ℝ) (hQ : 0 < termValue Q e) (hW : 0 < termValue W e) (hB : 0 < termValue B e)
    (hlo : (termValue dlo e : ℝ)/termValue B e ≤ d)
    (hhi : d ≤ (termValue dhi e : ℝ)/termValue B e)
    (accepted : naturalTerms.Holds (signedCostBudget J R a c b Q W B dlo dhi) e) :
    let n := termValue (length R) e
    let T := height (termValue J e) (horizontalDivisions n) (termValue b e)
    let α := fun j => physicalRoot (entry R (num j)) J e
    horizontalCost (picked J R a true e) α d (safetyRadius n) T +
      horizontalCost (picked J R c false e) α d (safetyRadius n) (-T) ≤ 7200*d := by
  intro rootCount T α
  let q : ℝ := termValue Q e
  let w : ℝ := termValue W e
  let g : ℝ := termValue (safetyDenominator R) e
  let η := safetyRadius rootCount
  let δ : ℝ := 7/(4*q)
  let points := fun r top => picked J R r top e
  let score := fun r top => (termValue (sideTotal J R r b Q W top) e : ℝ)
  have qpos : 0 < q := Nat.cast_pos.mpr hQ
  have wpos : 0 < w := Nat.cast_pos.mpr hW
  have ηread : 1/g = η := (read_report_divisions R zero zero zero e).2.2
  have ηpos : 0 < η := OneSidedLeftMesh.safetyRadius_pos rootCount
  have gpos : 0 < g := one_div_pos.mp (by rw [ηread]; exact ηpos)
  have mesh (m : ℝ) : q*(m/η^2)*δ^2 = 49*m*g^2/(16*q) := by
    rw [← ηread]
    dsimp only [δ]
    field_simp [qpos.ne',gpos.ne']
    ring
  have side (mark : PTm n) (top : Bool) :
      horizontalCost (points mark top) α d η (if top then T else -T) ≤
        7/4*(850*d+2)+7*score mark top/(4*q*w)+49*((points mark top).card : ℝ)*g^2/(16*q) := by
    have read_sum : score mark top/w = ∑ i ∈ Finset.range (termValue Q e), ∑ j ∈ points mark top,
        (termValue (roundedNumerator W (safetyDenominator R)
          (qsub (reportPoint J R b Q (num i) top) (entry R (num j)))) e : ℝ)/termValue W e := by
      simp only [score,w,points,read_side_total,Nat.cast_sum,Finset.sum_div]
    have step : δ*(score mark top/w) = 7*score mark top/(4*q*w) := by
      dsimp only [δ]
      ring
    have h := (report_side_cost_error J R b Q W top (points mark top) e d hQ hW).1
    change horizontalCost (points mark top) α d η (if top then T else -T) ≤
      7/4*(850*d+2)+δ*(∑ i ∈ Finset.range (termValue Q e), ∑ j ∈ points mark top,
        (termValue (roundedNumerator W (safetyDenominator R)
          (qsub (reportPoint J R b Q (num i) top) (entry R (num j)))) e : ℝ)/termValue W e) +
      q*(((points mark top).card : ℝ)/η^2)*δ^2 at h
    rw [← read_sum,step,mesh] at h
    exact h
  have pair := _root_.add_le_add (side a true) (side c false)
  have paid := read_cost_budget Q W (safetyDenominator R) B dlo dhi
    (diskCount J R a true+diskCount J R c false)
    (sideTotal J R a b Q W true+sideTotal J R c b Q W false)
    e hQ hW hB accepted
  simp only [eval_add,Nat.cast_add,read_disk_count] at paid
  change 7/4*(1700*((termValue dhi e : ℝ)/termValue B e)+4)+
      7*(score a true+score c false)/(4*q*w)+
      49*((points a true).card+(points c false).card : ℝ)*g^2/(16*q) ≤
    7200*((termValue dlo e : ℝ)/termValue B e) at paid
  have rearrange :
      (7/4*(850*d+2)+7*score a true/(4*q*w)+49*((points a true).card : ℝ)*g^2/(16*q)) +
        (7/4*(850*d+2)+7*score c false/(4*q*w)+49*((points c false).card : ℝ)*g^2/(16*q)) =
      7/4*(1700*d+4)+7*(score a true+score c false)/(4*q*w)+
        49*((points a true).card+(points c false).card : ℝ)*g^2/(16*q) := by
    ring
  rw [rearrange] at pair
  simp only [Bool.false_eq_true,if_false,if_true] at pair
  linarith

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostFold
