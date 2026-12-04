import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerHyperbolicConvolution
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedGaussianHyperbolaTail

/-! At the original right-edge observation clocks, the actual product
of the finite Euler and Dirichlet heads approximates the sampled
logarithm-weighted derivative head. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerRectangularComparison

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ChangedLevelPrimePrefix (prefixData subst_prefixData source_row)
open RetainedPrimePowerEulerLine (prefixSample source subst_source term_bound)
open RawCharacterRightStripTail (strip_factor_bound)
open RetainedEulerSummedConvolution (data subst_data cutoffDerivative cutoffClocks rowBudget)
open RetainedEulerHyperbolicConvolution (eulerBody euler_body_at dirichletBody dirichlet_body_at
  cutoffProduct hyperbolic_product_at_derivative)
open RetainedBoundedSquareSummation (squareRows)
open RetainedGaussianHyperbolaTail (rectangularProduct rectangular_at_hyperbola)
open RetainedEulerCutoffClock (cutoffClock cutoff_clock_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual finite generated-character Dirichlet observation at Re=2. -/
def dirichletHead (q ordinal c K p tpos tneg den X : PTm n) : PTm n :=
  sum CorrectedCharacterWeightedTail.body X (prefixData q ordinal c K p two one tpos tneg den)

/-- The ordinary product of the two original retained heads. -/
def originalProduct (q ordinal c l K p tpos tneg den X : PTm n) : PTm n :=
  qmul (prefixSample X q ordinal c l K p tpos tneg den) (dirichletHead q ordinal c K p tpos tneg den X)

private theorem euler_head_read (q ordinal c l K p tpos tneg den X : PTm n) :
    Γ ⊢[PRAAx] sum (shiftBody eulerBody) X (data q ordinal c l K p tpos tneg den) ≐
      prefixSample X q ordinal c l K p tpos tneg den := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift,RetainedPrimePowerEulerLine.subst_data,subst_data]
  rw [inst2_shiftBody]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X) :: Γ.map Fm.shift
  exact (euler_body_at (Γ := Δ) (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh den) i).eqTrans
    (RetainedPrimePowerEulerLine.body_at (sh q) (sh ordinal) (sh c) (sh l) (sh K)
      (sh p) (sh tpos) (sh tneg) (sh den) i).eqSymm

private theorem dirichlet_head_read (q ordinal c l K p tpos tneg den X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sum (shiftBody dirichletBody) X (data q ordinal c l K p tpos tneg den) ≐
      dirichletHead q ordinal c K p tpos tneg den X := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift,subst_prefixData,subst_data,two,one,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
  rw [inst2_shiftBody]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X) :: Γ.map Fm.shift
  exact (dirichlet_body_at (Γ := Δ)
    (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh den) (succ i)).eqTrans
    (source_row (sh q) (sh ordinal) (sh c) (sh K) (sh p) two one (sh tpos) (sh tneg) (sh den) i
      (Common.pos_of_one_le (Order.shift_one_le hq).wk)).eqSymm

private theorem euler_rows (q ordinal c l K p tpos tneg den X B : PTm n)
    (src : Γ ⊢[PRAAx] source q ordinal c p den) (hB : Γ ⊢[PRAAx] le X (unit B)) :
    Γ ⊢[PRAAx] squareRows (shiftBody eulerBody) zero X (num 17*B) (num 16) (data q ordinal c l K p tpos tneg den) := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_data,LeanProofs.IPRA.PTm.subst_mul,
    LeanProofs.IPRA.PTm.subst_num,ConciseIPRA.PTm.subst_zero]
  rw [inst2_shiftBody]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := Γ.map Fm.shift
  let Κ := lt i (sh X) :: Δ
  have src' : Δ ⊢[PRAAx] source (sh q) (sh ordinal) (sh c) (sh p) (sh den) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using src.shift
  have hB' : Δ ⊢[PRAAx] le (sh X) (unit (sh B)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_unit] using hB.shift
  have read := euler_body_at (Γ := Κ) (sh q) (sh ordinal) (sh c) (sh l) (sh K)
    (sh p) (sh tpos) (sh tneg) (sh den) i
  have idx := congrSucc (zero_add (Γ := Κ) i).eqSymm
  have pow := (Common.pw_two (Γ := Κ) (succ i)).eqTrans (congrMul idx idx)
  exact bound_congr read.eqSymm (.eqRefl _) (congrMul (.eqRefl _) pow)
    (term_bound (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh tpos) (sh tneg)
      (sh den) (succ i) (sh B) src'.wk (Common.one_le_succ _) (le_trans Prf.hyp0 hB'.wk))

private theorem dirichlet_rows (q ordinal c l K p tpos tneg den X : PTm n)
    (src : Γ ⊢[PRAAx] source q ordinal c p den) :
    Γ ⊢[PRAAx] squareRows (shiftBody dirichletBody) zero X (num 17) (num 16) (data q ordinal c l K p tpos tneg den) := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_data,ConciseIPRA.PTm.subst_zero,LeanProofs.IPRA.PTm.subst_num]
  rw [inst2_shiftBody]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := Γ.map Fm.shift
  let Κ := lt i (sh X) :: Δ
  have src' : Δ ⊢[PRAAx] source (sh q) (sh ordinal) (sh c) (sh p) (sh den) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using src.shift
  have src'' := src'.wk (ψ := lt i (sh X))
  have p1 := src''.andE₂
  have p2 := p1.andE₂
  have read := dirichlet_body_at (Γ := Κ) (sh q) (sh ordinal) (sh c) (sh l) (sh K)
    (sh p) (sh tpos) (sh tneg) (sh den) (succ i)
  have idx := congrSucc (zero_add (Γ := Κ) i).eqSymm
  have pow := (Common.pw_two (Γ := Κ) (succ i)).eqTrans (congrMul idx idx)
  exact bound_congr read.eqSymm (.eqRefl _) (congrMul (.eqRefl _) pow)
    (strip_factor_bound (sh q) (sh ordinal) (sh c) (sh K) (sh p) (succ i) two one
      (sh tpos) (sh tneg) (sh den) (Common.pos_of_one_le src''.andE₁) p1.andE₁
      p2.andE₁ p2.andE₂.andE₁ (Common.one_le_succ _) (le_refl one)
      (le_congr (Common.mul_one_right two).eqSymm (.eqRefl _) (le_refl two)) p2.andE₂.andE₂)

/-- The ordinary finite product differs from the original hyperbolic
convolution by at most 867*B/(256*Y), for 1≤Y and Y²≤X≤2^B. -/
theorem original_product_at_hyperbola (q ordinal c l K p tpos tneg den X Y B : PTm n)
    (src : Γ ⊢[PRAAx] source q ordinal c p den) (hB : Γ ⊢[PRAAx] le X (unit B))
    (hY : Γ ⊢[PRAAx] le one Y) (hYY : Γ ⊢[PRAAx] le (Y*Y) X) :
    Γ ⊢[PRAAx] distanceBounded (originalProduct q ordinal c l K p tpos tneg den X)
      (cutoffProduct q ordinal c l K p tpos tneg den X) (num 867*B) (num 256*Y) := by
  let x := data q ordinal c l K p tpos tneg den
  have e : Γ ⊢[PRAAx] rectangularProduct eulerBody dirichletBody X x ≐ originalProduct q ordinal c l K p tpos tneg den X :=
    qmul_congr (euler_head_read q ordinal c l K p tpos tneg den X)
      (dirichlet_head_read q ordinal c l K p tpos tneg den X src.andE₁)
  have h16 := Common.one_le_succ (Γ := Γ) (num 15)
  exact distance_congr e (.eqRefl _) (by ipra_ring) (by ipra_ring)
    (rectangular_at_hyperbola eulerBody dirichletBody X x Y (num 17*B) (num 17) (num 16) (num 16)
      h16 h16 (euler_rows q ordinal c l K p tpos tneg den X B src hB)
      (dirichlet_rows q ordinal c l K p tpos tneg den X src) hY hYY)

/-- A checked shared clock pays every divisor row and the supplied
observation floor. The product of the actual retained heads then
approximates the actual logarithm-weighted derivative head. -/
theorem original_product_at_cutoff_clock (q ordinal c l floor p tpos tneg den X Y : PTm n)
    (src : Γ ⊢[PRAAx] source q ordinal c p den) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hY : Γ ⊢[PRAAx] le one Y) (hYY : Γ ⊢[PRAAx] le (Y*Y) X) :
    let K := cutoffClock X floor p tpos tneg den
    let B := binaryLength X
    Γ ⊢[PRAAx] distanceBounded (originalProduct q ordinal c l K p tpos tneg den X)
      (cutoffDerivative q ordinal c l K p tpos tneg den X)
      ((num 867*B)*(unit p*unit l)+(X*rowBudget X B l p)*(num 256*Y))
      ((num 256*Y)*(unit p*unit l)) := by
  let K := cutoffClock X floor p tpos tneg den
  let B := binaryLength X
  have hB := (binary_length_correct (Γ := Γ) X).andE₁
  have hU := positive_product _ _ (unit_positive (Γ := Γ) p) (unit_positive l)
  have hV := positive_product _ _ (Common.one_le_succ (num 255)) hY
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hV hU
    (original_product_at_hyperbola q ordinal c l K p tpos tneg den X Y B src hB hY hYY)
    (hyperbolic_product_at_derivative q ordinal c l K p tpos tneg den X B src hc
      (cutoff_clock_valid X floor p tpos tneg den) hB)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerRectangularComparison
