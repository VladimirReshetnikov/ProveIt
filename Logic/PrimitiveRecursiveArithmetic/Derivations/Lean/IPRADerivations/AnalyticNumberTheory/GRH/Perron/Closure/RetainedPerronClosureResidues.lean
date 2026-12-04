import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronClosureTolerance
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Kernel.RetainedPerronNumeratorResidues

/-! Read the literal left closure against the cutoff minus the Euler index. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureResidues

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CharacterMachinFullTurnName (fullTurnName name_bounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul evaluate qzero)
open GaussianRationalMetric (distanceBounded qnegative qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qone)
open GaussianReconstructionRoots (distance_triangle)
open RetainedKernelNumeratorPolynomial (mesh degreeCount)
open RetainedPerronClosureFold (closureFold)
open RetainedPerronClosureTolerance (closureRefinementFloor left_closure_tolerance)
open RetainedPerronNumeratorPolynomial (numeratorBuffer numerator_length)
open RetainedPerronNumeratorResidues (numerator_residue_difference)
open RetainedPerronRationalWinding (chartRefinement)
open RetainedPerronWindingSchedule (turnClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem length_for_two_poles (j K B N : PTm n)
    (hK : Γ ⊢[PRAAx] le two K) :
    let C := numeratorBuffer j K B N
    let d := pred (pred K+pred K)
    Γ ⊢[PRAAx] le one d ⋏ (length C ≐ succ (succ d)) := by
  intro C d
  have k := Common.pos_of_one_le (le_trans (le_succ_self one) hK)
  have hPred : Γ ⊢[PRAAx] le one (pred K) :=
    Order.le_of_lt_succ (le_congr (.eqRefl two) k hK)
  have twoPred : Γ ⊢[PRAAx] le two (pred K+pred K) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add hPred hPred)
  have sum := Common.pos_of_one_le (le_trans (le_succ_self one) twoPred)
  exact .andI (Order.le_of_lt_succ (le_congr (.eqRefl two) sum twoPred))
    ((numerator_length j K B N).eqTrans (congrSucc sum))

/-- On the paid finite left closure, the original numerator gives the
full-turn sample times B−N, with the separate winding and numerator costs. -/
theorem left_numerator_closure_against_difference (p B N G V J M S₀ U H F t z T : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hV : Γ ⊢[PRAAx] le (num 3) V)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hUp : Γ ⊢[PRAAx] le one U)
    (hU : Γ ⊢[PRAAx] le U (S₀*H)) (hT : Γ ⊢[PRAAx] le one T)
    (hF : let K := degreeCount p G V
      let C := numeratorBuffer (mesh p G V) K B N
      let d := pred (pred K+pred K)
      Γ ⊢[PRAAx] le (closureRefinementFloor C d J M S₀ U H T true) F)
    (ht : let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] le (turnClock C T) t) :
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    let A := chartRefinement J M S₀ U F true
    let E := (num 4*pw B (num 3))*(N+num 11)
    Γ ⊢[PRAAx] distanceBounded (closureFold C M S₀ U A true)
      (qmul (qsub (naturalPoint B) (naturalPoint N)) (ap2 fullTurnName t z))
      (num 11*unit p+(num 8*E)*T) (T*unit p) := by
  intro C A E
  let K := degreeCount p G V
  let d := pred (pred K+pred K)
  let r := qsub (evaluate C qzero) (evaluate C (qnegative qone))
  let w := qsub (naturalPoint B) (naturalPoint N)
  let Z := ap2 fullTurnName t z
  have hK : Γ ⊢[PRAAx] le two K := le_trans (Order.succ_le_succ hp) (le_add_right _ _)
  have l := length_for_two_poles (mesh p G V) K B N hK
  have wind := left_closure_tolerance C d J M S₀ U H F t z T l.andE₁ l.andE₂ hM hS₀ hUp hU hT hF ht
  have resid := numerator_residue_difference p B N G V hB hN hBG hNG hV
  have close : Γ ⊢[PRAAx] distanceBounded (qmul r Z) (qmul w Z) (num 8*E) (unit p) :=
    distance_congr (qmul_commutative Z r) (qmul_commutative Z w) (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one (unit_positive p) (name_bounded t z) resid)
  exact distance_triangle _ _ _ _ _ _ _ hT (unit_positive p) wind close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureResidues
