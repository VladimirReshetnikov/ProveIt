import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorDilationTail
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorSharedObservation

/-! Compare the original principal Taylor observation to a shorter
table while retaining every degree and the original logarithm clock. -/

set_option autoImplicit false
set_option maxHeartbeats 130000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorOriginalCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical evaluate qadd qmul qzero positive_product hornerF)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same distance_symmetric distance_triangle_same)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalFiniteSum (sum)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianEuclideanPolynomialMajorant (entryBody horner_sum)
open GaussianRationalPowerExpansion (terms terms_length power_expansion)
open PrincipalTaylorCommonHead (degree_row)
open PrincipalTaylorCommonFold (shift_zero shift_succ table_weighted_row)
open PrincipalTaylorCommonClock (commonCoefficient add_distances retimingCost)
open PrincipalTaylorCommonPoleTable (table table_length commonClock atSchedule scheduled_retimed_error)
open PrincipalTaylorCoefficientProgram (coefficient cutoff)
open PrincipalTaylorPoleCorrection (boundaryCoefficient)
open PrincipalTaylorDilationTail (head_degree_distance boundary_degree_distance)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (termCountFor coefficientPrecisionFor strictBinaryLength termCountFor_positive anchor_positive)
open RetainedTaylorWideCutoffTail (reducedAnchor anchor_decomposition)
open GeneratedVertexNormSamples (principalValue)
open PrincipalTaylorSharedObservation (rawCorrected raw_against_shared_table rowCost)
open RetainedExponentialFoldComparison (weightRows)
open GaussianCoefficientNameBounds (unit unit_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def previous (q N p a j z : PTm n) : PTm n :=
  qmul (qmul (radiusPoint (monus one (eqb j zero)) one)
    (coefficient N p q a (monus j one))) (power z j)

ipra_subst previous [PrincipalTaylorCoefficientProgram.subst_coefficient, GaussianDominantPairAlgebra.subst_radiusPoint]

private theorem previous_congr (q N p a z : PTm n) {i j : PTm n} (e : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] previous q N p a i z ≐ previous q N p a j z := by
  ipra_congr (previous (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,e,.eqRefl _]

private theorem previous_distance (q H L p A V j d z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hH : Γ ⊢[PRAAx] le one H)
    (hA : Γ ⊢[PRAAx] le one A) (hAV : Γ ⊢[PRAAx] le A V)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z V one)
    (hjd : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] distanceBounded (previous q (H+L) p (succ A+two) j z)
      (previous q H p (succ A+two) j z) (V*pw V d) (H*pw A d) := by
  let a := succ A+two
  let D := H*pw A d
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hH (pw_one_le hA d)
  refine (zero_or_succ j).orE ?_ ?_
  · have e : ((j ≐ zero) :: Γ) ⊢[PRAAx] j ≐ zero := Prf.hyp0
    have left := (previous_congr q (H+L) p a z e).eqTrans (shift_zero (H+L) p q a z)
    have right := (previous_congr q H p a z e).eqTrans (shift_zero H p q a z)
    exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hD.wk (zero_le _) (distance_refl_zero qzero D hD.wk))
  · let Δ := (j ≐ succ (pred j)) :: Γ
    let i := pred j
    have e : Δ ⊢[PRAAx] j ≐ succ i := Prf.hyp0
    have hi : Δ ⊢[PRAAx] le i d := le_trans (le_of_lt (Common.pred_lt e)) hjd.wk
    have hq' : Δ ⊢[PRAAx] q ≐ succ (pred q) := (Common.pos_of_one_le hq).wk
    have atN (N : PTm n) : Δ ⊢[PRAAx] previous q N p a j z ≐ qmul z (qmul (power z i) (coefficient N p q a i)) :=
      (previous_congr q N p a z e).eqTrans ((shift_succ q N p a z i hq').eqTrans
        (qmul_congr (.eqRefl z) ((degree_row q N p a z i hq').eqTrans (qmul_commutative _ _))))
    exact distance_congr (atN (H+L)).eqSymm (atN H).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one hD.wk hz.wk
        (head_degree_distance q H L p A V i d z hq.wk hH.wk hA.wk hAV.wk hc.wk hz.wk hi))

private theorem distribute (x y z : PTm n) :
    Γ ⊢[PRAAx] qmul x (qmul y z) ≐ qmul y (qmul x z) :=
  (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _))

def degreeCost (A V d : PTm n) : PTm n := (monus (succ A+two) one+V+two)*pw V d

theorem degree_distance (q H L p A V j d z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hH : Γ ⊢[PRAAx] le one H)
    (hA : Γ ⊢[PRAAx] le one A) (hAV : Γ ⊢[PRAAx] le A V)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z V one)
    (hjd : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (commonCoefficient q (H+L) p (succ A+two) j) (power z j))
      (qmul (commonCoefficient q H p (succ A+two) j) (power z j))
      (degreeCost A V d) (H*pw A d) := by
  let a := succ A+two
  let w := power z j
  let T := radiusPoint (monus a one) one
  let D := H*pw A d
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hH (pw_one_le hA d)
  have head := distance_mul_left_one hD (radius_bounded (monus a one) one (le_refl one))
    (head_degree_distance q H L p A V j d z hq hH hA hAV hc hz hjd)
  have prev := previous_distance q H L p A V j d z hq hH hA hAV hc hz hjd
  have pole := boundary_degree_distance q H L p A V j d z hq hH hA hAV hc hz hjd
  have read (N : PTm n) : Γ ⊢[PRAAx] qmul w (commonCoefficient q N p a j) ≐
      qadd (qadd (qmul T (qmul w (coefficient N p q a j))) (previous q N p a j z))
        (qmul w (boundaryCoefficient q N p a j)) :=
    (qmul_add _ _ _).eqTrans (qadd_congr ((qmul_add _ _ _).eqTrans
      (qadd_congr (distribute w T _) (qmul_commutative _ _))) (.eqRefl _))
  have read' (N : PTm n) := (read N).eqSymm.eqTrans (qmul_commutative _ _)
  exact distance_congr (read' (H+L)) (read' H) (by unfold degreeCost; dsimp only [a]; ipra_ring) (.eqRefl _)
    (add_distances hD (add_distances hD head prev) pole)

ipra_subst degreeCost

private theorem evaluation_terms (q N p a d z : PTm n) :
    Γ ⊢[PRAAx] evaluate (table q N p a d) z ≐ sum entryBody (succ d) (terms (table q N p a d) d z) := by
  let T := table q N p a d
  let E := terms T d z
  exact (power_expansion T d z (table_length q N p a d)).eqTrans
    ((congrAp3 hornerF (terms_length T d z) (.eqRefl _) (.eqRefl _)).eqTrans (horner_sum _ _))

/-- The whole original common-clock table can be shortened. Its
cutoff cost contains the power of a ratio of radii. -/
theorem table_cutoff_distance (q H L p A V d z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hH : Γ ⊢[PRAAx] le one H)
    (hA : Γ ⊢[PRAAx] le one A) (hAV : Γ ⊢[PRAAx] le A V)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z V one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (table q (H+L) p (succ A+two) d) z) (evaluate (table q H p (succ A+two) d) z)
      (succ d*degreeCost A V d) (H*pw A d) := by
  let a := succ A+two
  let x := terms (table q (H+L) p a d) d z
  let y := terms (table q H p a d) d z
  let D := H*pw A d
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hH (pw_one_le hA d)
  have rows : Γ ⊢[PRAAx] termsDistance entryBody entryBody (succ d) x y (degreeCost A V d) D := by
    refine .allI (.impI ?_)
    let s (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (s (succ d)) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] le i (s d) := by
      have e : Δ ⊢[PRAAx] lt i (s (succ d)) := Prf.hyp0
      exact Common.le_of_lt_succ (by simpa only [s,Syn.shift,ConciseIPRA.PTm.subst_succ] using e)
    have ha : Δ ⊢[PRAAx] le (s A) (s V) := (Order.shift_le hAV).wk
    have c : Δ ⊢[PRAAx] canonical (s z) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,GaussianRationalHorner.subst_canonical] using hc.shift.wk
    have b : Δ ⊢[PRAAx] bounded (s z) (s V) one := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_bounded,one,
        ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hz.shift.wk
    have degree := degree_distance (s q) (s H) (s L) (s p) (s A) (s V) i (s d) (s z)
      (Order.shift_one_le hq).wk (Order.shift_one_le hH).wk (Order.shift_one_le hA).wk ha c b hi
    have left := table_weighted_row (s q) (s H+s L) (s p) (succ (s A)+two) (s d) (s z) i hi
    have right := table_weighted_row (s q) (s H) (s p) (succ (s A)+two) (s d) (s z) i hi
    simpa only [Δ,s,i,x,y,a,D,Syn.shift,GaussianRationalPowerExpansion.subst_terms,
      PrincipalTaylorCommonPoleTable.subst_table,subst_degreeCost,PTm.subst_add,PTm.subst_mul,
      subst_ap2,pw,one,two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) degree
  exact distance_congr (evaluation_terms q (H+L) p a d z).eqSymm (evaluation_terms q H p a d z).eqSymm
    (.eqRefl _) (.eqRefl _) (sum_distance entryBody entryBody _ _ _ _ _ hD rows)

/-- A computed cutoff that pays the original table
comparison at the desired output precision. -/
def requiredCutoff (q J k V : PTm n) : PTm n :=
  let A := reducedAnchor J
  let d := pred (termCountFor q J k)
  succ (quo (succ d*degreeCost A V d*unit (succ k)) (pw A d))

theorem required_cutoff_paid (q J k V H : PTm n)
    (ha : Γ ⊢[PRAAx] le one (reducedAnchor J)) (hH : Γ ⊢[PRAAx] le (requiredCutoff q J k V) H) :
    let A := reducedAnchor J
    let d := pred (termCountFor q J k)
    Γ ⊢[PRAAx] le (succ d*degreeCost A V d*unit (succ k)) (H*pw A d) := by
  let d := pred (termCountFor q J k)
  let D := pw (reducedAnchor J) d
  have hD : Γ ⊢[PRAAx] le one D := pw_one_le ha d
  have start : Γ ⊢[PRAAx] lt (succ d*degreeCost (reducedAnchor J) V d*unit (succ k))
      (D*requiredCutoff q J k V) := Division.lt_mul_succ_quo (Common.pos_of_one_le hD)
  exact le_trans (le_of_lt start)
    (le_congr (.eqRefl _) (mul_comm D H) (mul_le_mul_left D hH))

theorem required_cutoff_le_original (q J k V : PTm n)
    (ha : Γ ⊢[PRAAx] le one (reducedAnchor J)) (hV : Γ ⊢[PRAAx] le V (succ (anchor J))) :
    Γ ⊢[PRAAx] le (requiredCutoff q J k V) (cutoff J (coefficientPrecisionFor q J k)) := by
  let A := reducedAnchor J
  let a := anchor J
  let M := termCountFor q J k
  let d := pred M
  let W := succ M*pw (succ a) M
  let l := strictBinaryLength W
  let s := coefficientPrecisionFor q J k
  let F := monus (succ A+two) one+V+two
  let G := succ d*degreeCost A V d*unit (succ k)
  let D := pw A d
  have hm : Γ ⊢[PRAAx] M ≐ succ d := Common.pos_of_one_le (termCountFor_positive q J k)
  have hdm : Γ ⊢[PRAAx] le d M := le_congr (.eqRefl _) hm.eqSymm (le_succ_self d)
  have powerBound := le_trans (pw_le_pw d hV) (pw_le_pw_exp (Common.one_le_succ a) hdm)
  have wBound : Γ ⊢[PRAAx] le (succ d*pw V d) W :=
    le_trans (mul_le_mul_left (succ d) powerBound)
      (mul_le_mul_right (pw (succ a) M) (le_congr hm (.eqRefl _) (le_succ_self M)))
  have bin : Γ ⊢[PRAAx] le W (unit l) :=
    le_trans (le_trans (Common.le_add_monus W one) (add_le_add_right _ Common.one_le_two))
      (GaussianRootSchedule.binary_length_correct _).andE₁
  have exp : Γ ⊢[PRAAx] unit (succ k)*unit l ≐ unit s := (pw_add two (succ k) l).eqSymm
  have scaled : Γ ⊢[PRAAx] le (succ d*pw V d*unit (succ k)) (unit s) :=
    le_congr (by ipra_ring) exp (mul_le_mul_left (unit (succ k)) (le_trans wBound bin))
  have small : Γ ⊢[PRAAx] le G (F*unit s) :=
    le_congr (by dsimp only [G,F,degreeCost]; ipra_ring) (.eqRefl _) (mul_le_mul_left F scaled)
  have idx : Γ ⊢[PRAAx] requiredCutoff q J k V ≐ succ (quo G D) := .eqRefl _
  have required : Γ ⊢[PRAAx] le (requiredCutoff q J k V) (succ (F*unit s)) :=
    le_congr idx.eqSymm (.eqRefl _) (Order.succ_le_succ
      (le_trans (Division.quo_le_self (Common.pos_of_one_le (pw_one_le ha d))) small))
  have first : Γ ⊢[PRAAx] monus (succ A+two) one+one ≐ a :=
    (congrAdd (congrMonus (anchor_decomposition J).eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
      ((add_comm _ _).eqTrans (eq_add_of_le (anchor_positive J)).eqSymm)
  have fEq : Γ ⊢[PRAAx] F ≐ a+V+one :=
    (by dsimp only [F]; ipra_ring : Γ ⊢[PRAAx] F ≐ (monus (succ A+two) one+one)+V+one).eqTrans
      (congrAdd (congrAdd first (.eqRefl _)) (.eqRefl _))
  have lin : Γ ⊢[PRAAx] le (F+one) ((a+two)*two) := by
    have moved := add_le_add_right (a+two) hV
    have room : Γ ⊢[PRAAx] le (succ a+(a+two)) ((a+two)*two) :=
      le_of_eq_add (d := one) (by ipra_ring)
    exact le_congr ((by ipra_ring : Γ ⊢[PRAAx] V+(a+two) ≐ (a+V+one)+one).eqTrans
      (congrAdd fEq.eqSymm (.eqRefl _))) (.eqRefl _) (le_trans moved room)
  have once : Γ ⊢[PRAAx] le (succ (F*unit s)) ((F+one)*unit s) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (F*unit s) (unit_positive s))
  have nEq : Γ ⊢[PRAAx] ((a+two)*two)*unit s ≐ cutoff J (coefficientPrecisionFor q J k) :=
    ((by ipra_ring : Γ ⊢[PRAAx] ((a+two)*two)*unit s ≐ (a+two)*(unit s*two))).eqTrans
      (congrMul (.eqRefl _) (pw_succ two s).eqSymm)
  exact le_trans required (le_trans once (le_congr (.eqRefl _) nEq (mul_le_mul_right (unit s) lin)))

/-- Compare the original scheduled principal value to the shorter
table at the exact original common clock and degree. -/
theorem original_against_shorter (q J k V H z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] le one (reducedAnchor J))
    (hAV : Γ ⊢[PRAAx] le (reducedAnchor J) V) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z V one) (hquery : Γ ⊢[PRAAx] bounded z (succ (anchor J)) one)
    (hH : Γ ⊢[PRAAx] le (requiredCutoff q J k V) H)
    (hShort : Γ ⊢[PRAAx] le H (cutoff J (coefficientPrecisionFor q J k))) :
    Γ ⊢[PRAAx] distanceBounded (principalValue q J k z)
      (evaluate (table q H (commonClock q J k) (anchor J) (pred (termCountFor q J k))) z)
      (retimingCost (anchor J)+two) (unit (succ k)) := by
  let A := reducedAnchor J
  let d := pred (termCountFor q J k)
  let N := cutoff J (coefficientPrecisionFor q J k)
  let L := monus N H
  let p := commonClock q J k
  let U := unit (succ k)
  let D := H*pw A d
  have hU : Γ ⊢[PRAAx] le one U := unit_positive (succ k)
  have hpos : Γ ⊢[PRAAx] le one H := le_trans (Common.one_le_succ _) hH
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hpos (pw_one_le ha d)
  have hN : Γ ⊢[PRAAx] N ≐ H+L := eq_add_of_le hShort
  have eA : Γ ⊢[PRAAx] succ A+two ≐ anchor J := (anchor_decomposition J).eqSymm
  have large : Γ ⊢[PRAAx] evaluate (table q (H+L) p (succ A+two) d) z ≐ evaluate (atSchedule q J k) z := by
    change Γ ⊢[PRAAx] evaluate (table q (H+L) p (succ A+two) d) z ≐ evaluate (table q N p (anchor J) d) z
    ipra_congr (evaluate (table (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) : PTm 6)
      with [.eqRefl q,hN.eqSymm,.eqRefl p,eA,.eqRefl d,.eqRefl z]
  have small : Γ ⊢[PRAAx] evaluate (table q H p (succ A+two) d) z ≐ evaluate (table q H p (anchor J) d) z := by
    ipra_congr (evaluate (table (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) : PTm 6)
      with [.eqRefl q,.eqRefl H,.eqRefl p,eA,.eqRefl d,.eqRefl z]
  have cut := distance_congr large small (.eqRefl _) (.eqRefl _)
    (table_cutoff_distance q H L p A V d z hq hpos ha hAV hc hz)
  have cut' := distance_radius_mono _ _ _ _ one U hD hU
    (le_congr (.eqRefl _) (one_mul D).eqSymm (required_cutoff_paid q J k V H ha hH)) cut
  have orig := distance_symmetric _ _ _ _ hU (scheduled_retimed_error q J k z hq hquery)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU orig cut')

/-- At a query inside the original report radius, the computed
shorter cutoff always lies within the original schedule. -/
theorem original_against_computed_shorter (q J k V z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] le one (reducedAnchor J))
    (hAV : Γ ⊢[PRAAx] le (reducedAnchor J) V) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z V one) (hV : Γ ⊢[PRAAx] le V (succ (anchor J))) :
    Γ ⊢[PRAAx] distanceBounded (principalValue q J k z)
      (evaluate (table q (requiredCutoff q J k V) (commonClock q J k) (anchor J) (pred (termCountFor q J k))) z)
      (retimingCost (anchor J)+two) (unit (succ k)) :=
  original_against_shorter q J k V (requiredCutoff q J k V) z hq ha hAV hc hz
    (GaussianCoefficientNameBounds.bounded_radius_mono_one hV hz) (le_refl _)
    (required_cutoff_le_original q J k V ha hV)

/-- Only rows below the paid shorter cutoff are needed to compare
the raw sample to the original scheduled principal observation. -/
theorem raw_against_original_at_shorter (q J k V H K p a b tpos tneg den z E D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] le one (reducedAnchor J))
    (hAV : Γ ⊢[PRAAx] le (reducedAnchor J) V) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z V one) (hV : Γ ⊢[PRAAx] le V (succ (anchor J)))
    (hH : Γ ⊢[PRAAx] le (requiredCutoff q J k V) H)
    (hShort : Γ ⊢[PRAAx] le H (cutoff J (coefficientPrecisionFor q J k)))
    (hdegree : Γ ⊢[PRAAx] le one (pred (termCountFor q J k))) (hD : Γ ⊢[PRAAx] le one D)
    (hfull : Γ ⊢[PRAAx] weightRows H K p a b tpos tneg den (anchor J) (commonClock q J k)
      (pred (termCountFor q J k)) z E D)
    (hprev : Γ ⊢[PRAAx] weightRows H K p a b tpos tneg den (anchor J) (commonClock q J k)
      (pred (pred (termCountFor q J k))) z E D)
    (hpay : Γ ⊢[PRAAx] le (rowCost H (anchor J) (succ (anchor J)) E*unit (succ k)) D) :
    Γ ⊢[PRAAx] distanceBounded (rawCorrected H q K p a b tpos tneg den (anchor J) z)
      (principalValue q J k z) (retimingCost (anchor J)+num 3) (unit (succ k)) := by
  let U := unit (succ k)
  have hU : Γ ⊢[PRAAx] le one U := unit_positive (succ k)
  have hpos : Γ ⊢[PRAAx] le one H := le_trans (Common.one_le_succ _) hH
  have hz' := GaussianCoefficientNameBounds.bounded_radius_mono_one hV hz
  have comparison := raw_against_shared_table H q K p a b tpos tneg den (anchor J) (commonClock q J k)
    (pred (termCountFor q J k)) z (succ (anchor J)) E D (Common.pos_of_one_le hq) hpos hdegree hD hz' hfull hprev
  have paid := distance_radius_mono _ _ _ _ one U hD hU (le_congr (.eqRefl _) (one_mul D).eqSymm hpay) comparison
  have schedule := distance_symmetric _ _ _ _ hU (original_against_shorter q J k V H z hq ha hAV hc hz hz' hH hShort)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU paid schedule)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorOriginalCutoff
