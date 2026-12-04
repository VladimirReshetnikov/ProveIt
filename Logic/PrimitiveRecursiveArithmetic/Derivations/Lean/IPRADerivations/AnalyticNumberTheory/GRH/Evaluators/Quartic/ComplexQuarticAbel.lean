import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticVariation

/-!
# Abel summation for the literal complex quartic evaluator

The difference of two finite evaluations is the sum of the weighted phase
drops against the actual partial sums of the character, with one boundary
term at the right edge.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticAbel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (ofGaussian qzero qadd qmul qmul_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qzero_add)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open ComplexQuarticVariation (weightedPhase)
open ComplexQuarticEvaluator (classCode finiteValue)

variable {k : Nat} {Γ : List (Fm PTm k)}

def productBody (c g : PTm 2) : PTm 2 := qmul c g

def dropBody (c g : PTm 2) : PTm 2 :=
  qmul (sum c (succ (var 0)) (var 1)) (qsub g (inst2 g (succ (var 0)) (var 1)))

@[simp] private theorem product_at (c g : PTm 2) (i x : PTm k) :
    inst2 (productBody c g) i x = qmul (inst2 c i x) (inst2 g i x) := by simp [productBody, inst2]

@[simp] theorem drop_at (c g : PTm 2) (i x : PTm k) : inst2 (dropBody c g) i x =
    qmul (sum c (succ i) x) (qsub (inst2 g i x) (inst2 g (succ i) x)) := by
  change Syn.subst ![i,x] (dropBody c g) = _
  simp only [dropBody, GaussianRationalHorner.subst_qmul, GaussianRationalFiniteSum.subst_sum,
    GaussianRationalMetric.subst_qsub, subst_inst2, ConciseIPRA.PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

private def identity (c g : PTm 2) (x N : PTm k) : Fm PTm k :=
  sum (productBody c g) N x ≐ qadd (qmul (sum c N x) (inst2 g N x)) (sum (dropBody c g) N x)

ipra_subst identity [subst_inst2, GaussianRationalFiniteSum.subst_sum]

private theorem interchange (a b c : PTm k) : Γ ⊢[PRAAx] qadd (qadd a b) c ≐ qadd (qadd a c) b :=
  (qadd_associative _ _ _).eqTrans
    ((qadd_congr (.eqRefl _) (qadd_commutative _ _)).eqTrans (qadd_associative _ _ _).eqSymm)

private theorem difference_recover (a b c : PTm k) : Γ ⊢[PRAAx]
    qadd (qmul a c) (qmul a (qsub b c)) ≐ qmul a b := by
  let v := qmul a c
  let w := qmul a b
  have product : Γ ⊢[PRAAx] qmul a (qsub b c) ≐ qsub w v :=
    (GaussianRationalRoundedPower.multiplication_difference a b c).eqSymm
  have vz : Γ ⊢[PRAAx] qsub v qzero ≐ v := GaussianRationalReconstruction.qsub_zero_right _ (qmul_canonical _ _)
  have wz : Γ ⊢[PRAAx] qsub w qzero ≐ w := GaussianRationalReconstruction.qsub_zero_right _ (qmul_canonical _ _)
  exact (qadd_congr vz.eqSymm product).eqTrans ((qadd_commutative _ _).eqTrans
    ((GaussianReconstructionRoots.difference_chain w v qzero).eqTrans wz))

private theorem right_distribute (a b c : PTm k) : Γ ⊢[PRAAx]
    qmul (qadd a b) c ≐ qadd (qmul a c) (qmul b c) :=
  (qmul_commutative _ _).eqTrans ((GaussianRationalCoefficientScaling.qmul_add _ _ _).eqTrans
    (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))

private theorem identity_zero (c g : PTm 2) (x : PTm k) : Γ ⊢[PRAAx] identity c g x zero := by
  unfold identity
  refine (GaussianRationalFiniteSum.sum_zero (productBody c g) x).eqTrans ?_
  exact ((qadd_congr ((qmul_congr (GaussianRationalFiniteSum.sum_zero _ _) (.eqRefl _)).eqTrans (qmul_zero_left _)) (GaussianRationalFiniteSum.sum_zero _ _)).eqTrans
    (qzero_add _ GaussianRationalSyntheticDivision.qzero_canonical)).eqSymm

private theorem identity_step (c g : PTm 2) (x N : PTm k) (ih : Γ ⊢[PRAAx] identity c g x N) :
    Γ ⊢[PRAAx] identity c g x (succ N) := by
  unfold identity at ih ⊢
  let A := sum c N x
  let B := sum c (succ N) x
  let v := inst2 g N x
  let w := inst2 g (succ N) x
  let C := sum (dropBody c g) N x
  have next : Γ ⊢[PRAAx] qadd (qmul A v) (qmul (inst2 c N x) v) ≐ qmul B v :=
    (right_distribute _ _ _).eqSymm.eqTrans (qmul_congr (GaussianRationalFiniteSum.sum_succ c N x).eqSymm (.eqRefl _))
  have dropped : Γ ⊢[PRAAx] qadd C (qmul B (qsub v w)) ≐ sum (dropBody c g) (succ N) x :=
    by simpa only [drop_at] using (GaussianRationalFiniteSum.sum_succ (Γ := Γ) (dropBody c g) N x).eqSymm
  exact (GaussianRationalFiniteSum.sum_succ (productBody c g) N x).eqTrans ((qadd_congr ih (by rw [product_at]; exact .eqRefl _)).eqTrans
    ((interchange _ _ _).eqTrans ((qadd_congr next (.eqRefl _)).eqTrans
      ((qadd_congr (difference_recover B v w).eqSymm (.eqRefl _)).eqTrans
        ((interchange _ _ _).eqTrans ((qadd_associative _ _ _).eqTrans (qadd_congr (.eqRefl _) dropped)))))))

private theorem finite_abel (c g : PTm 2) (x N : PTm k) : Γ ⊢[PRAAx] identity c g x N := by
  have all : Γ ⊢[PRAAx] .all (identity c g (Syn.shift x) (var 0)) := by
    ipra_qfind [subst_identity]
    · exact identity_zero c g x
    · exact identity_step c g _ _ Prf.hyp0
  simpa only [subst_identity,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE N

/-- Finite summation by parts of the actual Gaussian rational folds. -/
theorem finite_abel_eq (c g : PTm 2) (x N : PTm k) : Γ ⊢[PRAAx]
    sum (productBody c g) N x ≐
      qadd (qmul (sum c N x) (inst2 g N x)) (sum (dropBody c g) N x) :=
  finite_abel c g x N

/-- The exact character term read from the original evaluator data. -/
def classBody : PTm 2 := ofGaussian (classCode (sndT (fstT (fstT (var 1)))) (succ (var 0))) one

/-- The weighted phase term, using the evaluator's original parameter layout. -/
def phaseBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  weightedPhase (fstT (fstT x)) (fstT (fstT y)) (fstT (sndT x)) (sndT (sndT x))
    (fstT (sndT y)) (sndT (sndT y)) (sndT (fstT y)) (succ (var 0))

private theorem factor_body_at (i x : PTm k) : Γ ⊢[PRAAx]
    inst2 ComplexQuarticEvaluator.body i x ≐ qmul (inst2 classBody i x) (inst2 phaseBody i x) := by
  simp only [inst2, ComplexQuarticEvaluator.body, classBody, phaseBody, ComplexQuarticEvaluator.subst_summand,
    ComplexQuarticEvaluator.subst_classCode, ComplexQuarticVariation.subst_weightedPhase, GaussianRationalHorner.subst_ofGaussian,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, one]
  exact ComplexQuarticVariation.summand_factor _ _ _ _ _ _ _ _ _

private theorem offset_at (f : PTm 2) (i start x : PTm k) : Γ ⊢[PRAAx]
    inst2 (offB f) i (pairT start x) ≐ inst2 f (start+i) x := by
  rw [inst2_offB]
  exact congrInst2 f (congrAdd (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)

/-- The character prefix at an arbitrary offset in the evaluator. -/
def characterWindow (L y : PTm k) : PTm k := sum (offB classBody) L y

/-- The sum of the actual phase drops weighted by the corresponding character prefixes. -/
def variationWindow (L y : PTm k) : PTm k := sum (dropBody (offB classBody) (offB phaseBody)) L y

/-- The finite difference of two actual complex evaluator prefixes satisfies Abel's identity. -/
theorem window_abel (start L K p m a b tpos tneg den : PTm k) :
    let x := ComplexQuarticEvaluator.data K p m a b tpos tneg den
    let y := pairT start x
    Γ ⊢[PRAAx] qsub (finiteValue (start+L) K p m a b tpos tneg den) (finiteValue start K p m a b tpos tneg den) ≐
      qadd (qmul (characterWindow L y) (inst2 (offB phaseBody) L y)) (variationWindow L y) := by
  dsimp only
  let x := ComplexQuarticEvaluator.data K p m a b tpos tneg den
  let y := pairT start x
  have spl := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) ComplexQuarticEvaluator.body start L x
  have lift : Γ ⊢[PRAAx] sum (offB ComplexQuarticEvaluator.body) L y ≐
      sum (productBody (offB classBody) (offB phaseBody)) L y := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simp only [Syn.shift, y, x, subst_pairT, ComplexQuarticEvaluator.subst_data]
    rw [product_at]
    exact ((offset_at _ _ _ _).eqTrans (factor_body_at _ _)).eqTrans
      (qmul_congr (offset_at _ _ _ _).eqSymm (offset_at _ _ _ _).eqSymm)
  exact ((GaussianRationalSyntheticDivision.qsub_congr spl (.eqRefl _)).eqTrans
    (GaussianRationalSyntheticDivision.qadd_sub_cancel _ _ (sum_canonical _ _ _))).eqTrans
    (lift.eqTrans (finite_abel _ _ y L))

/-- A complete character window with exact zero mean has no boundary contribution. -/
theorem window_abel_zero_boundary (start L K p m a b tpos tneg den : PTm k)
    (h : Γ ⊢[PRAAx] characterWindow L (pairT start (ComplexQuarticEvaluator.data K p m a b tpos tneg den)) ≐ qzero) :
    Γ ⊢[PRAAx] qsub (finiteValue (start+L) K p m a b tpos tneg den) (finiteValue start K p m a b tpos tneg den) ≐
      variationWindow L (pairT start (ComplexQuarticEvaluator.data K p m a b tpos tneg den)) :=
  (window_abel _ _ _ _ _ _ _ _ _ _).eqTrans
    ((qadd_congr ((qmul_congr h (.eqRefl _)).eqTrans (qmul_zero_left _)) (.eqRefl _)).eqTrans
      (qzero_add _ (sum_canonical _ _ _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticAbel
