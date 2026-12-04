import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonPoleTable
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerExpansion

/-! The shared-clock pole-corrected principal polynomial is the finite
regularized Dirichlet fold with two adjacent Taylor lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCommonFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qadd qmul qzero qmul_canonical canonical_congr evaluate hornerF)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalReciprocal (power power_succ)
open GaussianReciprocalHorner (qadd_zero_right qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalFiniteSum (sum sum_singleton add_shuffle)
open GaussianEuclideanPolynomialMajorant (entryBody entry_at horner_sum)
open GaussianRationalPowerExpansion (terms terms_lookup terms_length power_expansion)
open GaussianRationalPolynomialExponential (scalarBody scalarSum scalar_body_at)
open RetainedTaylorAnchorFold (reciprocal)
open RetainedTaylorFiniteExponential (cell weight_times_power)
open RetainedExponentialFoldComparison (finiteWeight)
open GaussianRationalFubini (columnSumBody)
open QuarticTaylorCoefficientProgram (negativeLog)
open PrincipalTaylorCommonHead (sharedData finiteHead finite_head_eq degree_row)
open PrincipalTaylorCommonClock (commonCoefficient)
open PrincipalTaylorPoleCorrection (boundaryValue boundaryCoefficient mean)
open PrincipalTaylorCommonPoleTable (table table_length lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def headColumns (q N p a z m : PTm n) : PTm n :=
  sum (columnSumBody cell) m (pairT N (sharedData q p a z))

ipra_subst headColumns

private def powerInput (N p z : PTm n) : PTm n := qmul (negativeLog p N) z
private def boundaryScale (q N a : PTm n) : PTm n := qmul (mean q) (qmul (radiusPoint N one) (reciprocal a N))
private def linearScale (a : PTm n) : PTm n := radiusPoint (monus a one) one

ipra_subst powerInput [QuarticTaylorCoefficientProgram.subst_negativeLog]
ipra_subst boundaryScale [PrincipalTaylorPoleCorrection.subst_mean,GaussianDominantPairAlgebra.subst_radiusPoint,
  RetainedTaylorAnchorFold.subst_reciprocal]
ipra_subst linearScale [GaussianDominantPairAlgebra.subst_radiusPoint]

private theorem comm_add (x y c : PTm n) :
    Γ ⊢[PRAAx] qmul (qadd x y) c ≐ qadd (qmul x c) (qmul y c) :=
  (qmul_commutative _ _).eqTrans
    ((qmul_add _ _ _).eqTrans (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))

theorem shift_zero (N p q a z : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul (radiusPoint (monus one (eqb zero zero)) one)
      (PrincipalTaylorCoefficientProgram.coefficient N p q a (monus zero one))) (power z zero) ≐ qzero := by
  have h := Common.eqb_compl_zero_of_eq (Γ := Γ) (.eqRefl (zero : PTm n))
  exact (qmul_congr ((qmul_congr (radius_congr h (.eqRefl _)) (.eqRefl _)).eqTrans
    (qmul_zero_left _)) (.eqRefl _)).eqTrans (qmul_zero_left _)

theorem shift_succ (q N p a z i : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] qmul (qmul (radiusPoint (monus one (eqb (succ i) zero)) one)
      (PrincipalTaylorCoefficientProgram.coefficient N p q a (monus (succ i) one))) (power z (succ i)) ≐
      qmul z (inst2 (columnSumBody cell) i (pairT N (sharedData q p a z))) := by
  let C := PrincipalTaylorCoefficientProgram.coefficient N p q a i
  have e : Γ ⊢[PRAAx] eqb (succ i) zero ≐ zero := eqb_of_ne (.impI (succ_ne_zero' _ Prf.hyp0))
  have idx := (succ_monus_succ (Γ := Γ) i zero).eqTrans (monus_zero i)
  have prev : Γ ⊢[PRAAx] PrincipalTaylorCoefficientProgram.coefficient N p q a (monus (succ i) one) ≐ C := by
    ipra_congr (PrincipalTaylorCoefficientProgram.coefficient (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl N,.eqRefl p,.eqRefl q,.eqRefl a,idx]
  have cCan : Γ ⊢[PRAAx] GaussianRationalHorner.canonical C := GaussianRationalFiniteSum.sum_canonical _ _ _
  have guard : Γ ⊢[PRAAx] radiusPoint (monus one (eqb (succ i) zero)) one ≐ qone :=
    radius_congr ((congrMonus (.eqRefl one) e).eqTrans (monus_zero one)) (.eqRefl _)
  exact (qmul_congr ((qmul_congr guard prev).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_one_right C cCan))) (power_succ z i)).eqTrans
      ((qmul_associative _ _ _).eqSymm.eqTrans ((qmul_commutative _ _).eqTrans
        (qmul_congr (.eqRefl z) (degree_row q N p a z i hq).eqSymm)))

private theorem pole_row (q N p a z i : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] qmul (boundaryCoefficient q N p a i) (power z i) ≐
      qmul (boundaryScale q N a) (inst2 scalarBody i (powerInput N p z)) := by
  let W := NonprincipalTaylorWeightBounds.weight p a i N
  let B := mean q
  let C := radiusPoint N one
  let e := power z i
  have t := weight_times_power p a N i z hN
  have row : Γ ⊢[PRAAx] qmul (GaussianRationalPolynomialExponential.inverseFactorial i)
      (power (powerInput N p z) i) ≐ inst2 scalarBody i (powerInput N p z) := by
    rw [scalar_body_at]
    exact .eqRefl _
  exact (qmul_associative B (qmul C W) e).eqTrans ((qmul_congr (.eqRefl _)
    ((qmul_associative C W e).eqTrans (qmul_congr (.eqRefl _) t))).eqTrans
      ((qmul_congr (.eqRefl _) (qmul_associative C (reciprocal a N) _).eqSymm).eqTrans
        ((qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr (.eqRefl _) row))))

theorem table_weighted_row (q N p a d z i : PTm n) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] inst2 entryBody i (terms (table q N p a d) d z) ≐
      qmul (commonCoefficient q N p a i) (power z i) := by
  let T := table q N p a d
  let r := monus d i
  have rd : Γ ⊢[PRAAx] le r d := Common.monus_le_self d i
  have e := GaussianRationalMonicReconstruction.complement d i hi
  have coeff : Γ ⊢[PRAAx] entry T r ≐ commonCoefficient q N p a i := by
    refine (lookup q N p a d r rd).eqTrans ?_
    ipra_congr (commonCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q,.eqRefl N,.eqRefl p,.eqRefl a,e]
  exact (entry_at _ i).eqTrans ((terms_lookup T d z i hi).eqTrans (qmul_congr coeff (.eqRefl _)))

private theorem row_components (q N p a z i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] qmul (commonCoefficient q N p a i) (power z i) ≐
      qadd (qadd
        (qmul (linearScale a) (inst2 (columnSumBody cell) i (pairT N (sharedData q p a z))))
        (qmul (qmul (radiusPoint (monus one (eqb i zero)) one)
          (PrincipalTaylorCoefficientProgram.coefficient N p q a (monus i one))) (power z i)))
        (qmul (boundaryScale q N a) (inst2 scalarBody i (powerInput N p z))) :=
  (comm_add _ _ _).eqTrans (qadd_congr
    ((comm_add _ _ _).eqTrans (qadd_congr
      ((qmul_associative _ _ _).eqTrans (qmul_congr (.eqRefl _) (degree_row q N p a z i hq).eqSymm))
      (.eqRefl _))) (pole_row q N p a z i hN))

private def foldLaw (q N p a d z i : PTm n) : Fm PTm n :=
  sum entryBody (succ i) (terms (table q N p a d) d z) ≐
    qadd (qadd (qmul (linearScale a) (headColumns q N p a z (succ i)))
      (qmul z (headColumns q N p a z i)))
      (qmul (boundaryScale q N a) (scalarSum (powerInput N p z) i))

ipra_subst foldLaw [GaussianRationalPowerExpansion.subst_terms,GaussianRationalPolynomialExponential.scalarSum]

private theorem fold_base (q N p a d z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] foldLaw q N p a d z zero := by
  let x := pairT N (sharedData q p a z)
  let u := powerInput N p z
  let v := inst2 (columnSumBody cell) zero x
  have t := (table_weighted_row q N p a d z zero (zero_le _)).eqTrans (row_components q N p a z zero hq hN)
  have scalarCanon : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (inst2 scalarBody zero u) := by
    rw [scalar_body_at]
    exact qmul_canonical _ _
  have hscalar : Γ ⊢[PRAAx] inst2 scalarBody zero u ≐ scalarSum u zero :=
    (GaussianRationalFiniteSum.sum_singleton scalarBody u (.eqRefl _) scalarCanon).eqSymm
  have hz : Γ ⊢[PRAAx] qmul z (headColumns q N p a z zero) ≐ qzero :=
    (qmul_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_zero _ _)).eqTrans (qmul_zero_right _)
  have readRight := qadd_congr (qadd_congr (.eqRefl (qmul (linearScale a) v))
    ((shift_zero N p q a z).eqTrans hz.eqSymm))
    (qmul_congr (.eqRefl (boundaryScale q N a)) hscalar)
  have lhs := (GaussianRationalFiniteSum.sum_succ entryBody zero (terms (table q N p a d) d z)).eqTrans
    ((qadd_congr (GaussianRationalFiniteSum.sum_zero _ _) t).eqTrans
      (GaussianRationalSyntheticDivision.qzero_add _ (GaussianRationalHorner.qadd_canonical _ _)))
  have head1 : Γ ⊢[PRAAx] headColumns q N p a z one ≐ qadd qzero v :=
    (GaussianRationalFiniteSum.sum_succ (columnSumBody cell) zero x).eqTrans
      (qadd_congr (GaussianRationalFiniteSum.sum_zero _ _) (.eqRefl _))
  have hv := canonical_congr (degree_row q N p a z zero hq) (qmul_canonical _ _)
  exact lhs.eqTrans (readRight.eqTrans (qadd_congr
    (qadd_congr (qmul_congr (.eqRefl _) ((head1.eqTrans (GaussianRationalSyntheticDivision.qzero_add _ hv)).eqSymm))
      (.eqRefl _)) (.eqRefl _)))

private theorem fold_step (q N p a d z i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hN : Γ ⊢[PRAAx] le one N)
    (hi : Γ ⊢[PRAAx] lt i d) (ih : Γ ⊢[PRAAx] foldLaw q N p a d z i) :
    Γ ⊢[PRAAx] foldLaw q N p a d z (succ i) := by
  let f := columnSumBody cell
  let x := pairT N (sharedData q p a z)
  let A := linearScale a
  let B := boundaryScale q N a
  let u := powerInput N p z
  have row := (table_weighted_row q N p a d z (succ i) hi).eqTrans
    ((row_components q N p a z (succ i) hq hN).eqTrans
      (qadd_congr (qadd_congr (.eqRefl _) (shift_succ q N p a z i hq)) (.eqRefl _)))
  have first := (qmul_add (Γ := Γ) A _ _).eqSymm.eqTrans
    (qmul_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_succ f (succ i) x).eqSymm)
  have second := (qmul_add (Γ := Γ) z _ _).eqSymm.eqTrans
    (qmul_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_succ f i x).eqSymm)
  have third := (qmul_add (Γ := Γ) B _ _).eqSymm.eqTrans
    (qmul_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_succ scalarBody (succ i) u).eqSymm)
  exact (GaussianRationalFiniteSum.sum_succ entryBody (succ i) (terms (table q N p a d) d z)).eqTrans
    ((qadd_congr ih row).eqTrans ((add_shuffle _ _ _ _).eqTrans
      ((qadd_congr (add_shuffle _ _ _ _) (.eqRefl _)).eqTrans
        (qadd_congr (qadd_congr first second) third))))

theorem evaluate_shared (q N p a d z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] evaluate (table q N p a d) z ≐
      qadd (qadd (qmul (linearScale a) (finiteHead q N p a z d))
        (qmul z (headColumns q N p a z d)))
        (boundaryValue q N (finiteWeight a p d z N)) := by
  let sh (t : PTm n) := Syn.shift t
  let P := foldLaw (sh q) (sh N) (sh p) (sh a) (sh d) (sh z) (var 0)
  have qs : Γ.map Fm.shift ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
    simpa only [sh,Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift
  have result : Γ ⊢[PRAAx] P.subst (Syn.inst d) := by
    refine qfIndUpTo d trivial ?_ ?_
    · ipra_ind_simp [P,sh,subst_foldLaw,Syn.subst_inst_shift]
      exact fold_base q N p a d z hq hN
    · ipra_ind_simp [P,sh,subst_foldLaw,subst_repl_shift]
      exact .impI (fold_step _ _ _ _ _ _ _ qs.wk.wk (Order.shift_one_le hN).wk.wk Prf.hyp0 Prf.hyp1)
  have hd : Γ ⊢[PRAAx] foldLaw q N p a d z d := by
    ipra_simpa_inst [P,sh,subst_foldLaw] using result
  let T := table q N p a d
  let E := terms T d z
  have powerEval : Γ ⊢[PRAAx] evaluate T z ≐ sum entryBody (succ d) E :=
    (power_expansion T d z (table_length q N p a d)).eqTrans
      ((congrAp3 hornerF (terms_length T d z) (.eqRefl _) (.eqRefl _)).eqTrans (horner_sum _ _))
  have b : Γ ⊢[PRAAx] qmul (boundaryScale q N a) (scalarSum (powerInput N p z) d) ≐
      boundaryValue q N (finiteWeight a p d z N) :=
    (qmul_associative _ _ _).eqTrans (qmul_congr (.eqRefl _) (qmul_associative _ _ _))
  exact powerEval.eqTrans (hd.eqTrans (qadd_congr (qadd_congr
    (qmul_congr (.eqRefl _) (finite_head_eq q N p a z d).eqSymm) (.eqRefl _)) b))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCommonFold
