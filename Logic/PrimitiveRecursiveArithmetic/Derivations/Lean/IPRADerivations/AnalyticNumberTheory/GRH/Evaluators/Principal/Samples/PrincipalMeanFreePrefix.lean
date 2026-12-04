import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreeTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorSharedObservation

/-! The literal principal prefix decomposes into its mean-free
periodic part and the same residue density times a single
unrestricted, pole-corrected finite sum. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalMeanFreePrefix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt' gcd_rem)
open GaussianRationalHorner (qzero qadd qmul qmul_canonical ofGaussian_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qmul_zero_right qmul_zero_left qzero_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianReciprocalHorner (qmul_associative qadd_commutative qadd_zero_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalFiniteSum (sum add_shuffle)
open GaussianDominantPairAlgebra (radiusPoint)
open ComplexQuarticAbel (phaseBody)
open ComplexQuarticShellTail (phase_at)
open ComplexQuarticVariation (weightedPhase)
open PrincipalTaylorCommonHead (unitSample unitTable unit_table_at)
open PrincipalMeanFreeTable (centeredTable centered_entry subst_centeredTable centered_cycle_zero)
open PrincipalTaylorPoleCorrection (mean boundaryValue)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorSharedObservation (rawCorrected)
open CorrectedCharacterScheduledTail (tableData subst_tableData body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def plainHead (H K p a b tpos tneg den : PTm n) : PTm n :=
  sum phaseBody H (ComplexQuarticEvaluator.data K p zero a b tpos tneg den)

def centeredHead (H q K p a b tpos tneg den : PTm n) : PTm n :=
  sum CorrectedCharacterWeightedTail.body H (tableData (centeredTable q) q K p a b tpos tneg den)

ipra_subst plainHead [ComplexQuarticEvaluator.subst_data]
ipra_subst centeredHead [subst_tableData,subst_centeredTable]

/-- Modulus one has no mean-free part in the actual centered prefix. -/
theorem centered_modulus_one (H K p a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] centeredHead H one K p a b tpos tneg den ≐ qzero := by
  let f := CorrectedCharacterWeightedTail.body
  let g := GaussianRationalRiemannRefinement.constantBody
  let T : PTm n := centeredTable one
  let x := tableData T one K p a b tpos tneg den
  have rows : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual f g H x qzero := by
    refine .allI (.impI ?_)
    let s (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let Δ := lt i (s H) :: Γ.map Fm.shift
    let V : PTm (n+1) := centeredTable one
    have first : Δ ⊢[PRAAx] entry V zero ≐
        qsub (unitSample one zero) (mean one) := centered_entry one zero (zero_lt_succ zero)
    have can := GaussianRationalHorner.canonical_congr first
      (GaussianRationalMetric.qsub_canonical _ _)
    have singleton := GaussianRationalFiniteSum.sum_singleton CharacterMeanZeroTable.rowBody V
      (by simpa only [CharacterMeanZeroTable.row_body_at] using
        (Prf.eqRefl (entry V zero) : Δ ⊢[PRAAx] entry V zero ≐ entry V zero)) can
    have zeroEntry := singleton.eqSymm.eqTrans (centered_cycle_zero (Γ := Δ) one (le_refl one))
    have remEq := LeanProofs.IPRA.AnalyticNumberTheory.Euler.rem_one (Γ := Δ) (succ i)
    have row := (body_at (Γ := Δ) V one (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) i).eqTrans
      ((qmul_congr
        ((LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (.eqRefl V) remEq).eqTrans zeroEntry) (.eqRefl _)).eqTrans
        (qmul_zero_left _))
    simpa only [f,g,x,T,V,s,i,Δ,one,Syn.shift,subst_tableData,subst_centeredTable,
      GaussianRationalHorner.subst_qzero,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,
      GaussianRationalRiemannRefinement.constant_entry] using row
  exact (GaussianRationalFiniteSum.sum_congr_bounded f g H x qzero rows).eqTrans
    ((GaussianRationalRiemannRefinement.constant_sum qzero H).eqTrans
      ((GaussianRationalNaturalScale.natScale_as_product H qzero).eqTrans (qmul_zero_right _)))

private theorem centered_row (q K p a b tpos tneg den i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] inst2 CorrectedCharacterWeightedTail.body i (tableData (centeredTable q) q K p a b tpos tneg den) ≐
      qmul (qsub (unitSample q (succ i)) (mean q)) (weightedPhase K p a b tpos tneg den (succ i)) := by
  let m := succ i
  have e : Γ ⊢[PRAAx] unitSample q (rem m q) ≐ unitSample q m :=
    GaussianDominantPairAlgebra.radius_congr (Common.congrEqb (gcd_rem hq m) (.eqRefl _)) (.eqRefl _)
  exact (body_at (centeredTable q) q K p a b tpos tneg den i).eqTrans
    (qmul_congr ((centered_entry q (rem m q) (rem_lt' hq m)).eqTrans (qsub_congr e (.eqRefl _))) (.eqRefl _))

private theorem sum_factor (u v w : PTm n) :
    Γ ⊢[PRAAx] qmul (qadd u v) w ≐ qadd (qmul u w) (qmul v w) :=
  (qmul_commutative _ _).eqTrans
    ((qmul_add _ _ _).eqTrans (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))

private theorem row_split (q K p a b tpos tneg den i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] inst2 CorrectedCharacterWeightedTail.body i (tableData (unitTable q) q K p a b tpos tneg den) ≐
      qadd (inst2 CorrectedCharacterWeightedTail.body i (tableData (centeredTable q) q K p a b tpos tneg den))
        (qmul (mean q) (inst2 phaseBody i (ComplexQuarticEvaluator.data K p zero a b tpos tneg den))) := by
  let W := weightedPhase K p a b tpos tneg den (succ i)
  let U := unitSample q (succ i)
  let M := mean q
  have can : Γ ⊢[PRAAx] GaussianRationalHorner.canonical U := ofGaussian_canonical _ _ (le_refl _)
  have e : Γ ⊢[PRAAx] qadd (qsub U M) M ≐ U :=
    (qadd_commutative _ _).eqTrans (add_sub_right M U can)
  exact (body_at (unitTable q) q K p a b tpos tneg den i).eqTrans
    ((qmul_congr ((unit_table_at q (succ i) hq).eqTrans e.eqSymm) (.eqRefl W)).eqTrans
      ((sum_factor _ _ _).eqTrans
        (qadd_congr (centered_row q K p a b tpos tneg den i hq).eqSymm
          (qmul_congr (.eqRefl M) (phase_at i K p zero a b tpos tneg den).eqSymm))))

private def splitLaw (q K p a b tpos tneg den m : PTm n) : Fm PTm n :=
  rawHead m q K p a b tpos tneg den ≐
    qadd (centeredHead m q K p a b tpos tneg den) (qmul (mean q) (plainHead m K p a b tpos tneg den))

ipra_subst splitLaw [PrincipalTaylorCommonRowError.subst_rawHead,PrincipalTaylorPoleCorrection.subst_mean]

private theorem split_step (q K p a b tpos tneg den m : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ih : Γ ⊢[PRAAx] splitLaw q K p a b tpos tneg den m) :
    Γ ⊢[PRAAx] splitLaw q K p a b tpos tneg den (succ m) := by
  let f := CorrectedCharacterWeightedTail.body
  let x := tableData (unitTable q) q K p a b tpos tneg den
  let y := tableData (centeredTable q) q K p a b tpos tneg den
  let z := ComplexQuarticEvaluator.data K p zero a b tpos tneg den
  exact (GaussianRationalFiniteSum.sum_succ f m x).eqTrans
    ((qadd_congr ih (row_split q K p a b tpos tneg den m hq)).eqTrans
      ((add_shuffle _ _ _ _).eqTrans (qadd_congr (GaussianRationalFiniteSum.sum_succ f m y).eqSymm
        ((qmul_add _ _ _).eqSymm.eqTrans
          (qmul_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_succ phaseBody m z).eqSymm)))))

/-- Exact density subtraction for the actual weighted principal head
at every cutoff, including a cutoff that ends within one period. -/
theorem raw_head_split (q K p a b tpos tneg den H : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] rawHead H q K p a b tpos tneg den ≐
      qadd (centeredHead H q K p a b tpos tneg den) (qmul (mean q) (plainHead H K p a b tpos tneg den)) := by
  let sh (t : PTm n) := Syn.shift t
  have hqs : Γ.map Fm.shift ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
    simpa only [sh,Fm.shift,Fm.subst_eq,Syn.shift,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift
  have all : Γ ⊢[PRAAx] Fm.all (splitLaw (sh q) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (var 0)) := by
    ipra_qfind [sh,subst_splitLaw]
    · exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans
        ((qadd_zero_right qzero qzero_canonical).eqSymm.eqTrans
          (qadd_congr (GaussianRationalFiniteSum.sum_zero _ _).eqSymm
            (((qmul_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_zero _ _)).eqTrans
              (qmul_zero_right _)).eqSymm)))
    · exact split_step _ _ _ _ _ _ _ _ _ hqs.wk Prf.hyp0
  change Γ ⊢[PRAAx] splitLaw q K p a b tpos tneg den H
  ipra_simpa_inst [sh,subst_splitLaw] using all.allE H

def regularizingFactor (A z : PTm n) : PTm n := qadd (radiusPoint (monus A one) one) z

def baseRegularized (H K p a b tpos tneg den A z : PTm n) : PTm n :=
  qadd (qmul (regularizingFactor A z) (plainHead H K p a b tpos tneg den))
    (qmul (radiusPoint H one) (weightedPhase K p a b tpos tneg den H))

private theorem commute_factor (x y z : PTm n) :
    Γ ⊢[PRAAx] qmul x (qmul y z) ≐ qmul y (qmul x z) :=
  (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _))

/-- At the original chart and cutoff, pole correction of the principal
fold is the mean-free contribution plus the density times one
unrestricted regularized fold. -/
theorem regularized_split (q H K p a b tpos tneg den A z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] rawCorrected H q K p a b tpos tneg den A z ≐
      qadd (qmul (regularizingFactor A z) (centeredHead H q K p a b tpos tneg den))
        (qmul (mean q) (baseRegularized H K p a b tpos tneg den A z)) := by
  let C := regularizingFactor A z
  let W := plainHead H K p a b tpos tneg den
  have split := (qmul_congr (.eqRefl C) (raw_head_split q K p a b tpos tneg den H hq)).eqTrans
    ((qmul_add _ _ _).eqTrans (qadd_congr (.eqRefl _) (commute_factor C (mean q) W)))
  exact (qadd_congr (sum_factor _ _ _).eqSymm (.eqRefl _)).eqTrans
    ((qadd_congr split (.eqRefl _)).eqTrans
      ((GaussianRationalSumAlgebra.qadd_associative _ _ _).eqTrans
        (qadd_congr (.eqRefl _) (qmul_add _ _ _).eqSymm)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalMeanFreePrefix
