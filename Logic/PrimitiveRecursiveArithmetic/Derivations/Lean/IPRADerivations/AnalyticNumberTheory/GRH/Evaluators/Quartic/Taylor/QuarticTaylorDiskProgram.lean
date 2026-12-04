import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorSplitProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorSplitSuccessReading

/-!
# Disk precision and translated roots for the actual quartic split program

The binary precision accounts for the leading coefficient and all powers
on the report's inner disk. The original root table is translated by
the integral anchor in the Gaussian-rational object arithmetic.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorDiskProgram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode sequence_length entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qadd)
open GaussianRationalSyntheticDivision (qadd_congr)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open QuarticTaylorBudgets (termCount strictBinaryLength)
open QuarticTaylorSplitProgram (run returnedRoots returnedLead returnedStatus)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Whole outer-disk norm cap in the report, represented in iPRA. -/
def magnitude (m J : PTm n) : PTm n := pw two (num 11)*succ (qchP m)*pw (succ (anchor J)) two

/-- Leading L1 bound times the largest possible disk monomial weight. -/
def diskCost (m J k : PTm n) : PTm n :=
  two*succ (magnitude m J)*pw (succ (anchor J)) (termCount m J (succ k))

/-- One extra bit pays for splitting, with the geometric amplification in
the computed exponent. -/
def splitStage (m J k : PTm n) : PTm n := succ k+strictBinaryLength (diskCost m J k)

def roots (m J k : PTm n) : PTm n := returnedRoots m J (succ k) (splitStage m J k)
def leading (m J k : PTm n) : PTm n := returnedLead m J (succ k) (splitStage m J k)
def status (m J k : PTm n) : PTm n := returnedStatus m J (succ k) (splitStage m J k)

def translateBody : PTm 2 :=
  qadd (entry (fstT (var 1)) (var 0)) (StandardGaussianFiniteFolds.naturalPoint (sndT (var 1)))

def translated (R a : PTm n) : PTm n := sequence translateBody (length R) (pairT R a)

def reportRoots (m J k : PTm n) : PTm n := translated (roots m J k) (anchor J)

/-- Tag, original leading coefficient, and absolute report-coordinate roots. -/
def output (m J k : PTm n) : PTm n :=
  pairT (status m J k) (pairT (leading m J k) (reportRoots m J k))

def outputF : PR 3 :=
  PTm.toPR (output (var 0) (var 1) (var 2) : PTm 3)

ipra_subst magnitude [num,qchP,subst_anchor]
ipra_subst diskCost [subst_anchor,QuarticTaylorBudgets.subst_termCount]
ipra_subst splitStage [QuarticTaylorBudgets.subst_strictBinaryLength]
ipra_subst roots [QuarticTaylorSplitProgram.subst_returnedRoots]
ipra_subst leading [QuarticTaylorSplitProgram.subst_returnedLead]
ipra_subst status [QuarticTaylorSplitProgram.subst_returnedStatus]
ipra_subst translated
ipra_subst reportRoots
ipra_subst output

theorem output_at (m J k : PTm n) : Γ ⊢[PRAAx]
    ConciseIPRA.PTm.app outputF ![m,J,k] ≐ output m J k := by
  unfold outputF
  refine (toPR_eq (Γ := Γ) (output (var 0) (var 1) (var 2) : PTm 3) ![m,J,k]).eqTrans ?_
  rw [subst_output]
  simp only [Syn.subst_var]
  exact .eqRefl _

private theorem translate_body_at (R a i : PTm n) : Γ ⊢[PRAAx]
    inst2 translateBody i (pairT R a) ≐ qadd (entry R i) (StandardGaussianFiniteFolds.naturalPoint a) := by
  simp only [inst2,translateBody,GaussianRationalHorner.subst_qadd,
    LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    StandardGaussianFiniteFolds.naturalPoint,GaussianRationalHorner.subst_ofGaussian,
    ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat,ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ]
  apply qadd_congr
  · exact LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (fst_pair _ _) (.eqRefl _)
  · ipra_congr (StandardGaussianFiniteFolds.naturalPoint (var 0) : PTm 1) with [snd_pair _ _]
      using [StandardGaussianFiniteFolds.naturalPoint,ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat]

theorem translated_length (R a : PTm n) : Γ ⊢[PRAAx] length (translated R a) ≐ length R :=
  sequence_length _ _ _

theorem translated_lookup (R a i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] entry (translated R a) i ≐ qadd (entry R i) (StandardGaussianFiniteFolds.naturalPoint a) :=
  (sequence_decode translateBody hi).eqTrans (translate_body_at R a i)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorDiskProgram
