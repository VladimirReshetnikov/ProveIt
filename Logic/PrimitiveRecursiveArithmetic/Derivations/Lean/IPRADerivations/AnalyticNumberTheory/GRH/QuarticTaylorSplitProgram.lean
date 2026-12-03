import IPRADerivations.AnalyticNumberTheory.GRH.QuarticTaylorScheduledTable
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialDegree
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicNormalization
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicApplications

/-!
# Tagged rational splitting of the scheduled quartic Taylor table

The exact degree scan skips leading zero coefficients. On success the
existing monic splitter receives the trimmed and normalized table. Its
roots are in the centered variable. A failed scan returns a zero leading
coefficient, an empty root list and the canonical zero polynomial.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorSplitProgram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length empty empty_length)
open GaussianRationalHorner (evaluate hornerF qzero qmul)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianCoefficientL1 (coefficientNorm subCoefficients)
open GaussianRationalCoefficientScaling (scaled)
open RationalArgmin (rationalLE)
open GaussianRationalReciprocal (normNumerator)
open QuarticTaylorScheduledTable (scheduledTable scheduled_length)
open QuarticTaylorBudgets (termCount termCount_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (m J k : PTm n) : PTm n := scheduledTable m J k
def horizon (m J k : PTm n) : PTm n := pred (termCount m J k)

def status (m J k : PTm n) : PTm n :=
  GaussianRationalPolynomialDegree.flag (source m J k) (horizon m J k)
def degree (m J k : PTm n) : PTm n :=
  GaussianRationalPolynomialDegree.degree (source m J k) (horizon m J k)
def trim (m J k : PTm n) : PTm n :=
  GaussianRationalPolynomialDegree.trimmed (source m J k) (horizon m J k)
def lead (m J k : PTm n) : PTm n := entry (trim m J k) zero
def monic (m J k : PTm n) : PTm n := GaussianRationalMonicNormalization.normalized (trim m J k)

def monicSplit (m J k t : PTm n) : PTm n :=
  GaussianMonicApplications.run (monic m J k) (degree m J k) one (pw two t)

/-- The tag is the exact least-nonzero-coefficient scan. The success
payload contains the original leading coefficient and the centered split. -/
def output (m J k t : PTm n) : PTm n :=
  pairT (status m J k) (RationalArithmetic.select (status m J k)
    (pairT qzero (pairT empty GaussianRationalPolynomialDegree.zeroPolynomial))
    (pairT (lead m J k) (monicSplit m J k t)))

def outputF : PR 4 :=
  PTm.toPR (output (var 0) (var 1) (var 2) (var 3) : PTm 4)

def run (m J k t : PTm n) : PTm n := ConciseIPRA.PTm.app outputF ![m,J,k,t]
def returnedStatus (m J k t : PTm n) : PTm n := fstT (run m J k t)
def returnedLead (m J k t : PTm n) : PTm n := fstT (sndT (run m J k t))
def returnedRoots (m J k t : PTm n) : PTm n := fstT (sndT (sndT (run m J k t)))
def returnedMonic (m J k t : PTm n) : PTm n := sndT (sndT (sndT (run m J k t)))

/-- The reconstructed polynomial with the selected original leading coefficient. -/
def returnedPolynomial (m J k t : PTm n) : PTm n :=
  scaled (returnedMonic m J k t) (returnedLead m J k t)

ipra_subst source [QuarticTaylorScheduledTable.subst_scheduledTable]
ipra_subst horizon [QuarticTaylorBudgets.subst_termCount,PTm.subst_pred]
ipra_subst status [GaussianRationalPolynomialDegree.subst_flag]
ipra_subst degree [GaussianRationalPolynomialDegree.subst_degree]
ipra_subst trim [GaussianRationalPolynomialDegree.subst_trimmed]
ipra_subst lead [LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry]
ipra_subst monic [GaussianRationalMonicNormalization.subst_normalized]
ipra_subst monicSplit [GaussianMonicApplications.subst_run]
ipra_subst output [RationalArithmetic.subst_select,GaussianRationalPolynomialDegree.subst_zeroPolynomial,
  LeanProofs.IPRA.Foundations.SequenceComposition.subst_empty]
ipra_subst run
ipra_subst returnedStatus
ipra_subst returnedLead
ipra_subst returnedRoots
ipra_subst returnedMonic
ipra_subst returnedPolynomial

theorem program_at (m J k t : PTm n) : Γ ⊢[PRAAx] run m J k t ≐ output m J k t := by
  unfold run outputF
  refine (toPR_eq (Γ := Γ) (output (var 0) (var 1) (var 2) (var 3) : PTm 4)
    ![m,J,k,t]).eqTrans ?_
  rw [subst_output]
  simp only [Syn.subst_var]
  exact .eqRefl _

theorem source_length (m J k : PTm n) :
    Γ ⊢[PRAAx] length (source m J k) ≐ succ (horizon m J k) :=
  (scheduled_length m J k).eqTrans (Common.pos_of_one_le (termCount_positive m J k))

theorem returned_status (m J k t : PTm n) : Γ ⊢[PRAAx]
    returnedStatus m J k t ≐ status m J k :=
  (congrFst (program_at _ _ _ _)).eqTrans (fst_pair _ _)

theorem status_cases (m J k : PTm n) : Γ ⊢[PRAAx] (status m J k ≐ zero) ⋎ (status m J k ≐ one) :=
  GaussianRationalPolynomialDegree.flag_cases _ _

theorem success_iff_nonzero (m J k : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (status m J k ≐ one)
      (GaussianRationalPolynomialDegree.nonzeroCoefficients (source m J k) (horizon m J k)) :=
  GaussianRationalPolynomialDegree.success_iff_nonzero _ _

theorem failure_iff_all_zero (m J k : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (status m J k ≐ zero)
      (GaussianRationalPolynomialDegree.allZero (source m J k) (horizon m J k)) :=
  GaussianRationalPolynomialDegree.failure_iff_all_zero _ _

theorem failure_evaluation (m J k z : PTm n)
    (h : Γ ⊢[PRAAx] status m J k ≐ zero) :
    Γ ⊢[PRAAx] evaluate (source m J k) z ≐ qzero :=
  (GaussianRationalPolynomialDegree.trimmed_evaluation _ _ z (source_length m J k)).eqSymm.eqTrans
    ((GaussianRationalFiniteRoots.evaluate_congr (GaussianRationalPolynomialDegree.trim_failure _ _ h)
      (.eqRefl _)).eqTrans (GaussianRationalPolynomialBuffers.zeros_evaluation one z))

private theorem success_payload (m J k t : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] sndT (run m J k t) ≐ pairT (lead m J k) (monicSplit m J k t) :=
  (congrSnd (program_at _ _ _ _)).eqTrans ((snd_pair _ _).eqTrans (RationalArithmetic.select_one _ _ _ h))

theorem success_lead (m J k t : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] returnedLead m J k t ≐ lead m J k :=
  (congrFst (success_payload _ _ _ _ h)).eqTrans (fst_pair _ _)

/-- The leading value returned by the literal program is the recoded
entry at the original scan index. -/
theorem selected_lead (m J k t : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] returnedLead m J k t ≐ GaussianTranslatedNonconstant.recode
      (entry (source m J k) (GaussianRationalPolynomialDegree.first (source m J k) (horizon m J k))) :=
  (success_lead m J k t h).eqTrans
    (GaussianRationalPolynomialDegree.trimmed_head (source m J k) (horizon m J k) h)

private theorem success_factors (m J k t : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] sndT (sndT (run m J k t)) ≐ monicSplit m J k t :=
  (congrSnd (success_payload _ _ _ _ h)).eqTrans (snd_pair _ _)

private theorem success_roots_code (m J k t : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] returnedRoots m J k t ≐
      fstT (GaussianMonicApplications.run (monic m J k) (degree m J k) one (pw two t)) :=
  congrFst (success_factors m J k t h)

private theorem success_monic_code (m J k t : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] returnedMonic m J k t ≐
      sndT (GaussianMonicApplications.run (monic m J k) (degree m J k) one (pw two t)) :=
  congrSnd (success_factors m J k t h)

theorem failure_output (m J k t : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ zero) :
    Γ ⊢[PRAAx] returnedLead m J k t ≐ qzero ⋏
      (returnedRoots m J k t ≐ empty ⋏
        returnedMonic m J k t ≐ GaussianRationalPolynomialDegree.zeroPolynomial) := by
  have payload : Γ ⊢[PRAAx] sndT (run m J k t) ≐
      pairT qzero (pairT empty GaussianRationalPolynomialDegree.zeroPolynomial) :=
    (congrSnd (program_at _ _ _ _)).eqTrans ((snd_pair _ _).eqTrans (RationalArithmetic.select_zero _ _ _ h))
  have factors := (congrSnd payload).eqTrans (snd_pair _ _)
  exact .andI ((congrFst payload).eqTrans (fst_pair _ _))
    (.andI ((congrFst factors).eqTrans (fst_pair _ _)) ((congrSnd factors).eqTrans (snd_pair _ _)))

/-- The returned leading coefficient is the canonical first nonzero
coefficient selected from the original scheduled table. -/
theorem lead_positive (m J k : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] le one (normNumerator (lead m J k)) := by
  let C := trim m J k
  have hc := GaussianRationalSyntheticDivision.canonical_coefficient_at C zero
    (GaussianRationalPolynomialDegree.trimmed_canonical (Γ := Γ) (source m J k) (horizon m J k))
    (lt_congr (.eqRefl _) (GaussianRationalPolynomialDegree.trimmed_length _ _).eqSymm (zero_lt_succ _))
  have hr := GaussianTranslatedNonconstant.recode_eq (lead m J k) hc
  have hn := GaussianRationalPolynomialDegree.trimmed_nonzero_head _ _ h
  exact GaussianRationalFiniteRoots.norm_positive_of_nonzero (lead m J k) hc
    (.impI (.impE hn.wk (hr.wk.eqTrans Prf.hyp0)))

theorem monic_length (m J k : PTm n) : Γ ⊢[PRAAx] length (monic m J k) ≐ succ (degree m J k) :=
  (GaussianRationalMonicNormalization.normalized_length _).eqTrans
    (GaussianRationalPolynomialDegree.trimmed_length _ _)

theorem monic_head (m J k : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] entry (monic m J k) zero ≐ qone :=
  GaussianRationalMonicNormalization.normalized_leading _
    (le_congr (.eqRefl _) (GaussianRationalPolynomialDegree.trimmed_length _ _).eqSymm (zero_lt_succ _))
    (lead_positive m J k h)

theorem exact_unscale (m J k z : PTm n)
    (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] qmul (lead m J k) (evaluate (monic m J k) z) ≐ evaluate (source m J k) z :=
  (GaussianRationalMonicNormalization.recover_evaluation _ z (lead_positive m J k h)).eqTrans
    (GaussianRationalPolynomialDegree.trimmed_evaluation _ _ z (source_length m J k))

theorem root_count (m J k t : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] length (returnedRoots m J k t) ≐ degree m J k :=
  (congrFst (success_roots_code m J k t h)).eqTrans
    ((congrFst (GaussianMonicApplications.returned_roots _ _ _ _)).eqTrans
      (GaussianMonicApplications.rootList_length _ _ _ _))

theorem root_count_bound (m J k t : PTm n) :
    Γ ⊢[PRAAx] le (length (returnedRoots m J k t)) (horizon m J k) := by
  refine .orE (status_cases m J k) ?_ ?_
  · have hz := (failure_output (Γ := (status m J k ≐ zero) :: Γ) m J k t Prf.hyp0).andE₂.andE₁
    exact le_congr ((congrFst hz).eqTrans empty_length).eqSymm (.eqRefl _) (zero_le _)
  · exact le_congr (root_count m J k t Prf.hyp0).eqSymm (.eqRefl _)
      (GaussianRationalPolynomialDegree.degree_le _ _)

theorem returned_monic_length (m J k t : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] length (returnedMonic m J k t) ≐ succ (degree m J k) :=
  (congrFst (success_monic_code m J k t h)).eqTrans
    ((congrFst (GaussianMonicApplications.returned_polynomial _ _ _ _)).eqTrans
      (GaussianMonicApplications.product_length _ _ _ _))

theorem returned_product_evaluation (m J k t z : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one) :
    Γ ⊢[PRAAx] evaluate (returnedPolynomial m J k t) z ≐
      qmul (returnedLead m J k t)
        (GaussianRationalReconstruction.product (returnedRoots m J k t) (degree m J k) z) := by
  exact (GaussianRationalCoefficientScaling.evaluation_linearity _ _ _).eqTrans
    (qmul_congr (.eqRefl _) ((GaussianRationalFiniteRoots.evaluate_congr (success_monic_code m J k t h) (.eqRefl _)).eqTrans
      ((GaussianMonicApplications.returned_product_evaluation _ _ _ _ z).eqTrans
        (by ipra_congr (GaussianRationalReconstruction.product (var 0) (var 1) (var 2) : PTm 3)
          with [(success_roots_code m J k t h).eqSymm,.eqRefl _,.eqRefl _]))))

/-- The actual returned split satisfies the coefficient tolerance of the
monic factorization at every positive computed degree. -/
theorem coefficient_error (m J k t : PTm n) (h : Γ ⊢[PRAAx] status m J k ≐ one)
    (hd : Γ ⊢[PRAAx] le one (degree m J k)) :
    Γ ⊢[PRAAx] rationalLE
      (coefficientNorm (subCoefficients (monic m J k) (returnedMonic m J k t) (succ (degree m J k))))
      (GaussianFactorBudget.eta one (pw two t)) := by
  have hb := (GaussianMonicApplications.program_correct _ _ _ _ (monic_length m J k)
    (monic_head m J k h) hd (le_refl one) (GaussianFactorBudget.power_positive two t (le_succ_self one))).andE₂.andE₂
  apply RationalArgmin.rationalLE_congr ?_ (.eqRefl _) hb
  ipra_congr (coefficientNorm (subCoefficients (var 0) (var 1) (var 2)) : PTm 3)
    with [.eqRefl _,(success_monic_code m J k t h).eqSymm,.eqRefl _]

/-- Successful constant input is reproduced exactly by the empty product. -/
theorem constant_evaluation (m J k t z : PTm n)
    (h : Γ ⊢[PRAAx] status m J k ≐ one)
    (hd : Γ ⊢[PRAAx] degree m J k ≐ zero) :
    Γ ⊢[PRAAx] evaluate (returnedPolynomial m J k t) z ≐ evaluate (source m J k) z := by
  have hunit : Γ ⊢[PRAAx] evaluate (monic m J k) z ≐ qone :=
    (congrAp3 hornerF ((monic_length m J k).eqTrans (congrSucc hd)) (.eqRefl _) (.eqRefl _)).eqTrans
      ((GaussianRationalSyntheticDivision.first_prefix _ _).eqTrans
        ((GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) (monic_head m J k h)).eqTrans
          (GaussianRationalSyntheticDivision.qzero_add _ GaussianRationalSyntheticDivision.qone_canonical)))
  have hprod : Γ ⊢[PRAAx]
      GaussianRationalReconstruction.product (returnedRoots m J k t) (degree m J k) z ≐ qone := by
    have he : Γ ⊢[PRAAx] GaussianRationalReconstruction.product (returnedRoots m J k t) (degree m J k) z ≐
        GaussianRationalReconstruction.product (returnedRoots m J k t) zero z := by
      ipra_congr (GaussianRationalReconstruction.product (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl _,hd,.eqRefl _]
    exact he.eqTrans (GaussianRationalReconstruction.factors_zero _ _ _)
  exact (returned_product_evaluation m J k t z h).eqTrans
    ((qmul_congr (success_lead m J k t h) (hprod.eqTrans hunit.eqSymm)).eqTrans
      (exact_unscale m J k z h))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorSplitProgram
