import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorScheduledTable
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialDegree
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicNormalization
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicApplications

/-!
# Tagged rational splitting of the scheduled Taylor table

The exact degree scan skips leading zero coefficients. On success the
existing monic splitter receives the trimmed and normalized table. Its
roots are in the centered variable. A failed scan returns a zero leading
coefficient, an empty root list and the canonical zero polynomial.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianTaylorSplitCore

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def status (S bound : PTm n) : PTm n :=
  GaussianRationalPolynomialDegree.flag S bound
def degree (S bound : PTm n) : PTm n :=
  GaussianRationalPolynomialDegree.degree S bound
def trim (S bound : PTm n) : PTm n :=
  GaussianRationalPolynomialDegree.trimmed S bound
def lead (S bound : PTm n) : PTm n := entry (trim S bound) zero
def monic (S bound : PTm n) : PTm n := GaussianRationalMonicNormalization.normalized (trim S bound)

def monicSplit (S bound t : PTm n) : PTm n :=
  GaussianMonicApplications.run (monic S bound) (degree S bound) one (pw two t)

/-- The tag is the exact least-nonzero-coefficient scan. The success
payload contains the original leading coefficient and the centered split. -/
def output (S bound t : PTm n) : PTm n :=
  pairT (status S bound) (RationalArithmetic.select (status S bound)
    (pairT qzero (pairT empty GaussianRationalPolynomialDegree.zeroPolynomial))
    (pairT (lead S bound) (monicSplit S bound t)))

def outputF : PR 3 :=
  PTm.toPR (output (var 0) (var 1) (var 2) : PTm 3)

def run (S bound t : PTm n) : PTm n := ConciseIPRA.PTm.app outputF ![S,bound,t]
def returnedStatus (S bound t : PTm n) : PTm n := fstT (run S bound t)
def returnedLead (S bound t : PTm n) : PTm n := fstT (sndT (run S bound t))
def returnedRoots (S bound t : PTm n) : PTm n := fstT (sndT (sndT (run S bound t)))
def returnedMonic (S bound t : PTm n) : PTm n := sndT (sndT (sndT (run S bound t)))

/-- The reconstructed polynomial with the selected original leading coefficient. -/
def returnedPolynomial (S bound t : PTm n) : PTm n :=
  scaled (returnedMonic S bound t) (returnedLead S bound t)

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

theorem program_at (S bound t : PTm n) : Γ ⊢[PRAAx] run S bound t ≐ output S bound t := by
  unfold run outputF
  refine (toPR_eq (Γ := Γ) (output (var 0) (var 1) (var 2) : PTm 3)
    ![S,bound,t]).eqTrans ?_
  rw [subst_output]
  simp only [Syn.subst_var]
  exact .eqRefl _

theorem returned_status (S bound t : PTm n) : Γ ⊢[PRAAx]
    returnedStatus S bound t ≐ status S bound :=
  (congrFst (program_at _ _ _)).eqTrans (fst_pair _ _)

theorem status_cases (S bound : PTm n) : Γ ⊢[PRAAx] (status S bound ≐ zero) ⋎ (status S bound ≐ one) :=
  GaussianRationalPolynomialDegree.flag_cases _ _

theorem success_iff_nonzero (S bound : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (status S bound ≐ one)
      (GaussianRationalPolynomialDegree.nonzeroCoefficients S bound) :=
  GaussianRationalPolynomialDegree.success_iff_nonzero _ _

theorem failure_iff_all_zero (S bound : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (status S bound ≐ zero)
      (GaussianRationalPolynomialDegree.allZero S bound) :=
  GaussianRationalPolynomialDegree.failure_iff_all_zero _ _

theorem failure_evaluation (S bound z : PTm n)
    (hlen : Γ ⊢[PRAAx] length S ≐ succ bound) (h : Γ ⊢[PRAAx] status S bound ≐ zero) :
    Γ ⊢[PRAAx] evaluate S z ≐ qzero :=
  (GaussianRationalPolynomialDegree.trimmed_evaluation _ _ z hlen).eqSymm.eqTrans
    ((GaussianRationalFiniteRoots.evaluate_congr (GaussianRationalPolynomialDegree.trim_failure _ _ h)
      (.eqRefl _)).eqTrans (GaussianRationalPolynomialBuffers.zeros_evaluation one z))

private theorem success_payload (S bound t : PTm n) (h : Γ ⊢[PRAAx] status S bound ≐ one) :
    Γ ⊢[PRAAx] sndT (run S bound t) ≐ pairT (lead S bound) (monicSplit S bound t) :=
  (congrSnd (program_at _ _ _)).eqTrans ((snd_pair _ _).eqTrans (RationalArithmetic.select_one _ _ _ h))

theorem success_lead (S bound t : PTm n) (h : Γ ⊢[PRAAx] status S bound ≐ one) :
    Γ ⊢[PRAAx] returnedLead S bound t ≐ lead S bound :=
  (congrFst (success_payload _ _ _ h)).eqTrans (fst_pair _ _)

/-- The leading value returned by the literal program is the recoded
entry at the original scan index. -/
theorem selected_lead (S bound t : PTm n) (h : Γ ⊢[PRAAx] status S bound ≐ one) :
    Γ ⊢[PRAAx] returnedLead S bound t ≐ GaussianTranslatedNonconstant.recode
      (entry S (GaussianRationalPolynomialDegree.first S bound)) :=
  (success_lead S bound t h).eqTrans
    (GaussianRationalPolynomialDegree.trimmed_head S bound h)

private theorem success_factors (S bound t : PTm n) (h : Γ ⊢[PRAAx] status S bound ≐ one) :
    Γ ⊢[PRAAx] sndT (sndT (run S bound t)) ≐ monicSplit S bound t :=
  (congrSnd (success_payload _ _ _ h)).eqTrans (snd_pair _ _)

private theorem success_roots_code (S bound t : PTm n) (h : Γ ⊢[PRAAx] status S bound ≐ one) :
    Γ ⊢[PRAAx] returnedRoots S bound t ≐
      fstT (GaussianMonicApplications.run (monic S bound) (degree S bound) one (pw two t)) :=
  congrFst (success_factors S bound t h)

private theorem success_monic_code (S bound t : PTm n) (h : Γ ⊢[PRAAx] status S bound ≐ one) :
    Γ ⊢[PRAAx] returnedMonic S bound t ≐
      sndT (GaussianMonicApplications.run (monic S bound) (degree S bound) one (pw two t)) :=
  congrSnd (success_factors S bound t h)

theorem failure_output (S bound t : PTm n) (h : Γ ⊢[PRAAx] status S bound ≐ zero) :
    Γ ⊢[PRAAx] returnedLead S bound t ≐ qzero ⋏
      (returnedRoots S bound t ≐ empty ⋏
        returnedMonic S bound t ≐ GaussianRationalPolynomialDegree.zeroPolynomial) := by
  have payload : Γ ⊢[PRAAx] sndT (run S bound t) ≐
      pairT qzero (pairT empty GaussianRationalPolynomialDegree.zeroPolynomial) :=
    (congrSnd (program_at _ _ _)).eqTrans ((snd_pair _ _).eqTrans (RationalArithmetic.select_zero _ _ _ h))
  have factors := (congrSnd payload).eqTrans (snd_pair _ _)
  exact .andI ((congrFst payload).eqTrans (fst_pair _ _))
    (.andI ((congrFst factors).eqTrans (fst_pair _ _)) ((congrSnd factors).eqTrans (snd_pair _ _)))

/-- The returned leading coefficient is the canonical first nonzero
coefficient selected from the original scheduled table. -/
theorem lead_positive (S bound : PTm n) (h : Γ ⊢[PRAAx] status S bound ≐ one) :
    Γ ⊢[PRAAx] le one (normNumerator (lead S bound)) := by
  let C := trim S bound
  have hc := GaussianRationalSyntheticDivision.canonical_coefficient_at C zero
    (GaussianRationalPolynomialDegree.trimmed_canonical (Γ := Γ) S bound)
    (lt_congr (.eqRefl _) (GaussianRationalPolynomialDegree.trimmed_length _ _).eqSymm (zero_lt_succ _))
  have hr := GaussianTranslatedNonconstant.recode_eq (lead S bound) hc
  have hn := GaussianRationalPolynomialDegree.trimmed_nonzero_head _ _ h
  exact GaussianRationalFiniteRoots.norm_positive_of_nonzero (lead S bound) hc
    (.impI (.impE hn.wk (hr.wk.eqTrans Prf.hyp0)))

theorem monic_length (S bound : PTm n) : Γ ⊢[PRAAx] length (monic S bound) ≐ succ (degree S bound) :=
  (GaussianRationalMonicNormalization.normalized_length _).eqTrans
    (GaussianRationalPolynomialDegree.trimmed_length _ _)

theorem monic_head (S bound : PTm n) (h : Γ ⊢[PRAAx] status S bound ≐ one) :
    Γ ⊢[PRAAx] entry (monic S bound) zero ≐ qone :=
  GaussianRationalMonicNormalization.normalized_leading _
    (le_congr (.eqRefl _) (GaussianRationalPolynomialDegree.trimmed_length _ _).eqSymm (zero_lt_succ _))
    (lead_positive S bound h)

theorem exact_unscale (S bound z : PTm n)
    (hlen : Γ ⊢[PRAAx] length S ≐ succ bound) (h : Γ ⊢[PRAAx] status S bound ≐ one) :
    Γ ⊢[PRAAx] qmul (lead S bound) (evaluate (monic S bound) z) ≐ evaluate S z :=
  (GaussianRationalMonicNormalization.recover_evaluation _ z (lead_positive S bound h)).eqTrans
    (GaussianRationalPolynomialDegree.trimmed_evaluation _ _ z hlen)

theorem root_count (S bound t : PTm n) (h : Γ ⊢[PRAAx] status S bound ≐ one) :
    Γ ⊢[PRAAx] length (returnedRoots S bound t) ≐ degree S bound :=
  (congrFst (success_roots_code S bound t h)).eqTrans
    ((congrFst (GaussianMonicApplications.returned_roots _ _ _ _)).eqTrans
      (GaussianMonicApplications.rootList_length _ _ _ _))

/-- Every root occurrence in a successful returned packet is canonical. -/
theorem returned_roots_canonical (S bound t : PTm n) (h : Γ ⊢[PRAAx] status S bound ≐ one) :
    Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients (returnedRoots S bound t) := by
  let C := monic S bound
  let N := degree S bound
  let f := pw two t
  have eq : Γ ⊢[PRAAx] returnedRoots S bound t ≐ GaussianMonicApplications.rootList C N one f :=
    (success_roots_code S bound t h).eqTrans (GaussianMonicApplications.returned_roots _ _ _ _)
  have roots : Γ ⊢[PRAAx]
      GaussianRationalSyntheticDivision.canonicalCoefficients (GaussianMonicApplications.rootList C N one f) :=
    GaussianRationalDeflation.roots_canonical GaussianMonicRD.step C N one
      (GaussianFactorParameters.toleranceDenominator C N f) N
  let can : Fm PTm 1 := GaussianRationalSyntheticDivision.canonicalCoefficients (var 0)
  have read := Prf.eqSubst can ![GaussianMonicApplications.rootList C N one f] ![returnedRoots S bound t]
    (fun i => by fin_cases i; exact eq.eqSymm) (by simpa [can] using roots)
  simpa [can] using read

theorem root_count_bound (S bound t : PTm n) :
    Γ ⊢[PRAAx] le (length (returnedRoots S bound t)) bound := by
  refine .orE (status_cases S bound) ?_ ?_
  · have hz := (failure_output (Γ := (status S bound ≐ zero) :: Γ) S bound t Prf.hyp0).andE₂.andE₁
    exact le_congr ((congrFst hz).eqTrans empty_length).eqSymm (.eqRefl _) (zero_le _)
  · exact le_congr (root_count S bound t Prf.hyp0).eqSymm (.eqRefl _)
      (GaussianRationalPolynomialDegree.degree_le _ _)

theorem returned_monic_length (S bound t : PTm n) (h : Γ ⊢[PRAAx] status S bound ≐ one) :
    Γ ⊢[PRAAx] length (returnedMonic S bound t) ≐ succ (degree S bound) :=
  (congrFst (success_monic_code S bound t h)).eqTrans
    ((congrFst (GaussianMonicApplications.returned_polynomial _ _ _ _)).eqTrans
      (GaussianMonicApplications.product_length _ _ _ _))


/-- The successful monic coefficient buffer is the reconstruction of
the actual returned root list at its computed degree. -/
theorem returned_monic_reconstruct (S bound t : PTm n)
    (h : Γ ⊢[PRAAx] status S bound ≐ one) :
    Γ ⊢[PRAAx] returnedMonic S bound t ≐
      GaussianRationalReconstruction.reconstruct (returnedRoots S bound t) (degree S bound) (degree S bound) := by
  have roots := (success_roots_code S bound t h).eqTrans (GaussianMonicApplications.returned_roots _ _ _ _)
  refine (success_monic_code S bound t h).eqTrans ((GaussianMonicApplications.returned_polynomial _ _ _ _).eqTrans ?_)
  let d := degree S bound
  change Γ ⊢[PRAAx] GaussianRationalReconstruction.reconstruct
      (GaussianMonicApplications.rootList (monic S bound) d one (pw two t)) d d ≐
    GaussianRationalReconstruction.reconstruct (returnedRoots S bound t) d d
  ipra_congr (GaussianRationalReconstruction.reconstruct (var 0) (var 1) (var 2) : PTm 3)
    with [roots.eqSymm,.eqRefl d,.eqRefl d]

theorem returned_product_evaluation (S bound t z : PTm n) (h : Γ ⊢[PRAAx] status S bound ≐ one) :
    Γ ⊢[PRAAx] evaluate (returnedPolynomial S bound t) z ≐
      qmul (returnedLead S bound t)
        (GaussianRationalReconstruction.product (returnedRoots S bound t) (degree S bound) z) := by
  exact (GaussianRationalCoefficientScaling.evaluation_linearity _ _ _).eqTrans
    (qmul_congr (.eqRefl _) ((GaussianRationalFiniteRoots.evaluate_congr (success_monic_code S bound t h) (.eqRefl _)).eqTrans
      ((GaussianMonicApplications.returned_product_evaluation _ _ _ _ z).eqTrans
        (by ipra_congr (GaussianRationalReconstruction.product (var 0) (var 1) (var 2) : PTm 3)
          with [(success_roots_code S bound t h).eqSymm,.eqRefl _,.eqRefl _]))))

/-- The actual returned split satisfies the coefficient tolerance of the
monic factorization at every positive computed degree. -/
theorem coefficient_error (S bound t : PTm n) (h : Γ ⊢[PRAAx] status S bound ≐ one)
    (hd : Γ ⊢[PRAAx] le one (degree S bound)) :
    Γ ⊢[PRAAx] rationalLE
      (coefficientNorm (subCoefficients (monic S bound) (returnedMonic S bound t) (succ (degree S bound))))
      (GaussianFactorBudget.eta one (pw two t)) := by
  have hb := (GaussianMonicApplications.program_correct _ _ _ _ (monic_length S bound)
    (monic_head S bound h) hd (le_refl one) (GaussianFactorBudget.power_positive two t (le_succ_self one))).andE₂.andE₂
  apply RationalArgmin.rationalLE_congr ?_ (.eqRefl _) hb
  ipra_congr (coefficientNorm (subCoefficients (var 0) (var 1) (var 2)) : PTm 3)
    with [.eqRefl _,(success_monic_code S bound t h).eqSymm,.eqRefl _]

/-- Successful constant input is reproduced exactly by the empty product. -/
theorem constant_evaluation (S bound t z : PTm n)
    (hlen : Γ ⊢[PRAAx] length S ≐ succ bound) (h : Γ ⊢[PRAAx] status S bound ≐ one)
    (hd : Γ ⊢[PRAAx] degree S bound ≐ zero) :
    Γ ⊢[PRAAx] evaluate (returnedPolynomial S bound t) z ≐ evaluate S z := by
  have hunit : Γ ⊢[PRAAx] evaluate (monic S bound) z ≐ qone :=
    (congrAp3 hornerF ((monic_length S bound).eqTrans (congrSucc hd)) (.eqRefl _) (.eqRefl _)).eqTrans
      ((GaussianRationalSyntheticDivision.first_prefix _ _).eqTrans
        ((GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) (monic_head S bound h)).eqTrans
          (GaussianRationalSyntheticDivision.qzero_add _ GaussianRationalSyntheticDivision.qone_canonical)))
  have hprod : Γ ⊢[PRAAx]
      GaussianRationalReconstruction.product (returnedRoots S bound t) (degree S bound) z ≐ qone := by
    have he : Γ ⊢[PRAAx] GaussianRationalReconstruction.product (returnedRoots S bound t) (degree S bound) z ≐
        GaussianRationalReconstruction.product (returnedRoots S bound t) zero z := by
      ipra_congr (GaussianRationalReconstruction.product (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl _,hd,.eqRefl _]
    exact he.eqTrans (GaussianRationalReconstruction.factors_zero _ _ _)
  exact (returned_product_evaluation S bound t z h).eqTrans
    ((qmul_congr (success_lead S bound t h) (hprod.eqTrans hunit.eqSymm)).eqTrans
      (exact_unscale S bound z hlen h))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianTaylorSplitCore
