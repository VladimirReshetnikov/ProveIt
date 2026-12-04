import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingMinorSupport
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalDegreeConvolution
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialMinor

/-!
# Coefficients of a whole filling polynomial

Each entry of the filling supplies its original matrix variable labels
and column height. Convolve the actual minor coefficients in order,
then specialize the product at the common Kronecker substitution.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingPolynomialProduct

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (evaluate subst_evaluate qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalMonicReduction
  (singleton subst_singleton singleton_length singleton_evaluation evaluate_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone subst_qone qone_canonical qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalPolynomialProduct
  (product subst_product product_evaluation product_length)
open LeanProofs.IPRA.Analysis.GaussianRationalDegreeConvolution (degreeConvolution product_coefficient_at_degree degreeSplit subst_degreeSplit splitSupported degree_split_supported)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside exponent_outside)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (product_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet subst_scalarDet)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode_eq)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count)
open TerminalFillingMinorSupport (coefficientWord subst_coefficientWord minor_coefficient_word_support)
open TerminalFillingPolynomialMinor
  (polynomialMinor subst_polynomialMinor horizon subst_horizon minor_length horizon_covers
    scalarTable subst_scalarTable minor_specialization termAddress)

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A filling column stores its original variable labels and its height. -/
def column (E h : PTm n) : PTm n := pairT E h

ipra_subst column [subst_pairT]

private def coefficients (c b : PTm n) : PTm n :=
  polynomialMinor (fstT c) b (sndT c) (horizon (fstT c) b (sndT c))

private def degree (c b : PTm n) : PTm n := sndT c * horizon (fstT c) b (sndT c)

ipra_subst coefficients [subst_polynomialMinor,subst_horizon,subst_fstT,subst_sndT]
ipra_subst degree [PTm.subst_mul,subst_horizon,subst_fstT,subst_sndT]

private def scalarMinor (c b z : PTm n) : PTm n :=
  scalarDet (scalarTable (fstT c) b (sndT c) z) (sndT c)

ipra_subst scalarMinor [subst_scalarDet,subst_scalarTable,subst_fstT,subst_sndT]

private def stepBody : PTm 3 :=
  product (var 1) (coefficients (entry (fstT (var 2)) (var 0)) (sndT (var 2)))
    (pred (length (var 1))) (degree (entry (fstT (var 2)) (var 0)) (sndT (var 2)))

private def initial : PTm 1 := singleton qone

private def foldF : PR 2 := rec2 initial stepBody

/-- The computed coefficient buffer of the product over the original columns. -/
def fillingPolynomial (F b d : PTm n) : PTm n := ap2 foldF d (pairT F b)

ipra_subst fillingPolynomial [subst_ap2,subst_pairT]

private theorem fold_zero (F b : PTm n) : Γ ⊢[PRAAx] fillingPolynomial F b zero ≐ singleton qone := by
  simpa only [fillingPolynomial,foldF,initial,subst_singleton,subst_qone] using
    rec2_zero (Γ := Γ) initial stepBody (pairT F b)

private theorem fold_succ (F b d : PTm n) : Γ ⊢[PRAAx] fillingPolynomial F b (succ d) ≐
    product (fillingPolynomial F b d) (coefficients (entry F d) b)
      (pred (length (fillingPolynomial F b d))) (degree (entry F d) b) := by
  have e := rec2_succ (Γ := Γ) initial stepBody d (pairT F b)
  simp only [stepBody,subst_product,subst_coefficients,subst_degree,subst_entry,subst_fstT,subst_sndT,
    subst_length,PTm.subst_pred,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two] at e
  have hF := fst_pair (Γ := Γ) F b
  have hb := snd_pair (Γ := Γ) F b
  have hc : Γ ⊢[PRAAx] coefficients (entry (fstT (pairT F b)) d) (sndT (pairT F b)) ≐ coefficients (entry F d) b := by
    ipra_congr (coefficients (entry (var 0) (var 1)) (var 2) : PTm 3) with [hF,.eqRefl d,hb]
  have hd : Γ ⊢[PRAAx] degree (entry (fstT (pairT F b)) d) (sndT (pairT F b)) ≐ degree (entry F d) b := by
    ipra_congr (degree (entry (var 0) (var 1)) (var 2) : PTm 3) with [hF,.eqRefl d,hb]
  exact e.eqTrans (product_congr (.eqRefl _) hc (.eqRefl _) hd)

theorem filling_polynomial_length (F b d : PTm n) :
    Γ ⊢[PRAAx] length (fillingPolynomial F b d) ≐ succ (pred (length (fillingPolynomial F b d))) := by
  let C := fillingPolynomial F b d
  refine .orE (zero_or_succ d) ?_ ?_
  · have e : (d ≐ zero) :: Γ ⊢[PRAAx] C ≐ singleton qone :=
      (congrAp2 foldF Prf.hyp0 (.eqRefl _)).eqTrans (fold_zero F b)
    exact reduce ((congrFst e).eqTrans (singleton_length _))
  · have e : (d ≐ succ (pred d)) :: Γ ⊢[PRAAx] C ≐ fillingPolynomial F b (succ (pred d)) :=
      congrAp2 foldF Prf.hyp0 (.eqRefl _)
    exact reduce ((congrFst (e.eqTrans (fold_succ F b (pred d)))).eqTrans (product_length _ _ _ _))
where
  reduce {n : ℕ} {Γ : List (Fm PTm n)} {P N : PTm n}
      (h : Γ ⊢[PRAAx] length P ≐ succ N) :
      Γ ⊢[PRAAx] length P ≐ succ (pred (length P)) :=
    h.eqTrans (congrSucc ((congrPred h).eqTrans (pred_succ _))).eqSymm

/-- The horizon of the actual coefficient buffer of the first (d)
columns. -/
def fillingHorizon (F b d : PTm n) : PTm n := pred (length (fillingPolynomial F b d))

ipra_subst fillingHorizon [PTm.subst_pred, subst_length, subst_fillingPolynomial]

theorem empty_filling_horizon (F b : PTm n) : Γ ⊢[PRAAx] fillingHorizon F b zero ≐ zero :=
  (congrPred ((congrFst (fold_zero F b)).eqTrans (singleton_length _))).eqTrans (pred_succ _)

/-- A supported coefficient of the empty filling has degree zero. -/
theorem empty_filling_supported_degree (F b e : PTm n)
    (h : Γ ⊢[PRAAx] neg (exponentCoefficient (fillingPolynomial F b zero) (fillingHorizon F b zero) e ≐ qzero)) :
    Γ ⊢[PRAAx] e ≐ zero := by
  refine .orE (lt_or_le zero e) ?_ (le_antisymm Prf.hyp0 (zero_le _))
  have impossible := exponent_outside (Γ := lt zero e :: Γ) (fillingPolynomial F b zero) (fillingHorizon F b zero) e
    (lt_congr (empty_filling_horizon F b).eqSymm (.eqRefl e) Prf.hyp0)
  exact .botE _ (.impE h.wk impossible)

/-- The horizon grows by the horizon of the next selected minor. -/
theorem filling_horizon_succ (F b d : PTm n) :
    Γ ⊢[PRAAx] fillingHorizon F b (succ d) ≐ fillingHorizon F b d + degree (entry F d) b :=
  (congrPred ((congrFst (fold_succ F b d)).eqTrans (product_length _ _ _ _))).eqTrans (pred_succ _)

/-- The actual filling fold reads the next coefficient as an
all-degree convolution with the next original filling minor. -/
theorem filling_coefficient_succ (F b d e : PTm n)
    (he : Γ ⊢[PRAAx] le e (fillingHorizon F b (succ d))) :
    Γ ⊢[PRAAx] exponentCoefficient (fillingPolynomial F b (succ d)) (fillingHorizon F b (succ d)) e ≐
      degreeConvolution (fillingPolynomial F b d) (coefficients (entry F d) b)
        (fillingHorizon F b d) (degree (entry F d) b) e := by
  have horizonStep := filling_horizon_succ (Γ := Γ) F b d
  exact (exponent_inside _ _ _ he).eqTrans
    ((entry_congr (fold_succ F b d) (congrMonus horizonStep (.eqRefl _))).eqTrans
      (product_coefficient_at_degree _ _ _ _ _ (le_congr (.eqRefl _) horizonStep he)))

/-- Read a supported degree split from a nonzero coefficient of the
actual filling fold. The right factor is the next selected minor. -/
theorem filling_coefficient_support (F b d e : PTm n)
    (he : Γ ⊢[PRAAx] le e (fillingHorizon F b (succ d)))
    (h : Γ ⊢[PRAAx] neg (exponentCoefficient (fillingPolynomial F b (succ d))
      (fillingHorizon F b (succ d)) e ≐ qzero)) :
    let P := fillingPolynomial F b d
    let Q := coefficients (entry F d) b
    let N := fillingHorizon F b d
    let M := degree (entry F d) b
    Γ ⊢[PRAAx] splitSupported P Q N M e (degreeSplit P Q N M e) :=
  degree_split_supported _ _ _ _ _
    (.impI (.impE h.wk ((filling_coefficient_succ F b d e he).wk.eqTrans Prf.hyp0)))

/-- The degree of the prefix selected by the bounded convolution
search in the next fold step. -/
def prefixDegree (F b d e : PTm n) : PTm n :=
  degreeSplit (fillingPolynomial F b d) (coefficients (entry F d) b)
    (fillingHorizon F b d) (degree (entry F d) b) e

ipra_subst prefixDegree [subst_degreeSplit, subst_fillingPolynomial, subst_fillingHorizon,
  subst_coefficients, subst_degree, subst_entry]

/-- The retained word selected from the final factor by the two
bounded support searches. -/
def lastWord (F b d e : PTm n) : PTm n :=
  coefficientWord (fstT (entry F d)) b (sndT (entry F d)) (monus e (prefixDegree F b d e))

ipra_subst lastWord [subst_coefficientWord, subst_fstT, subst_sndT, subst_entry, subst_prefixDegree,
  PTm.subst_monus]

/-- Decompose a supported degree into a supported prefix degree and
the address of an actual retained word of the added minor. -/
theorem filling_support_step (F b d e : PTm n)
    (h : Γ ⊢[PRAAx] neg (exponentCoefficient (fillingPolynomial F b (succ d))
      (fillingHorizon F b (succ d)) e ≐ qzero)) :
    let c := entry F d
    let i := prefixDegree F b d e
    let t := lastWord F b d e
    Γ ⊢[PRAAx] neg (exponentCoefficient (fillingPolynomial F b d) (fillingHorizon F b d) i ≐ qzero) ⋏
      (lt t (count (sndT c)) ⋏ (i + termAddress (fstT c) b (sndT c) (wordCode (sndT c) t) (sndT c) ≐ e)) := by
  intro c i t
  let N := fillingHorizon F b (succ d)
  have he : Γ ⊢[PRAAx] le e N :=
    .orE (lt_or_le N e) (.botE _ (.impE h.wk (exponent_outside _ _ _ Prf.hyp0))) Prf.hyp0
  have split := filling_coefficient_support F b d e he h
  have hall := split.andE₂
  have hj := hall.andE₂.andE₁
  have leftLive := hall.andE₂.andE₂.andE₁
  have rightLive := hall.andE₂.andE₂.andE₂
  have inner := exponent_inside (coefficients c b) (degree c b) (monus e i) hj
  have raw : Γ ⊢[PRAAx] neg (entry (coefficients c b) (monus (degree c b) (monus e i)) ≐ qzero) :=
    .impI (.impE rightLive.wk (inner.wk.eqTrans Prf.hyp0))
  have support := minor_coefficient_word_support (fstT c) b (sndT c) (monus e i) hj raw
  exact .andI leftLive (.andI support.andE₁
    ((congrAdd (.eqRefl i) support.andE₂).eqTrans (eq_add_of_le hall.andE₁).eqSymm))

def scalarBody : PTm 2 :=
  scalarMinor (entry (fstT (var 1)) (var 0)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

/-- Multiply the actual specialized minors over the same list of columns. -/
def fillingValue (F b d z : PTm n) : PTm n := qprod scalarBody d (pairT F (pairT b z))

ipra_subst fillingValue [subst_qprod,subst_pairT]

private theorem scalar_body_at (F b d z : PTm n) :
    Γ ⊢[PRAAx] inst2 scalarBody d (pairT F (pairT b z)) ≐ scalarMinor (entry F d) b z := by
  simp only [scalarBody,inst2,subst_scalarMinor,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have h := snd_pair (Γ := Γ) F (pairT b z)
  ipra_congr (scalarMinor (entry (var 0) (var 1)) (var 2) (var 3) : PTm 4)
    with [fst_pair F (pairT b z),.eqRefl d,h.fstE,h.sndE]

/-- The factor in the literal filling-value fold is the selected scalar determinant. -/
theorem scalar_column_at (F b d z : PTm n) :
    Γ ⊢[PRAAx] inst2 scalarBody d (pairT F (pairT b z)) ≐
      scalarDet (scalarTable (fstT (entry F d)) b (sndT (entry F d)) z) (sndT (entry F d)) :=
  scalar_body_at F b d z

private def valueLaw (F b d z : PTm n) : Fm PTm n :=
  evaluate (fillingPolynomial F b d) z ≐ fillingValue F b d z

ipra_subst valueLaw [subst_evaluate,subst_fillingPolynomial,subst_fillingValue]

private theorem value_step (F b d z : PTm n) (h : Γ ⊢[PRAAx] valueLaw F b d z) :
    Γ ⊢[PRAAx] valueLaw F b (succ d) z := by
  let c := entry F d
  let P := fillingPolynomial F b d
  let Q := coefficients c b
  have old : Γ ⊢[PRAAx] length P ≐ succ (pred (length P)) := filling_polynomial_length F b d
  have next : Γ ⊢[PRAAx] length Q ≐ succ (degree c b) := minor_length _ _ _ _
  have eval : Γ ⊢[PRAAx] evaluate Q z ≐ scalarMinor c b z :=
    minor_specialization _ _ _ _ _ (horizon_covers _ _ _)
  have tail := (product_succ (Γ := Γ) scalarBody d (pairT F (pairT b z))).eqTrans
    (qmul_congr (.eqRefl _) (scalar_body_at F b d z))
  exact (evaluate_congr (fold_succ F b d) (.eqRefl _)).eqTrans
    ((product_evaluation P Q (pred (length P)) (degree c b) z old next).eqTrans
      ((qmul_congr h eval).eqTrans tail.eqSymm))

/-- Specializing the computed coefficients recovers the full filling value. -/
theorem filling_polynomial_value (F b d z : PTm n) :
    Γ ⊢[PRAAx] evaluate (fillingPolynomial F b d) z ≐ fillingValue F b d z := by
  have all : Γ ⊢[PRAAx] .all (valueLaw (Syn.shift F) (Syn.shift b) (var 0) (Syn.shift z)) := by
    ipra_qfind [subst_valueLaw]
    · exact (evaluate_congr (fold_zero F b) (.eqRefl _)).eqTrans
        ((singleton_evaluation _ _).eqTrans ((recode_eq _ qone_canonical).eqTrans
          (product_zero scalarBody (pairT F (pairT b z))).eqSymm))
    · exact value_step (Syn.shift F) (Syn.shift b) (var 0) (Syn.shift z) Prf.hyp0
  change Γ ⊢[PRAAx] valueLaw F b d z
  simpa only [subst_valueLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE d

theorem filling_polynomial_value_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (evaluate (fillingPolynomial (var 0) (var 1) (var 2)) (var 3) ≐
      fillingValue (var 0) (var 1) (var 2) (var 3)) :=
  closeUniv 4 (filling_polynomial_value _ _ _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingPolynomialProduct
