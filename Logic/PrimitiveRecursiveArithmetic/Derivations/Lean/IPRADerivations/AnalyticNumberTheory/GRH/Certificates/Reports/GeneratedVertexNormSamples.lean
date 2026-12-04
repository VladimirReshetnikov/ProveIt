import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedExponentTables
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRationalGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentTaylorTable

/-!
# A generated array of scheduled norm-square samples

A fixed modulus and rational vertex determine one principal sample and
one sample for each retained nonprincipal packet, in its actual order.
The stored numbers are the exact rational norm-square codes used by the
corresponding vertex guards. A second array stores the Gaussian values
before taking squared norms, with the same indices.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedVertexNormSamples

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append append_length append_left append_right entry_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalMonicReduction (singleton singleton_length singleton_lookup)
open Riemann.RiemannIPRA (termValue naturalTerms)
open StandardArithmetic (eval_eq_single eval_succ holds_lt)
open StandardGaussian (readRational readRational_congr readInteger)
open RationalSupMetric (numeratorOf denominatorOf)
open GeneratedExponentTables (count block rawAt block_entry subst_block subst_count)
open QuadraticRightBoxGrid (centeredVertex normSquare read_centeredVertex read_normSquare)
open GaussianRationalMetric (qnormSq)
open PrincipalRightBoxGrid (vertex)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The scheduled principal Horner value in the centered coordinate. -/
def principalValue (q J k w : PTm n) : PTm n :=
  GaussianRationalHorner.evaluate
    (ConciseIPRA.PTm.app PrincipalTaylorScheduledTable.scheduledTableF ![q,J,k]) w

/-- The scheduled nonprincipal Horner value for the indicated table and order. -/
def nonprincipalValue (C q h J k w : PTm n) : PTm n :=
  GaussianRationalHorner.evaluate (NonprincipalExponentTaylorTable.scheduledTable C q h J k) w

-- These are the literal right-grid samples, before comparing them with a margin.
def principalSample (q J k w : PTm n) : PTm n := normSquare (principalValue q J k w)

def nonprincipalSample (C q h J k w : PTm n) : PTm n :=
  normSquare (nonprincipalValue C q h J k w)

private def packetValue (q J k w p : PTm n) : PTm n :=
  nonprincipalValue (sndT p) q (fstT p) J k w

private def packetSample (q J k w p : PTm n) : PTm n :=
  nonprincipalSample (sndT p) q (fstT p) J k w

private def sampleData (q J k w : PTm n) : PTm n := pairT (pairT q J) (pairT k w)

private def valueBody : PTm 2 :=
  let A := fstT (var 1)
  let B := sndT (var 1)
  let q := fstT A
  packetValue q (sndT A) (fstT B) (sndT B) (entry (block q) (var 0))

private def sampleBody : PTm 2 := normSquare valueBody

private def nonprincipalValues (q J k w : PTm n) : PTm n :=
  sequence valueBody (count q) (sampleData q J k w)

/-- The scheduled Gaussian values in factor order, with the principal value first. -/
def values (q J k w : PTm n) : PTm n :=
  append (singleton (principalValue q J k w)) (nonprincipalValues q J k w)

/-- The scheduled Gaussian values at a common rational vertex. -/
def vertexValues (q J k S H i j : PTm n) : PTm n := values q J k (centeredVertex J S H i j)

private def nonprincipalSamples (q J k w : PTm n) : PTm n :=
  sequence sampleBody (count q) (sampleData q J k w)

/-- Slot zero samples the principal factor. All other slots sample the generated
nonprincipal packets, in the order of their retained raw codes. -/
def samples (q J k w : PTm n) : PTm n :=
  append (singleton (principalSample q J k w)) (nonprincipalSamples q J k w)

/-- The same array at a rational vertex in the report's original coordinate. -/
def vertexSamples (q J k S H i j : PTm n) : PTm n := samples q J k (centeredVertex J S H i j)

ipra_subst normSquare [RationalArithmetic.subst_add,RationalArithmetic.subst_multiply]
ipra_subst NonprincipalExponentTaylorTable.scheduledTable [GaussianTaylorRows.subst_table,
  NonprincipalExponentTaylorTable.subst_pack,QuarticTaylorBudgets.subst_termCountFor,
  QuarticTaylorBudgets.subst_coefficientPrecisionFor]
theorem subst_principalValue {m : ℕ} (σ : Fin n → PTm m) (q J k w : PTm n) :
    Syn.subst σ (principalValue q J k w) =
      principalValue (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ k) (Syn.subst σ w) := by
  have args : (fun i => Syn.subst σ (![q,J,k] i)) = ![Syn.subst σ q,Syn.subst σ J,Syn.subst σ k] := by
    funext i
    fin_cases i <;> rfl
  simp only [principalValue,GaussianRationalHorner.subst_evaluate,ConciseIPRA.PTm.subst_app,args]

ipra_subst principalSample [subst_normSquare,subst_principalValue]
ipra_subst sampleData
ipra_subst nonprincipalValue [GaussianRationalHorner.subst_evaluate,subst_scheduledTable]
ipra_subst packetValue [subst_nonprincipalValue]
ipra_subst nonprincipalSample [subst_normSquare,subst_nonprincipalValue]
ipra_subst packetSample [subst_nonprincipalSample]

ipra_subst nonprincipalValues
ipra_subst nonprincipalSamples
ipra_subst values [subst_principalValue,LeanProofs.IPRA.Foundations.SequenceComposition.subst_append,
  GaussianRationalMonicReduction.subst_singleton]
ipra_subst samples [LeanProofs.IPRA.Foundations.SequenceComposition.subst_append,
  GaussianRationalMonicReduction.subst_singleton]

private theorem valueBody_at (q J k w i : PTm n) :
    Γ ⊢[PRAAx] inst2 valueBody i (sampleData q J k w) ≐
      packetValue q J k w (entry (block q) i) := by
  let a := pairT q J
  let b := pairT k w
  have hq : Γ ⊢[PRAAx] fstT (fstT (pairT a b)) ≐ q :=
    (congrFst (fst_pair a b)).eqTrans (fst_pair q J)
  have hJ : Γ ⊢[PRAAx] sndT (fstT (pairT a b)) ≐ J :=
    (congrSnd (fst_pair a b)).eqTrans (snd_pair q J)
  have hk : Γ ⊢[PRAAx] fstT (sndT (pairT a b)) ≐ k :=
    (congrFst (snd_pair a b)).eqTrans (fst_pair k w)
  have hw : Γ ⊢[PRAAx] sndT (sndT (pairT a b)) ≐ w :=
    (congrSnd (snd_pair a b)).eqTrans (snd_pair k w)
  have tb : Γ ⊢[PRAAx] block (fstT (fstT (pairT a b))) ≐ block q := by
    ipra_congr (block (var 0) : PTm 1) with [hq]
  simp only [valueBody,inst2,subst_packetValue,subst_entry,subst_block,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,sampleData]
  ipra_congr (packetValue (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hq,hJ,hk,hw,entry_congr tb (.eqRefl i)]

private theorem normSquare_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] normSquare a ≐ normSquare b := by
  ipra_congr (normSquare (var 0) : PTm 1) with [h]

private theorem sampleBody_at (q J k w i : PTm n) :
    Γ ⊢[PRAAx] inst2 sampleBody i (sampleData q J k w) ≐
      packetSample q J k w (entry (block q) i) := by
  rw [show inst2 sampleBody i (sampleData q J k w) =
    normSquare (inst2 valueBody i (sampleData q J k w)) by
      simp only [sampleBody,inst2,subst_normSquare]]
  exact normSquare_congr (valueBody_at q J k w i)

private theorem prepend_length (a b L : PTm n) (h : Γ ⊢[PRAAx] length b ≐ L) :
    Γ ⊢[PRAAx] length (append (singleton a) b) ≐ succ L := by
  refine (append_length _ _).eqTrans ((congrAdd (singleton_length _) h).eqTrans ?_)
  exact (add_comm one L).eqTrans (succ_eq_add_one _).eqSymm

private theorem prepend_zero (a b : PTm n) :
    Γ ⊢[PRAAx] entry (append (singleton a) b) zero ≐ a := by
  have hp : Γ ⊢[PRAAx] lt zero (length (singleton a)) :=
    Order.zero_lt_of_eq_succ (singleton_length _)
  exact (append_left hp).eqTrans (singleton_lookup _)

private theorem prepend_succ (a b i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length b)) :
    Γ ⊢[PRAAx] entry (append (singleton a) b) (succ i) ≐ entry b i := by
  have hs : Γ ⊢[PRAAx] succ i ≐ length (singleton a)+i :=
    (succ_eq_add_one i).eqTrans ((add_comm i one).eqTrans (congrAdd (singleton_length _).eqSymm (.eqRefl i)))
  exact (entry_congr (.eqRefl _) hs).eqTrans (append_right hi)

/-- The array has one slot in addition to the retained nonprincipal count. -/
theorem samples_length (q J k w : PTm n) :
    Γ ⊢[PRAAx] length (samples q J k w) ≐ succ (count q) :=
  prepend_length _ _ _ (sequence_length _ _ _)

/-- The stored principal sample is exactly the scheduled principal vertex sample. -/
theorem samples_zero (q J k w : PTm n) :
    Γ ⊢[PRAAx] entry (samples q J k w) zero ≐ principalSample q J k w :=
  prepend_zero _ _

/-- A positive slot is the exact sample obtained from the corresponding retained packet. -/
theorem samples_succ (q J k w i : PTm n) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] entry (samples q J k w) (succ i) ≐
      packetSample q J k w (entry (block q) i) := by
  have hib : Γ ⊢[PRAAx] lt i (length (nonprincipalSamples q J k w)) :=
    lt_congr (.eqRefl _) (sequence_length _ _ _).eqSymm hi
  exact (prepend_succ _ _ _ hib).eqTrans
    ((sequence_decode sampleBody hi).eqTrans (sampleBody_at q J k w i))

/-- The Gaussian array has the same slots as the norm-square array. -/
theorem values_length (q J k w : PTm n) :
    Γ ⊢[PRAAx] length (values q J k w) ≐ succ (count q) :=
  prepend_length _ _ _ (sequence_length _ _ _)

/-- The first stored Gaussian value is the scheduled principal Horner value. -/
theorem values_zero (q J k w : PTm n) :
    Γ ⊢[PRAAx] entry (values q J k w) zero ≐ principalValue q J k w :=
  prepend_zero _ _

/-- A positive slot stores the scheduled Horner value of its retained packet. -/
theorem values_succ (q J k w i : PTm n) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    let p := entry (block q) i
    Γ ⊢[PRAAx] entry (values q J k w) (succ i) ≐
      nonprincipalValue (sndT p) q (fstT p) J k w := by
  have hib : Γ ⊢[PRAAx] lt i (length (nonprincipalValues q J k w)) :=
    lt_congr (.eqRefl _) (sequence_length _ _ _).eqSymm hi
  exact (prepend_succ _ _ _ hib).eqTrans
    ((sequence_decode valueBody hi).eqTrans (valueBody_at q J k w i))

/-- The nonprincipal offset decodes to the exact order and packed exponent table
used by the nonprincipal report checker. -/
theorem samples_succ_raw (q J k w i : PTm n) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] entry (samples q J k w) (succ i) ≐
      nonprincipalSample (RawExponentTableProgram.rawTable (rawAt q i) q (RawExponentTableProgram.totientT q))
        q (RawExponentTableProgram.totientT q) J k w := by
  refine (samples_succ q J k w i hi).eqTrans ?_
  have hp := block_entry q i hi
  unfold packetSample
  ipra_congr (nonprincipalSample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [(congrSnd hp).eqTrans (snd_pair _ _),.eqRefl q,(congrFst hp).eqTrans (fst_pair _ _),
      .eqRefl J,.eqRefl k,.eqRefl w]

/-- The exact rational representation in the principal slot is well formed. -/
theorem samples_zero_guard (q J k w : PTm n) :
    Γ ⊢[PRAAx] RationalNormalForm.wellFormed (entry (samples q J k w) zero) :=
  RationalArithmetic.guard_congr (samples_zero q J k w) (RationalArithmetic.add_guard _ _)

/-- The exact rational representation in any live nonprincipal slot is well formed. -/
theorem samples_succ_guard (q J k w i : PTm n) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] RationalNormalForm.wellFormed (entry (samples q J k w) (succ i)) :=
  RationalArithmetic.guard_congr (samples_succ q J k w i hi) (RationalArithmetic.add_guard _ _)

private theorem pred_in_range (r L : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (succ L)) (hs : Γ ⊢[PRAAx] r ≐ succ (pred r)) :
    Γ ⊢[PRAAx] lt (pred r) L := by
  have hh := lt_congr hs (.eqRefl (succ L)) hr
  exact (succ_monus_succ (succ (pred r)) L).eqSymm.eqTrans hh

/-- Every live object index gives the original stored norm-square code exactly
when the squared norm of the corresponding Gaussian value is taken. -/
theorem samples_qnormSq (q J k w r : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (length (values q J k w))) :
    Γ ⊢[PRAAx] qnormSq (entry (values q J k w) r) ≐ entry (samples q J k w) r := by
  refine .orE (zero_or_succ r) ?_ ?_
  · let Δ := (r ≐ zero) :: Γ
    have h0 : Δ ⊢[PRAAx] r ≐ zero := Prf.hyp0
    have hv := (entry_congr (.eqRefl (values q J k w)) h0).eqTrans (values_zero q J k w)
    have hs := (entry_congr (.eqRefl (samples q J k w)) h0).eqTrans (samples_zero q J k w)
    exact (normSquare_congr hv).eqTrans hs.eqSymm
  · let Δ := (r ≐ succ (pred r)) :: Γ
    have hlen : Δ ⊢[PRAAx] lt r (succ (count q)) :=
      lt_congr (.eqRefl _) (values_length q J k w) hr.wk
    have hi := pred_in_range r (count q) hlen Prf.hyp0
    have hv := (entry_congr (.eqRefl (values q J k w)) Prf.hyp0).eqTrans (values_succ q J k w (pred r) hi)
    have hs := (entry_congr (.eqRefl (samples q J k w)) Prf.hyp0).eqTrans (samples_succ q J k w (pred r) hi)
    exact (normSquare_congr hv).eqTrans hs.eqSymm

/-- At the fixed rational vertex, the Gaussian array supplies the existing
norm-square code at every live index. -/
theorem vertexSamples_qnormSq (q J k S H i j r : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (length (vertexValues q J k S H i j))) :
    Γ ⊢[PRAAx] qnormSq (entry (vertexValues q J k S H i j) r) ≐
      entry (vertexSamples q J k S H i j) r :=
  samples_qnormSq q J k (centeredVertex J S H i j) r hr

/-- A live slot of the actual sample array always has a well-formed rational code. -/
theorem samples_guard (q J k w r : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (length (samples q J k w))) :
    Γ ⊢[PRAAx] RationalNormalForm.wellFormed (entry (samples q J k w) r) := by
  refine .orE (zero_or_succ r) ?_ ?_
  · exact RationalArithmetic.guard_congr (entry_congr (.eqRefl _) Prf.hyp0) (samples_zero_guard q J k w)
  · have hlen : ((r ≐ succ (pred r)) :: Γ) ⊢[PRAAx] lt r (succ (count q)) :=
      lt_congr (.eqRefl _) (samples_length q J k w) hr.wk
    have hi := pred_in_range r (count q) hlen Prf.hyp0
    exact RationalArithmetic.guard_congr (entry_congr (.eqRefl _) Prf.hyp0)
      (samples_succ_guard q J k w (pred r) hi)

/-- The stored size reads back as one plus the count of the generated nonprincipal packets. -/
theorem read_vertexSamples_length (q J k S H i j : PTm n) (e : Fin n → ℕ) :
    termValue (length (vertexSamples q J k S H i j)) e = termValue (count q) e+1 := by
  rw [vertexSamples,StandardArithmetic.eval_eq e (samples_length q J k _),eval_succ]

private theorem readRational_eq_under {A : Fm PTm n} {a b : PTm n} (e : Fin n → ℕ)
    (hA : naturalTerms.Holds A e) (hab : [A] ⊢[PRAAx] a ≐ b) :
    readRational a e = readRational b e := by
  simp only [readRational,readInteger,numeratorOf,denominatorOf]
  rw [eval_eq_single e hA (congrFst (congrFst hab)),eval_eq_single e hA (congrSnd (congrFst hab)),
    eval_eq_single e hA (congrSucc (congrSnd hab))]

/-- The principal scalar is the squared norm of the scheduled value at the common vertex. -/
theorem read_vertexSamples_zero (q J k S H i j : PTm n) (e : Fin n → ℕ)
    (hS : 0 < termValue S e) :
    readRational (entry (vertexSamples q J k S H i j) zero) e =
      ‖(PrincipalTaylorComputedApproximation.computedApproximant (termValue q e) (termValue J e)
        (termValue k e)).eval (vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e))‖^2 := by
  rw [vertexSamples,readRational_congr e (samples_zero _ _ _ _),principalSample,principalValue,read_normSquare,
    PrincipalTaylorScheduledTable.read_scheduled_program,read_centeredVertex _ _ _ _ _ _ hS,sub_add_cancel]

/-- The scalar at offset r+1 is the squared norm from the r-th retained packet
at the same rational vertex. -/
theorem read_vertexSamples_succ (q J k S H i j r : PTm n) (e : Fin n → ℕ)
    (hS : 0 < termValue S e) (hr : termValue r e < termValue (count q) e) :
    let p := entry (block q) r
    readRational (entry (vertexSamples q J k S H i j) (succ r)) e =
      ‖(NonprincipalExponentTaylorTable.computedApproximant (sndT p) q (fstT p) J k e).eval
        (vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e))‖^2 := by
  let w := centeredVertex J S H i j
  have h := readRational_eq_under e ((holds_lt _ _ e).2 hr)
    (samples_succ q J k w r Prf.hyp0)
  rw [vertexSamples,h,packetSample,nonprincipalSample,nonprincipalValue,read_normSquare,
    NonprincipalExponentTaylorTable.read_scheduled,show w = centeredVertex J S H i j from rfl,
    read_centeredVertex _ _ _ _ _ _ hS,sub_add_cancel]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedVertexNormSamples
