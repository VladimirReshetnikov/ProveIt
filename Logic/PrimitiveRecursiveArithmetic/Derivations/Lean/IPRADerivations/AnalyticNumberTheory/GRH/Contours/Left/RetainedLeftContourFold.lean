import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourFoldReading
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleRootSelection

/-! # Literal quotient fold on the selected left ordinate mesh -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open RetainedHorizontalContourGeometry (centered subst_centered)
open RetainedLeftContourKernel (rowWeight subst_rowWeight)
open RetainedHorizontalContourFold (denominatorGuard retained_fold_eq_of_guard)
open RetainedRightContourRootSum (quotientFold perRootFold)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots leading status)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalReciprocal (normNumerator)
open GaussianRationalLowerBounds (lower norm_positive)
open StandardGaussianDistance (lower_complete)
open StandardArithmetic (holds_le holds_lt eval_var eval_shift eval_two eval_mul eval_eq_single)
open StandardGaussian (readGaussian readGaussian_subst)
open StandardGaussianFiniteFolds (eval_numeral read_eq_of_value_eq read_evaluate)
open RetainedRightContourQuadrature (windowNode)
open RetainedHorizontalContourKernelReading (horizontalPoint)
open RetainedHorizontalContourFoldReading (read_centered_point)
open RetainedRightContourFoldReading (read_perRootFold)
open RetainedRightContourContinuousMargin (split_buffer_factors split_continuous_margin)
open RetainedRectangleRootSelection (physicalRoot)
open OneSidedSplitPolynomial (eval_splitPolynomial)
open scoped Fm BigOperators

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def meshData (S L U : PTm n) : PTm n := pairT S (pairT L U)

def queryBody : PTm 2 :=
  let d := sndT (var 1)
  centered (fstT (var 1)) (fstT (sndT d)) (fstT d) (var 0) (sndT (sndT d))

def weightBody : PTm 2 :=
  let a := fstT (var 1)
  let d := sndT (var 1)
  rowWeight (fstT a) (fstT (sndT a)) (sndT (sndT a)) (fstT d) (fstT (sndT d))
    (sndT (sndT d)) (var 0)

/-- Upward queries at the consecutive left endpoints of the ordinate cells. -/
def queryRows (J S L U : PTm n) : PTm n := sequence queryBody (two*U) (pairT J (meshData S L U))

def weightRows (p y h S L U : PTm n) : PTm n :=
  sequence weightBody (two*U) (pairT (pairT p (pairT y h)) (meshData S L U))

/-- The original Horner quotient at each exact left query, weighted by
the upward differential and the original sampled kernel. -/
abbrev quotientSample (p y h q ordinal J k S L U : PTm n) : PTm n :=
  quotientFold (buffer q ordinal J k) (queryRows J S L U) (weightRows p y h S L U) (two*U)

ipra_subst meshData
ipra_subst queryRows
ipra_subst weightRows

theorem query_lookup (J S L U j : PTm n) (hj : Γ ⊢[PRAAx] lt j (two*U)) :
    Γ ⊢[PRAAx] entry (queryRows J S L U) j ≐ centered J L S j U := by
  refine (sequence_decode queryBody hj).eqTrans ?_
  simp only [queryBody,inst2,subst_centered,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  let d := meshData S L U
  have hd := snd_pair (Γ := Γ) J d
  ipra_congr (centered (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair J d,hd.sndE.fstE,hd.fstE,.eqRefl j,hd.sndE.sndE] using [d,meshData]

theorem weight_lookup (p y h S L U j : PTm n) (hj : Γ ⊢[PRAAx] lt j (two*U)) :
    Γ ⊢[PRAAx] entry (weightRows p y h S L U) j ≐ rowWeight p y h S L U j := by
  refine (sequence_decode weightBody hj).eqTrans ?_
  simp only [weightBody,inst2,subst_rowWeight,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  let a := pairT p (pairT y h)
  let d := meshData S L U
  have ha := fst_pair (Γ := Γ) a d
  have hd := snd_pair (Γ := Γ) a d
  ipra_congr (rowWeight (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [ha.fstE,ha.sndE.fstE,ha.sndE.sndE,hd.fstE,hd.sndE.fstE,hd.sndE.sndE,.eqRefl j]
    using [a,d,meshData]

private theorem row_live (U : PTm n) (e : Fin n → ℕ) (j : ℕ) (hj : j < 2*termValue U e) :
    naturalTerms.Holds (lt (num j) (two*U)) e :=
  (holds_lt _ _ e).2 (by simpa only [eval_mul,eval_two,eval_numeral] using hj)

theorem mesh_point_eq (S L U : PTm n) (e : Fin n → ℕ) (j : ℕ) :
    horizontalPoint (termValue L e) (termValue S e) j (termValue U e) =
      (⟨(termValue L e : ℝ)/termValue S e,windowNode (termValue S e) (termValue U e) j⟩ : ℂ) := by
  apply Complex.ext
  · rfl
  · simp only [horizontalPoint,ComplexQuarticTableReading.imaginaryArgument,windowNode,sub_div,neg_div]
    ring

theorem read_query_row (J S L U : PTm n) (e : Fin n → ℕ) (j : ℕ)
    (hS : 0 < termValue S e) (hj : j < 2*termValue U e) :
    readGaussian (entry (queryRows J S L U) (num j)) e =
      (⟨(termValue L e : ℝ)/termValue S e,windowNode (termValue S e) (termValue U e) j⟩ : ℂ)-
        (QuarticTaylorApproximation.anchor (termValue J e) : ℂ) := by
  rw [read_eq_of_value_eq e (eval_eq_single e (row_live U e j hj) (query_lookup J S L U (num j) Prf.hyp0)),
    read_centered_point _ _ _ _ _ e hS,eval_numeral,mesh_point_eq]

theorem read_weight_row (p y h S L U : PTm n) (e : Fin n → ℕ) (j : ℕ) (hj : j < 2*termValue U e) :
    readGaussian (entry (weightRows p y h S L U) (num j)) e = readGaussian (rowWeight p y h S L U (num j)) e :=
  read_eq_of_value_eq e (eval_eq_single e (row_live U e j hj) (weight_lookup p y h S L U (num j) Prf.hyp0))

private theorem positive_norm_of_read (w : PTm n) (e : Fin n → ℕ) (h : readGaussian w e ≠ 0) :
    naturalTerms.Holds (le one (normNumerator w)) e := by
  have hp : 0 < ‖readGaussian w e‖ := norm_pos_iff.2 h
  obtain ⟨R,hR⟩ := exists_nat_gt (1/‖readGaussian w e‖)
  have hRp : (0 : ℝ) < R := (by positivity : (0 : ℝ) < 1/‖readGaussian w e‖).trans hR
  have hRnat : 0 < R := by exact_mod_cast hRp
  have bound : 1/(R : ℝ) ≤ ‖readGaussian w e‖ := (div_le_iff₀ hRp).2
    (by rw [_root_.mul_comm]; exact ((div_lt_iff₀ hp).1 hR).le)
  let b : PTm n := num R
  let Δ := [le one b,lower w one b]
  have hb : 0 < termValue b e := by simpa only [b,eval_numeral] using hRnat
  have val : ∀ φ ∈ Δ, naturalTerms.Holds φ e := by
    intro φ hφ
    simp only [Δ,List.mem_cons,List.not_mem_nil,or_false] at hφ
    rcases hφ with rfl | rfl
    · exact (holds_le _ _ e).2 hb
    · exact lower_complete w one b e hb (by
        simpa only [b,eval_numeral,show termValue (one : PTm n) e = 1 from rfl,Nat.cast_one] using bound)
  exact naturalTerms_sound (norm_positive w one b (le_refl _) Prf.hyp0 Prf.hyp0.wk) e val

private theorem denominator_guard_complete (P V N : PTm n) (e : Fin n → ℕ)
    (nonzero : ∀ j < termValue N e, readGaussian (evaluate P (entry V (num j))) e ≠ 0) :
    naturalTerms.Holds (denominatorGuard P V N) e := by
  intro j hj
  let v : Fin (n+1) → ℕ := Fin.cases j e
  let w := evaluate (Syn.shift P) (entry (Syn.shift V) (var 0))
  change naturalTerms.Holds (le one (normNumerator w)) v
  have hj' : j < termValue N e := by
    have out := (holds_lt _ _ v).1 hj
    simpa only [v,eval_var,Fin.cases_zero,eval_shift] using out
  have hidx : naturalTerms.Holds ((var 0 : PTm (n+1)) ≐ num j) v := by
    change j = termValue (num j) v
    rw [eval_numeral]
  have eq := eval_eq_single v hidx (GaussianRationalTranslation.evaluate_congr (.eqRefl (Syn.shift P))
    (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (.eqRefl (Syn.shift V)) Prf.hyp0))
  have shift : evaluate (Syn.shift P) (entry (Syn.shift V) (num j)) = Syn.shift (evaluate P (entry V (num j))) := by
    simp only [Syn.shift,subst_evaluate,subst_entry,PTm.subst_num]
  have rw' : readGaussian w v = readGaussian (evaluate P (entry V (num j))) e := by
    rw [read_eq_of_value_eq v eq,shift,Syn.shift,readGaussian_subst]
    rfl
  exact positive_norm_of_read w v (fun h => nonzero j hj' (rw'.symm.trans h))

/-- The standard pole sum using the original returned occurrences. -/
noncomputable def leftPoleSum (R J : PTm n) (e : Fin n → ℕ) (c t : ℝ) : ℂ :=
  ∑ i ∈ Finset.range (termValue (length R) e), ((⟨c,t⟩ : ℂ)-physicalRoot (entry R (num i)) J e)⁻¹

private theorem read_context_eq (a b : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e) (h : Γ ⊢[PRAAx] a ≐ b) : readGaussian a e = readGaussian b e :=
  read_eq_of_value_eq e (@naturalTerms_sound n Γ (a ≐ b) h e valid)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 350000 in
/-- Exact standard readback of the left quotient fold at the original
consecutive ordinate nodes. The real-part separation pays every actual
coded denominator, together with the right-strip guarantee for the lead. -/
theorem read_left_quotient (p y h q ordinal J k S L U H : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hS : 0 < termValue S e)
    (hclear : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      ∀ i < termValue (length R) e,
        (physicalRoot (entry R (num i)) J e).re ≠ (termValue L e : ℝ)/termValue S e) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let c := (termValue L e : ℝ)/termValue S e
    readGaussian (quotientSample p y h q ordinal J k S L U) e =
      ∑ j ∈ Finset.range (2*termValue U e), readGaussian (rowWeight p y h S L U (num j)) e *
        leftPoleSum R J e c (windowNode (termValue S e) (termValue U e) j) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let c := (termValue L e : ℝ)/termValue S e
  let A := (QuarticTaylorApproximation.anchor (termValue J e) : ℂ)
  let α := fun i => physicalRoot (entry R (num i)) J e
  let C := buffer q ordinal J k
  let lead := readGaussian (leading (sndT T) q (fstT T) J k) e
  let V := queryRows J S L U
  let W := weightRows p y h S L U
  let N := two*U
  let point := fun j : ℕ => (⟨c,windowNode (termValue S e) (termValue U e) j⟩ : ℂ)
  have factors := split_buffer_factors q ordinal J k e valid hs
  dsimp only at factors
  have lead_ne : lead ≠ 0 := by
    intro he
    have margin := split_continuous_margin q ordinal J k H e valid hq ho hH hk hs 0
      ⟨neg_nonpos.2 (Nat.cast_nonneg _),Nat.cast_nonneg _⟩
    change (1/8 : ℝ) ≤ ‖(StandardGaussianFiniteFolds.bufferPolynomial C e).eval _‖ at margin
    rw [factors,eval_splitPolynomial,show readGaussian (leading (sndT T) q (fstT T) J k) e = 0 from he,
      MulZeroClass.zero_mul,norm_zero] at margin
    norm_num at margin
  have nval : termValue N e = 2*termValue U e := by simp only [N,eval_mul,eval_two]
  have diff (i j : ℕ) (hj : j < termValue N e) :
      readGaussian (entry V (num j)) e-readGaussian (entry R (num i)) e = point j-α i := by
    rw [read_query_row J S L U e j hS (nval ▸ hj)]
    change point j-A-readGaussian (entry R (num i)) e = point j-(readGaussian (entry R (num i)) e+A)
    ring
  have point_ne (i j : ℕ) (hi : i < termValue (length R) e) : point j ≠ α i := by
    intro he
    exact hclear i hi (congrArg Complex.re he).symm
  have nozero (j : ℕ) (hj : j < termValue N e) : readGaussian (evaluate C (entry V (num j))) e ≠ 0 := by
    rw [read_evaluate,factors,eval_splitPolynomial]
    apply mul_ne_zero lead_ne
    exact Finset.prod_ne_zero_iff.2 fun i hi => by rw [diff i j hj]; exact sub_ne_zero.2 (point_ne i j (Finset.mem_range.1 hi))
  let G := denominatorGuard C V N
  have assume : ∀ φ ∈ G :: Γ, naturalTerms.Holds φ e := by
    intro φ hφ
    rcases List.mem_cons.1 hφ with rfl | hφ
    · exact denominator_guard_complete C V N e nozero
    · exact valid _ hφ
  have eq : G :: Γ ⊢[PRAAx] quotientFold C V W N ≐ perRootFold R V W N :=
    retained_fold_eq_of_guard q ordinal J k V W N hs.wk (Prf.hyp0 : G :: Γ ⊢[PRAAx] G)
  have fold_read := read_context_eq _ _ e assume eq
  change readGaussian (quotientFold C V W N) e = _
  rw [fold_read,read_perRootFold R V W N e (fun i hi j hj => sub_ne_zero.1 (by
    rw [diff i j hj]; exact sub_ne_zero.2 (point_ne i j hi))),Finset.sum_comm]
  rw [nval]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [read_weight_row p y h S L U e j hj',leftPoleSum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [diff i j (by rwa [nval])]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourFold
