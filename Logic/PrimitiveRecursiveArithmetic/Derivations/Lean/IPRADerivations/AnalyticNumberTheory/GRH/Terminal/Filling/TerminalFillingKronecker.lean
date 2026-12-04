import IPRADerivations.Probability.Lotus
import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Foundations.SequenceComposition

/-!
# Distinct terminal monomials at the common Kronecker radix

The exponent is the original sum of numerical powers, with no clipping.
A bound on the total degree permits exact digit recovery, so powers
from different bounded exponent vectors cannot collide.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (cB code cB_at rem_of_lt code_lt ev_curry_of_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)

open LeanProofs.IPRA.Probability.Lotus (vB rB gσ inst2_rB inst2_gσ inst2_vB lotus_bounded)
open LeanProofs.IPRA.Probability.Expectation (inst2_mul')
open scoped Fm

set_option maxHeartbeats 350000
set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def degreeBody : PTm 2 := entry (var 1) (var 0)

private theorem degree_body_at (A i : PTm n) : inst2 degreeBody i A = entry A i := by
  simp only [degreeBody,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- The original sum of exponents over the chosen variable labels. -/
def totalDegree (A N : PTm n) : PTm n := ap2 (sumF degreeBody) N A

private def exponentBody : PTm 2 :=
  entry (sndT (var 1)) (var 0) * pw (fstT (var 1)) (var 0)

/-- The literal exponent of the substituted monomial. -/
def substitutedExponent (A b N : PTm n) : PTm n := ap2 (sumF exponentBody) N (pairT b A)

private theorem exponent_body_at (A b i : PTm n) :
    Γ ⊢[PRAAx] inst2 exponentBody i (pairT b A) ≐ entry A i * pw b i := by
  simp only [exponentBody,inst2,subst_entry,PTm.subst_mul,pw,subst_ap2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrMul (entry_congr (snd_pair b A) (.eqRefl i)) (congrPw (fst_pair b A) (.eqRefl i))

private theorem digit_lt_radix (A T N i : PTm n) (h : Γ ⊢[PRAAx] le (totalDegree A N) T)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] lt (entry A i) (succ T) := by
  have d : Γ ⊢[PRAAx] le (entry A i) (totalDegree A N) := by
    simpa only [totalDegree,degree_body_at] using term_le_sum degreeBody (x := A) hi
  exact Order.lt_succ_of_le (le_trans d h)

private theorem as_code (A T N : PTm n) (h : Γ ⊢[PRAAx] le (totalDegree A N) T) :
    Γ ⊢[PRAAx] substitutedExponent A (succ T) N ≐ code degreeBody N (succ T) A := by
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let A' := Syn.shift A
  let T' := Syn.shift T
  let N' := Syn.shift N
  let i : PTm (n+1) := var 0
  let Δ := lt i N' :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] le (totalDegree A' N') T' := by
    simpa only [Δ,A',T',N',Fm.shift,Syn.shift,subst_le,totalDegree,subst_ap2] using h.shift.wk
  have hd := digit_lt_radix (Γ := Δ) A' T' N' i hs Prf.hyp0
  have kr := (cB_at (Γ := Δ) degreeBody i (succ T') A')
  rw [degree_body_at] at kr
  have hr := rem_of_lt (Γ := Δ) (congrSucc (pred_succ _).eqSymm) hd
  simpa only [Δ,A',T',N',i,Syn.shift,subst_pairT,ConciseIPRA.PTm.subst_succ] using
    (exponent_body_at (Γ := Δ) A' (succ T') i).eqTrans
      ((congrMul hr (.eqRefl _)).eqSymm.eqTrans kr.eqSymm)

/-- The exponent fits inside the common radix horizon. -/
theorem substituted_exponent_bound (A T N : PTm n) (h : Γ ⊢[PRAAx] le (totalDegree A N) T) :
    Γ ⊢[PRAAx] lt (substitutedExponent A (succ T) N) (pw (succ T) N) :=
  lt_congr (as_code A T N h).eqSymm (.eqRefl _) (code_lt degreeBody (congrSucc (pred_succ _).eqSymm) N A)

/-- Every original exponent is recovered by division and remainder. -/
theorem substituted_exponent_digit (A T N i : PTm n) (h : Γ ⊢[PRAAx] le (totalDegree A N) T)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] dg (succ T) i (substitutedExponent A (succ T) N) ≐ entry A i := by
  have hn : Γ ⊢[PRAAx] lt (inst2 degreeBody i A) (succ T) := by
    rw [degree_body_at]
    exact digit_lt_radix A T N i h hi
  have e : Γ ⊢[PRAAx] dg (succ T) i (substitutedExponent A (succ T) N) ≐ dg (succ T) i (code degreeBody N (succ T) A) :=
    congrAp2 remF (congrAp2 quoF (as_code A T N h) (.eqRefl _)) (.eqRefl _)
  exact e.eqTrans (by simpa only [degree_body_at] using ev_curry_of_lt degreeBody (congrSucc (pred_succ _).eqSymm) hi hn)

private theorem exponent_injective (A B T N i : PTm n)
    (ha : Γ ⊢[PRAAx] le (totalDegree A N) T) (hb : Γ ⊢[PRAAx] le (totalDegree B N) T)
    (h : Γ ⊢[PRAAx] substitutedExponent A (succ T) N ≐ substitutedExponent B (succ T) N)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] entry A i ≐ entry B i := by
  have a := substituted_exponent_digit A T N i ha hi
  have b := substituted_exponent_digit B T N i hb hi
  exact a.eqSymm.eqTrans ((congrAp2 remF (congrAp2 quoF h (.eqRefl _)) (.eqRefl _)).eqTrans b)

/-- Agreement at the packed monomial exponent implies agreement at every variable. -/
theorem exponent_injective_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (le (totalDegree (var 0) (var 3)) (var 2) ⟶ le (totalDegree (var 1) (var 3)) (var 2) ⟶
      substitutedExponent (var 0) (succ (var 2)) (var 3) ≐ substitutedExponent (var 1) (succ (var 2)) (var 3) ⟶
      lt (var 4) (var 3) ⟶ entry (var 0) (var 4) ≐ entry (var 1) (var 4)) :=
  closeUniv 5 (.impI (.impI (.impI (.impI (exponent_injective _ _ _ _ _
    Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))

private def choiceBody : PTm 2 := entry (fstT (var 1)) (var 0)
private def unitBody : PTm 2 := one
private def powerWeight : PTm 2 := pw (sndT (var 1)) (var 0)

private def countLabel (X q i : PTm n) : PTm n :=
  ap2 (sumF (vB unitBody choiceBody)) q (pairT i X)

private def countBody : PTm 2 := countLabel (sndT (var 1)) (fstT (var 1)) (var 0)

ipra_subst countLabel [subst_ap2, subst_pairT]

/-- The histogram of labels in the selected prefix. Its length is the
common variable-label bound. The radix is carried in the same data as
the word for application of the finite change-of-index identity. -/
def labelCounts (S b q N : PTm n) : PTm n :=
  sequence countBody N (pairT q (pairT S b))

/-- The sum of radix powers read directly from the selected labels. -/
def labelPowerSum (S b q : PTm n) : PTm n := ap2 (sumF (gσ choiceBody powerWeight)) q (pairT S b)

ipra_subst labelCounts [subst_sequence, subst_pairT]
ipra_subst labelPowerSum [subst_ap2, subst_pairT]

private theorem choice_body_at (S b i : PTm n) :
    Γ ⊢[PRAAx] inst2 choiceBody i (pairT S b) ≐ entry S i := by
  simp only [choiceBody, inst2, subst_entry, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact entry_congr (fst_pair S b) (.eqRefl i)

private theorem unit_body_at (i x : PTm n) : inst2 unitBody i x = one := by
  simp only [unitBody, inst2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem power_weight_at (S b i : PTm n) :
    Γ ⊢[PRAAx] inst2 powerWeight i (pairT S b) ≐ pw b i := by
  simp only [powerWeight, inst2, pw, subst_ap2, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrPw (snd_pair S b) (.eqRefl i)

private theorem count_body_at (X q i : PTm n) :
    Γ ⊢[PRAAx] inst2 countBody i (pairT q X) ≐ countLabel X q i := by
  simp only [countBody, inst2, subst_countLabel, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (countLabel (var 0) (var 1) (var 2) : PTm 3) with [snd_pair q X, fst_pair q X, .eqRefl i]

/-- Read a digit of the histogram as the actual count computed from the
label word. -/
theorem label_count_at (S b q N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (labelCounts S b q N) i ≐ countLabel (pairT S b) q i :=
  (sequence_decode countBody hi).eqTrans (count_body_at _ _ _)

private theorem bucket_at (g : PTm 2) (X q i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rB unitBody choiceBody g) i (pairT q X) ≐ inst2 g i X * countLabel X q i := by
  rw [inst2_rB]
  exact congrMul (congrInst2 g (.eqRefl _) (snd_pair q X))
    (congrAp2 (sumF (vB unitBody choiceBody)) (fst_pair q X) (congrPairT (.eqRefl _) (snd_pair q X)))

/-- Every label consulted in the selected prefix lies within the
common variable-label bound. -/
def labelRange (S q N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶ lt (entry (Syn.shift S) (var 0)) (Syn.shift N))

ipra_subst labelRange [Syn.subst_shift, Syn.shift_subst, subst_lt, subst_entry]

private theorem weighted_choice_histogram (g : PTm 2) (S b q N : PTm n)
    (h : Γ ⊢[PRAAx] labelRange S q N) :
    Γ ⊢[PRAAx] ap2 (sumF (gσ choiceBody g)) q (pairT S b) ≐
      ap2 (sumF (rB unitBody choiceBody g)) N (pairT q (pairT S b)) := by
  have range : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift q) ⟶
      lt (inst2 choiceBody (var 0) (Syn.shift (pairT S b))) (Syn.shift N)) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift q) :: Γ.map Fm.shift
    have shifted : Δ ⊢[PRAAx] labelRange (Syn.shift S) (Syn.shift q) (Syn.shift N) := by
      simpa only [Δ, Fm.shift, Syn.shift, subst_labelRange] using h.shift.wk
    have gate : Δ ⊢[PRAAx] lt (var 0) (Syn.shift q) ⟶ lt (entry (Syn.shift S) (var 0)) (Syn.shift N) := by
      unfold labelRange at shifted
      ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_entry] using shifted.allE (var 0)
    have hrange := Prf.impE gate Prf.hyp0
    simpa only [Δ, Syn.shift, subst_pairT] using
      lt_congr (choice_body_at (Γ := Δ) (Syn.shift S) (Syn.shift b) (var 0)).eqSymm (.eqRefl _) hrange
  refine (sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))).eqTrans (lotus_bounded unitBody choiceBody g range)
  rw [inst2_mul', unit_body_at]
  exact (one_mul _).eqSymm

/-- Group equal labels in the actual sum of powers. This retains the
multiplicity of a label used more than once. -/
theorem label_power_sum_as_substitution (S b q N : PTm n) (h : Γ ⊢[PRAAx] labelRange S q N) :
    Γ ⊢[PRAAx] labelPowerSum S b q ≐ substitutedExponent (labelCounts S b q N) b N := by
  refine (weighted_choice_histogram powerWeight S b q N h).eqTrans ?_
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let S' := Syn.shift S
  let b' := Syn.shift b
  let q' := Syn.shift q
  let N' := Syn.shift N
  let i : PTm (n+1) := var 0
  let Δ := lt i N' :: Γ.map Fm.shift
  have right := exponent_body_at (Γ := Δ) (labelCounts S' b' q' N') b' i
  have left := bucket_at (Γ := Δ) powerWeight (pairT S' b') q' i
  have count := label_count_at (Γ := Δ) S' b' q' N' i Prf.hyp0
  simpa only [Δ, S', b', q', N', i, Syn.shift, subst_pairT, subst_labelCounts] using
    left.eqTrans ((congrMul (power_weight_at S' b' i) count.eqSymm).eqTrans
      ((mul_comm _ _).eqTrans right.eqSymm))

/-- The sum of the label multiplicities is exactly the number of
selected entries. -/
theorem label_counts_total_degree (S b q N : PTm n) (h : Γ ⊢[PRAAx] labelRange S q N) :
    Γ ⊢[PRAAx] totalDegree (labelCounts S b q N) N ≐ q := by
  have packed := weighted_choice_histogram unitBody S b q N h
  have weighted : Γ ⊢[PRAAx] ap2 (sumF (gσ choiceBody unitBody)) q (pairT S b) ≐ q := by
    refine (sum_congr_bounded _ unitBody _ zero _ (.allI (.impI ?_))).eqTrans (sum_one_body q zero)
    rw [inst2_gσ, unit_body_at, unit_body_at]
    exact .eqRefl _
  refine (sum_congr_bounded _ _ _ _ _ ?_).eqTrans (packed.eqSymm.eqTrans weighted)
  refine .allI (.impI ?_)
  let S' := Syn.shift S
  let b' := Syn.shift b
  let q' := Syn.shift q
  let N' := Syn.shift N
  let i : PTm (n+1) := var 0
  let Δ := lt i N' :: Γ.map Fm.shift
  have left := bucket_at (Γ := Δ) unitBody (pairT S' b') q' i
  rw [unit_body_at] at left
  have count := label_count_at (Γ := Δ) S' b' q' N' i Prf.hyp0
  simpa only [Δ, S', b', q', N', i, Syn.shift, subst_pairT, subst_labelCounts, degree_body_at] using
    count.eqTrans ((one_mul _).eqSymm.eqTrans left.eqSymm)

/-- Read the multiplicity at an original label directly from the
univariate address. The radix exceeds the number of selected terms. -/
theorem label_power_sum_digit (S T q N i : PTm n) (h : Γ ⊢[PRAAx] labelRange S q N)
    (hq : Γ ⊢[PRAAx] le q T) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] dg (succ T) i (labelPowerSum S (succ T) q) ≐ entry (labelCounts S (succ T) q N) i := by
  have sumAddress := label_power_sum_as_substitution S (succ T) q N h
  have bound := le_congr (label_counts_total_degree S (succ T) q N h).eqSymm (.eqRefl _) hq
  exact (congrAp2 remF (congrAp2 quoF sumAddress (.eqRefl _)) (.eqRefl _)).eqTrans
    (substituted_exponent_digit _ T N i bound hi)

/-- Compare the coded label power sum with another bounded sum whose
term at each position is the same radix power. -/
theorem label_power_sum_congr (f : PTm 2) (x S b q : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift q) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ pw (Syn.shift b) (entry (Syn.shift S) (var 0)))) :
    Γ ⊢[PRAAx] ap2 (sumF f) q x ≐ labelPowerSum S b q := by
  apply sum_congr_bounded
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift q) :: Γ.map Fm.shift
  have hf : Δ ⊢[PRAAx] inst2 f (var 0) (Syn.shift x) ≐ pw (Syn.shift b) (entry (Syn.shift S) (var 0)) :=
    Prf.impE h.allOpen.wk Prf.hyp0
  have term : Δ ⊢[PRAAx] inst2 (gσ choiceBody powerWeight) (var 0)
      (pairT (Syn.shift S) (Syn.shift b)) ≐ pw (Syn.shift b) (entry (Syn.shift S) (var 0)) := by
    rw [inst2_gσ]
    refine (power_weight_at _ _ _).eqTrans (congrPw (.eqRefl _) (choice_body_at _ _ _))
  simpa only [Δ, Syn.shift, subst_pairT] using hf.eqTrans term.eqSymm

private theorem count_term_at (S b a j : PTm n) :
    Γ ⊢[PRAAx] inst2 (vB unitBody choiceBody) j (pairT a (pairT S b)) ≐ eqb (entry S j) a := by
  rw [inst2_vB, unit_body_at]
  refine (one_mul _).eqTrans (Common.congrEqb ?_ (fst_pair _ _))
  exact (congrInst2 choiceBody (.eqRefl _) (snd_pair _ _)).eqTrans (choice_body_at S b j)

/-- When a label can occur at only one specified position, its
multiplicity is the indicator read there. -/
theorem label_count_single_candidate (S b q N a c v : PTm n)
    (ha : Γ ⊢[PRAAx] lt a N) (hc : Γ ⊢[PRAAx] lt c q)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift q) ⟶
      eqb (entry (Syn.shift S) (var 0)) (Syn.shift a) ≐ eqb (Syn.shift c) (var 0) * Syn.shift v)) :
    Γ ⊢[PRAAx] entry (labelCounts S b q N) a ≐ v := by
  refine (label_count_at S b q N a ha).eqTrans ?_
  have pick := sum_delta (var 1 : PTm 2) (x := v) hc
  have value : inst2 (var 1 : PTm 2) c v = v := by simp [inst2]
  rw [value] at pick
  refine (sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))).eqTrans pick
  let S' := Syn.shift S
  let b' := Syn.shift b
  let a' := Syn.shift a
  let c' := Syn.shift c
  let v' := Syn.shift v
  let j : PTm (n+1) := var 0
  let Δ := lt j (Syn.shift q) :: Γ.map Fm.shift
  have left := count_term_at (Γ := Δ) S' b' a' j
  have point : Δ ⊢[PRAAx] eqb (entry S' j) a' ≐ eqb c' j * v' :=
    .impE h.allOpen.wk Prf.hyp0
  have right : Δ ⊢[PRAAx] inst2 (dB (var 1 : PTm 2)) j (pairT c' v') ≐ eqb c' j * v' := by
    rw [inst2_dB]
    simp only [inst2, Syn.subst_var, Matrix.cons_val_one]
    exact congrMul (Common.congrEqb (fst_pair c' v') (.eqRefl _)) (snd_pair c' v')
  simpa only [Δ, S', b', a', c', v', j, Syn.shift, subst_pairT] using
    left.eqTrans (point.eqTrans right.eqSymm)

/-- When a label's second coordinate gives its column, its digit is
the match at that one column. -/
theorem label_count_at_column (S b q N a c : PTm n)
    (ha : Γ ⊢[PRAAx] lt a N) (hc : Γ ⊢[PRAAx] lt c q)
    (target : Γ ⊢[PRAAx] sndT a ≐ c)
    (layout : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift q) ⟶
      sndT (entry (Syn.shift S) (var 0)) ≐ var 0)) :
    Γ ⊢[PRAAx] entry (labelCounts S b q N) a ≐ eqb (entry S c) a := by
  refine label_count_single_candidate S b q N a c _ ha hc (.allI (.impI ?_))
  let S' := Syn.shift S
  let a' := Syn.shift a
  let c' := Syn.shift c
  let j : PTm (n+1) := var 0
  let Δ := lt j (Syn.shift q) :: Γ.map Fm.shift
  have read : Δ ⊢[PRAAx] sndT (entry S' j) ≐ j :=
    .impE layout.allOpen.wk Prf.hyp0
  have readTarget : Δ ⊢[PRAAx] sndT a' ≐ c' := by
    simpa only [Δ, a', c', Fm.shift, Syn.shift, Fm.subst_eq, subst_sndT] using target.shift.wk
  have actual : Δ ⊢[PRAAx] eqb (entry S' j) a' ≐ eqb c' j * eqb (entry S' c') a' := by
    refine .orE (eq_or_ne c' j) ?_ ?_
    · have replace : (c' ≐ j) :: Δ ⊢[PRAAx] eqb (entry S' j) a' ≐ eqb (entry S' c') a' :=
        Common.congrEqb (entry_congr (.eqRefl S') Prf.hyp0.eqSymm) (.eqRefl a')
      exact replace.eqTrans ((one_mul _).eqSymm.eqTrans (congrMul (eqb_of_eq Prf.hyp0) (.eqRefl _)).eqSymm)
    · have none : neg (c' ≐ j) :: Δ ⊢[PRAAx] neg (entry S' j ≐ a') := by
        refine .impI (.impE Prf.hyp1 ?_)
        exact readTarget.wk.wk.eqSymm.eqTrans ((congrSnd Prf.hyp0).eqSymm.eqTrans read.wk.wk)
      exact (eqb_of_ne none).eqTrans ((congrMul (eqb_of_ne Prf.hyp0) (.eqRefl _)).eqTrans (zero_mul _)).eqSymm
  simpa only [Δ, S', a', c', j, Syn.shift, subst_eqb, subst_entry] using actual

private def mergeCountsBody : PTm 2 := entry (fstT (var 1)) (var 0) + entry (sndT (var 1)) (var 0)

/-- Add the two label multiplicities at every position of the common
label range. -/
def mergeCounts (A B N : PTm n) : PTm n := sequence mergeCountsBody N (pairT A B)

ipra_subst mergeCounts [subst_sequence, subst_pairT]

theorem merged_counts_at (A B N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (mergeCounts A B N) i ≐ entry A i + entry B i := by
  refine (sequence_decode mergeCountsBody hi).eqTrans ?_
  simp only [mergeCountsBody, inst2, subst_entry, subst_fstT, subst_sndT, PTm.subst_add, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAdd (entry_congr (fst_pair A B) (.eqRefl i)) (entry_congr (snd_pair A B) (.eqRefl i))

private def leftParams (f : PTm 2) : PTm 2 := inst2 f (var 0) (fstT (var 1))
private def rightParams (f : PTm 2) : PTm 2 := inst2 f (var 0) (sndT (var 1))

private theorem left_params_at (f : PTm 2) (A B i : PTm n) :
    Γ ⊢[PRAAx] inst2 (leftParams f) i (pairT A B) ≐ inst2 f i A := by
  have bind : inst2 (leftParams f) i (pairT A B) = inst2 f i (fstT (pairT A B)) := by
    simp only [leftParams, inst2, Syn.subst_subst]
    congr 1
    funext j
    fin_cases j <;> simp
  rw [bind]
  exact congrInst2 f (.eqRefl i) (fst_pair A B)

private theorem right_params_at (f : PTm 2) (A B i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rightParams f) i (pairT A B) ≐ inst2 f i B := by
  have bind : inst2 (rightParams f) i (pairT A B) = inst2 f i (sndT (pairT A B)) := by
    simp only [rightParams, inst2, Syn.subst_subst]
    congr 1
    funext j
    fin_cases j <;> simp
  rw [bind]
  exact congrInst2 f (.eqRefl i) (snd_pair A B)

private theorem sum_pair_params (f : PTm 2) (A B N : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (addBody (leftParams f) (rightParams f))) N (pairT A B) ≐
      ap2 (sumF f) N A + ap2 (sumF f) N B := by
  refine (sum_add _ _ _ _).eqTrans (congrAdd ?_ ?_)
  · refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simpa only [Syn.shift, subst_pairT] using left_params_at f (Syn.shift A) (Syn.shift B) (var 0)
  · refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simpa only [Syn.shift, subst_pairT] using right_params_at f (Syn.shift A) (Syn.shift B) (var 0)

/-- The combined label multiplicities have total degree the sum of
the original total degrees. -/
theorem merge_counts_total_degree (A B N : PTm n) : Γ ⊢[PRAAx]
    totalDegree (mergeCounts A B N) N ≐ totalDegree A N + totalDegree B N := by
  refine (sum_congr_bounded degreeBody _ _ _ _ (.allI (.impI ?_))).eqTrans
    (sum_pair_params degreeBody A B N)
  let A' := Syn.shift A
  let B' := Syn.shift B
  let N' := Syn.shift N
  let i : PTm (n+1) := var 0
  let Δ := lt i N' :: Γ.map Fm.shift
  have left := left_params_at (Γ := Δ) degreeBody A' B' i
  have right := right_params_at (Γ := Δ) degreeBody A' B' i
  rw [degree_body_at] at left right
  simpa only [Δ, A', B', N', i, Syn.shift, subst_pairT, subst_mergeCounts, inst2_addBody, degree_body_at] using
    (merged_counts_at (Γ := Δ) A' B' N' i Prf.hyp0).eqTrans (congrAdd left.eqSymm right.eqSymm)

/-- The combined multiplicities encode the sum of the two numerical
Kronecker exponents. -/
theorem merge_counts_exponent (A B b N : PTm n) : Γ ⊢[PRAAx]
    substitutedExponent (mergeCounts A B N) b N ≐ substitutedExponent A b N + substitutedExponent B b N := by
  refine (sum_congr_bounded exponentBody _ _ _ _ (.allI (.impI ?_))).eqTrans
    (sum_pair_params exponentBody (pairT b A) (pairT b B) N)
  let A' := Syn.shift A
  let B' := Syn.shift B
  let b' := Syn.shift b
  let N' := Syn.shift N
  let i : PTm (n+1) := var 0
  let Δ := lt i N' :: Γ.map Fm.shift
  have atMerge := exponent_body_at (Γ := Δ) (mergeCounts A' B' N') b' i
  have atA := (left_params_at (Γ := Δ) exponentBody (pairT b' A') (pairT b' B') i).eqTrans
    (exponent_body_at A' b' i)
  have atB := (right_params_at (Γ := Δ) exponentBody (pairT b' A') (pairT b' B') i).eqTrans
    (exponent_body_at B' b' i)
  have distrib : Δ ⊢[PRAAx] (entry A' i + entry B' i) * pw b' i ≐ entry A' i * pw b' i + entry B' i * pw b' i := by
    ipra_ring
  simpa only [Δ, A', B', b', N', i, Syn.shift, subst_pairT, subst_mergeCounts, inst2_addBody] using
    atMerge.eqTrans ((congrMul (merged_counts_at A' B' N' i Prf.hyp0) (.eqRefl _)).eqTrans
      (distrib.eqTrans (congrAdd atA.eqSymm atB.eqSymm)))

/-- Adding two degrees cannot carry between label digits when the
combined multiplicities are below the radix. -/
theorem digit_of_exponent_sum (A B T N i : PTm n)
    (h : Γ ⊢[PRAAx] le (totalDegree A N + totalDegree B N) T) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx]
      dg (succ T) i (substitutedExponent A (succ T) N + substitutedExponent B (succ T) N) ≐
        dg (succ T) i (substitutedExponent A (succ T) N) + dg (succ T) i (substitutedExponent B (succ T) N) := by
  have ha := le_trans (le_add_right (totalDegree A N) (totalDegree B N)) h
  have hb := le_trans (le_congr (.eqRefl _) (add_comm _ _) (le_add_right (totalDegree B N) (totalDegree A N))) h
  have merged := le_congr (merge_counts_total_degree A B N).eqSymm (.eqRefl _) h
  have index := merge_counts_exponent (Γ := Γ) A B (succ T) N
  have packed := congrAp2 remF (congrAp2 quoF index.eqSymm (.eqRefl (pw (succ T) i))) (.eqRefl (succ T))
  exact packed.eqTrans ((substituted_exponent_digit _ T N i merged hi).eqTrans
    ((merged_counts_at A B N i hi).eqTrans
      (congrAdd (substituted_exponent_digit A T N i ha hi).eqSymm
        (substituted_exponent_digit B T N i hb hi).eqSymm)))

/-- The length-bounded multiplicity vector with all digits zero. -/
def zeroCounts (N : PTm n) : PTm n := sequence (zero : PTm 2) N zero

ipra_subst zeroCounts [subst_sequence, ConciseIPRA.PTm.subst_zero]

private theorem zero_counts_at (N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (zeroCounts N) i ≐ zero := by
  simpa only [zeroCounts, inst2, ConciseIPRA.PTm.subst_zero] using
    sequence_decode (zero : PTm 2) (x := zero) hi

theorem zero_counts_total_degree (N : PTm n) : Γ ⊢[PRAAx] totalDegree (zeroCounts N) N ≐ zero := by
  refine sum_zero_of_bounded _ _ _ (.allI (.impI ?_))
  simpa only [Syn.shift, subst_zeroCounts, degree_body_at] using zero_counts_at (Syn.shift N) (var 0) Prf.hyp0

theorem zero_counts_exponent (b N : PTm n) : Γ ⊢[PRAAx] substitutedExponent (zeroCounts N) b N ≐ zero := by
  refine sum_zero_of_bounded _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let A := zeroCounts (Syn.shift N)
  let i : PTm (n+1) := var 0
  have atZero := exponent_body_at (Γ := Δ) A (Syn.shift b) i
  have hz := zero_counts_at (Γ := Δ) (Syn.shift N) i Prf.hyp0
  simpa only [Δ, A, i, Syn.shift, subst_zeroCounts, subst_pairT] using
    atZero.eqTrans ((congrMul hz (.eqRefl _)).eqTrans (zero_mul _))

private def weightedCountsBody (g : PTm 2) : PTm 2 :=
  entry (fstT (var 1)) (var 0) * rightParams g

/-- A finite weighted sum of the label multiplicities. -/
def weightedCounts (g : PTm 2) (A x N : PTm n) : PTm n := ap2 (sumF (weightedCountsBody g)) N (pairT A x)

ipra_subst weightedCounts [subst_ap2, subst_pairT]

private theorem weighted_counts_body_at (g : PTm 2) (A x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedCountsBody g) i (pairT A x) ≐ entry A i * inst2 g i x := by
  unfold weightedCountsBody
  rw [inst2_mul']
  refine congrMul ?_ (right_params_at g A x i)
  simp only [inst2, subst_entry, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact entry_congr (fst_pair A x) (.eqRefl i)

/-- Adding multiplicities adds their weighted sums. -/
theorem weighted_counts_merge (g : PTm 2) (A B x N : PTm n) : Γ ⊢[PRAAx]
    weightedCounts g (mergeCounts A B N) x N ≐ weightedCounts g A x N + weightedCounts g B x N := by
  let w := weightedCountsBody g
  refine (sum_congr_bounded w _ _ _ _ (.allI (.impI ?_))).eqTrans
    (sum_pair_params w (pairT A x) (pairT B x) N)
  let A' := Syn.shift A
  let B' := Syn.shift B
  let x' := Syn.shift x
  let N' := Syn.shift N
  let i : PTm (n+1) := var 0
  let Δ := lt i N' :: Γ.map Fm.shift
  have atMerge := weighted_counts_body_at (Γ := Δ) g (mergeCounts A' B' N') x' i
  have atA := (left_params_at (Γ := Δ) w (pairT A' x') (pairT B' x') i).eqTrans
    (weighted_counts_body_at g A' x' i)
  have atB := (right_params_at (Γ := Δ) w (pairT A' x') (pairT B' x') i).eqTrans
    (weighted_counts_body_at g B' x' i)
  have distrib : Δ ⊢[PRAAx] (entry A' i + entry B' i) * inst2 g i x' ≐
      entry A' i * inst2 g i x' + entry B' i * inst2 g i x' := by ipra_ring
  simpa only [Δ, A', B', x', N', i, Syn.shift, subst_pairT, subst_mergeCounts, inst2_addBody] using
    atMerge.eqTrans ((congrMul (merged_counts_at A' B' N' i Prf.hyp0) (.eqRefl _)).eqTrans
      (distrib.eqTrans (congrAdd atA.eqSymm atB.eqSymm)))

theorem weighted_counts_zero (g : PTm 2) (x N : PTm n) : Γ ⊢[PRAAx] weightedCounts g (zeroCounts N) x N ≐ zero := by
  refine sum_zero_of_bounded _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  have atZero := weighted_counts_body_at (Γ := Δ) g (zeroCounts (Syn.shift N)) (Syn.shift x) i
  have hz := zero_counts_at (Γ := Δ) (Syn.shift N) i Prf.hyp0
  simpa only [Δ, i, Syn.shift, subst_zeroCounts, subst_pairT] using
    atZero.eqTrans ((congrMul hz (.eqRefl _)).eqTrans (zero_mul _))

private theorem label_count_params_irrelevant (S x y q N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (labelCounts S x q N) i ≐ entry (labelCounts S y q N) i := by
  refine (label_count_at S x q N i hi).eqTrans (Prf.eqTrans ?_ (label_count_at S y q N i hi).eqSymm)
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift q) :: Γ.map Fm.shift
  simpa only [Δ, Syn.shift, subst_pairT] using
    (count_term_at (Γ := Δ) (Syn.shift S) (Syn.shift x) (Syn.shift i) (var 0)).eqTrans
      (count_term_at (Syn.shift S) (Syn.shift y) (Syn.shift i) (var 0)).eqSymm

def weightOfLabel (g : PTm 2) : PTm 2 := gσ choiceBody (rightParams g)

/-- The sum of a weight over the selected labels, in their original
list order. -/
def weightedLabels (g : PTm 2) (S x q : PTm n) : PTm n :=
  ap2 (sumF (weightOfLabel g)) q (pairT S x)

ipra_subst weightedLabels [subst_ap2, subst_pairT]

theorem weighted_labels_body_at (g : PTm 2) (S x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightOfLabel g) i (pairT S x) ≐ inst2 g (entry S i) x := by
  unfold weightOfLabel
  rw [inst2_gσ]
  exact (right_params_at g S x _).eqTrans (congrInst2 g (choice_body_at S x i) (.eqRefl x))

/-- Group a weight sum by label. This is the bounded arithmetic
change-of-index law used for the projection onto one source row. -/
theorem weighted_label_counts (g : PTm 2) (S b x q N : PTm n) (range : Γ ⊢[PRAAx] labelRange S q N) :
    Γ ⊢[PRAAx] weightedCounts g (labelCounts S b q N) x N ≐ weightedLabels g S x q := by
  refine (Prf.eqTrans ?_ (weighted_choice_histogram (rightParams g) S x q N range).eqSymm)
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let S' := Syn.shift S
  let b' := Syn.shift b
  let x' := Syn.shift x
  let q' := Syn.shift q
  let N' := Syn.shift N
  let i : PTm (n+1) := var 0
  let Δ := lt i N' :: Γ.map Fm.shift
  have hz := weighted_counts_body_at (Γ := Δ) g (labelCounts S' b' q' N') x' i
  have count := (label_count_params_irrelevant (Γ := Δ) S' b' x' q' N' i Prf.hyp0).eqTrans
    (label_count_at S' x' q' N' i Prf.hyp0)
  have select := right_params_at (Γ := Δ) g S' x' i
  have grouped := bucket_at (Γ := Δ) (rightParams g) (pairT S' x') q' i
  simpa only [Δ, S', b', x', q', N', i, Syn.shift, subst_pairT, subst_labelCounts] using
    hz.eqTrans ((congrMul count (.eqRefl _)).eqTrans
      ((mul_comm _ _).eqTrans ((congrMul select.eqSymm (.eqRefl _)).eqTrans grouped.eqSymm)))

theorem weighted_counts_congr (g : PTm 2) (A B x N : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] weightedCounts g A x N ≐ weightedCounts g B x N := by
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  have equal : Δ ⊢[PRAAx] entry (Syn.shift A) i ≐ entry (Syn.shift B) i :=
    .impE h.allOpen.wk Prf.hyp0
  simpa only [Δ, i, Syn.shift, subst_pairT] using
    (weighted_counts_body_at g (Syn.shift A) (Syn.shift x) i).eqTrans
      ((congrMul equal (.eqRefl _)).eqTrans (weighted_counts_body_at g (Syn.shift B) (Syn.shift x) i).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker
