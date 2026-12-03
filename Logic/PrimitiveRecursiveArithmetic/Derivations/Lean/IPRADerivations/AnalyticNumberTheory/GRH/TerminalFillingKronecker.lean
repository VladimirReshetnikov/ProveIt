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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker
