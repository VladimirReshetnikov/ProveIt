import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.AggregateReading
import IPRADerivations.Analysis.RationalArithmetic.Spans.GaussianRationalRowSpan
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankNullityCriterion
import IPRADerivations.Core.SumOrder
import IPRADerivations.Foundations.RuntimePermutationWords
import IPRADerivations.Foundations.RuntimeWordAppend
import IPRADerivations.Geometry.Hyperbox.FiniteMinimum

/-!
# The weighted terminal row support minimum

The subset codes are binary words of length `b`. Each retained row is read
from the original matrix, and an omitted row is replaced by a correctly
shaped zero row. Rank is computed by the Gaussian elimination program.
Weights are natural numerators on a common denominator.

A mask with rank at most `N - q` competes at the sum of the omitted row
weights. All other masks have the sentinel score `1 + total weight`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSupportMinimum

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank subst_rank)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_length sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length subst_length entry_congr)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Geometry.Hyperbox.Optimization (minBudget argmin attained_minimum)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev two : PTm n := succ one

/-- The bit stating whether a given row index belongs to the subset. -/
def retained (mask i : PTm n) : PTm n := digit two mask i

ipra_subst retained [subst_digit]

/-- A row with exactly `N` canonical zero entries. -/
def zeroRow (N : PTm n) : PTm n := sequence (qzero : PTm 2) N zero

ipra_subst zeroRow [subst_sequence]

private def maskData (A N mask : PTm n) : PTm n := pairT N (pairT A mask)

ipra_subst maskData [subst_pairT]

private def maskedRow (A N mask i : PTm n) : PTm n :=
  sel (retained mask i) (entry A i) (zeroRow N)

ipra_subst maskedRow [subst_retained, subst_entry, subst_zeroRow]

private def maskedRowB : PTm 2 :=
  maskedRow (fstT (sndT (var 1))) (fstT (var 1)) (sndT (sndT (var 1))) (var 0)

/-- Rectangular matrix with each omitted row replaced by a zero row. -/
def maskedRows (A b N mask : PTm n) : PTm n :=
  sequence maskedRowB b (maskData A N mask)

ipra_subst maskedRows [subst_sequence, subst_maskData]

private theorem masked_row_at (A b N mask i : PTm n) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] entry (maskedRows A b N mask) i ≐ maskedRow A N mask i := by
  refine (sequence_decode maskedRowB hi).eqTrans ?_
  simp only [maskedRowB, inst2, subst_maskedRow, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hN : Γ ⊢[PRAAx] fstT (maskData A N mask) ≐ N := fst_pair _ _
  have rest : Γ ⊢[PRAAx] sndT (maskData A N mask) ≐ pairT A mask := snd_pair _ _
  ipra_congr (maskedRow (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [(congrFst rest).eqTrans (fst_pair _ _), hN,
      (congrSnd rest).eqTrans (snd_pair _ _), .eqRefl i] using [subst_maskedRow]

/-- The retained row is read literally from the original table. -/
theorem masked_row_retained (A b N mask i : PTm n) (hi : Γ ⊢[PRAAx] lt i b)
    (h : Γ ⊢[PRAAx] retained mask i ≐ one) :
    Γ ⊢[PRAAx] entry (maskedRows A b N mask) i ≐ entry A i :=
  (masked_row_at A b N mask i hi).eqTrans (sel_one h)

/-- The omitted row is read as a canonical zero row of the same width. -/
theorem masked_row_omitted (A b N mask i : PTm n) (hi : Γ ⊢[PRAAx] lt i b)
    (h : Γ ⊢[PRAAx] retained mask i ≐ zero) :
    Γ ⊢[PRAAx] entry (maskedRows A b N mask) i ≐ zeroRow N :=
  (masked_row_at A b N mask i hi).eqTrans (sel_zero h)

/-- The entries of a canonical zero row are the field zero code. -/
theorem zero_row_at (N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (zeroRow N) j ≐ qzero := by
  refine (sequence_decode (qzero : PTm 2) hj).eqTrans ?_
  simp only [inst2, subst_qzero]
  exact .eqRefl _

/-- A rank-bounded subset is eligible for the codimension cut `q`. -/
def eligible (A b N q mask : PTm n) : Fm PTm n :=
  le (rank (maskedRows A b N mask) b N) (monus N q)

private def rankBit (A b N q mask : PTm n) : PTm n :=
  leBit (rank (maskedRows A b N mask) b N) (monus N q)

ipra_subst eligible [subst_le, subst_rank, subst_maskedRows, PTm.subst_monus]
ipra_subst rankBit [leBit, subst_rank, subst_maskedRows, PTm.subst_monus]

/-- Row summand for the weight of the complement. -/
def omittedBody (w : PTm 2) : PTm 2 :=
  inst2 w (var 0) (sndT (var 1)) * monus one (retained (fstT (var 1)) (var 0))

/-- Weight of the complement of a subset. -/
def omittedWeight (w : PTm 2) (b x mask : PTm n) : PTm n :=
  ap2 (sumF (omittedBody w)) b (pairT mask x)

ipra_subst omittedWeight [subst_ap2, subst_pairT]

/-- The invalid score is strictly larger than any complement weight. -/
def sentinel (w : PTm 2) (b x : PTm n) : PTm n := succ (ap2 (sumF w) b x)

ipra_subst sentinel [subst_ap2]

private def cost (w : PTm 2) (A b N q x mask : PTm n) : PTm n :=
  sel (rankBit A b N q mask) (omittedWeight w b x mask) (sentinel w b x)

ipra_subst cost [subst_rankBit, subst_omittedWeight, subst_sentinel]

private def minimumData (A b N q x : PTm n) : PTm n :=
  pairT q (pairT b (pairT N (pairT A x)))

ipra_subst minimumData [subst_pairT]

private def costBody (w : PTm 2) : PTm 2 :=
  let d := var 1
  cost w (fstT (sndT (sndT (sndT d)))) (fstT (sndT d))
    (fstT (sndT (sndT d))) (fstT d) (sndT (sndT (sndT (sndT d)))) (var 0)

private theorem cost_at (w : PTm 2) (A b N q x mask : PTm n) :
    Γ ⊢[PRAAx] inst2 (costBody w) mask (minimumData A b N q x) ≐ cost w A b N q x mask := by
  simp only [costBody, inst2, subst_cost, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let d := minimumData A b N q x
  have hq : Γ ⊢[PRAAx] fstT d ≐ q := fst_pair _ _
  have d₁ : Γ ⊢[PRAAx] sndT d ≐ pairT b (pairT N (pairT A x)) := snd_pair _ _
  have d₂ := (congrSnd d₁).eqTrans (snd_pair b (pairT N (pairT A x)))
  have d₃ := (congrSnd d₂).eqTrans (snd_pair N (pairT A x))
  ipra_congr (cost w (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [(congrFst d₃).eqTrans (fst_pair _ _), (congrFst d₁).eqTrans (fst_pair _ _),
      (congrFst d₂).eqTrans (fst_pair _ _), hq,
      (congrSnd d₃).eqTrans (snd_pair _ _), .eqRefl mask] using [subst_cost]

/-- The common-denominator numerator of the weighted support minimum. -/
def omega (w : PTm 2) (A b N q x : PTm n) : PTm n :=
  minBudget (costBody w) (sentinel w b x) (pw two b) (minimumData A b N q x)

@[simp] theorem subst_omega {m : ℕ} (σ : Fin n → PTm m) (w : PTm 2) (A b N q x : PTm n) :
    Syn.subst σ (omega w A b N q x) =
      omega w (Syn.subst σ A) (Syn.subst σ b) (Syn.subst σ N) (Syn.subst σ q) (Syn.subst σ x) := by
  simp only [omega, minBudget, Search.Finite.subst_mu, subst_sentinel, pw]
  congr 1
  funext i
  fin_cases i <;> simp

/-- A code attaining the minimum when an eligible mask exists. -/
def winner (w : PTm 2) (A b N q x : PTm n) : PTm n :=
  argmin (costBody w) (sentinel w b x) (pw two b) (minimumData A b N q x)

/-- Read the contribution of a single omitted row. -/
theorem omitted_body_at (w : PTm 2) (x mask i : PTm n) :
    Γ ⊢[PRAAx] inst2 (omittedBody w) i (pairT mask x) ≐
      inst2 w i x * monus one (retained mask i) := by
  change Γ ⊢[PRAAx] (Syn.subst ![i, pairT mask x] (omittedBody w)) ≐ _
  simp only [omittedBody, PTm.subst_mul, subst_inst2, PTm.subst_monus, subst_retained,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show Syn.subst ![i, pairT mask x] (one : PTm 2) = one by simp]
  exact congrMul (congrInst2 w (.eqRefl _) (snd_pair _ _))
    (congrMonus (.eqRefl _) (congrAp2 remF
      (congrAp2 quoF (fst_pair _ _) (.eqRefl _)) (.eqRefl _)))

private theorem omitted_lt_sentinel (w : PTm 2) (b x mask : PTm n) :
    Γ ⊢[PRAAx] lt (omittedWeight w b x mask) (sentinel w b x) := by
  apply Order.lt_succ_of_le
  refine sum_le_params _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift, subst_pairT]
  let y := inst2 w (var 0) (Syn.shift x)
  refine le_congr (omitted_body_at w (Syn.shift x) (Syn.shift mask) (var 0)).eqSymm
    (Prf.eqRefl _) ?_
  refine le_congr (Prf.eqRefl _) (Common.mul_one_right y) ?_
  exact Common.mul_le_mul (le_refl y) (Common.monus_le_self _ _)

/-- Every eligible mask gives an upper bound for the computed support minimum. -/
theorem omega_le_omitted (w : PTm 2) (A b N q x mask : PTm n)
    (hm : Γ ⊢[PRAAx] lt mask (pw two b)) (hr : Γ ⊢[PRAAx] eligible A b N q mask) :
    Γ ⊢[PRAAx] le (omega w A b N q x) (omittedWeight w b x mask) := by
  have e := (cost_at w A b N q x mask).eqTrans (sel_one (leBit_of_le hr))
  have below := lt_congr e.eqSymm (Prf.eqRefl _) (omitted_lt_sentinel w b x mask)
  exact le_congr (Prf.eqRefl _) e (.andE₂ (.andE₂ (attained_minimum hm below)))

/-- The returned minimum is attained by an eligible mask once any such mask is supplied. -/
theorem winner_correct (w : PTm 2) (A b N q x mask : PTm n)
    (hm : Γ ⊢[PRAAx] lt mask (pw two b)) (hr : Γ ⊢[PRAAx] eligible A b N q mask) :
    Γ ⊢[PRAAx] lt (winner w A b N q x) (pw two b) ⋏
      (eligible A b N q (winner w A b N q x) ⋏
        (omittedWeight w b x (winner w A b N q x) ≐ omega w A b N q x)) := by
  let k := winner w A b N q x
  have e := (cost_at w A b N q x mask).eqTrans (sel_one (leBit_of_le hr))
  have below := lt_congr e.eqSymm (Prf.eqRefl _) (omitted_lt_sentinel w b x mask)
  have h := attained_minimum hm below
  have hk : Γ ⊢[PRAAx] cost w A b N q x k ≐ omega w A b N q x :=
    (cost_at w A b N q x k).eqSymm.eqTrans h.andE₂.andE₁
  have low : Γ ⊢[PRAAx] lt (omega w A b N q x) (sentinel w b x) :=
    lt_of_le_of_lt (omega_le_omitted w A b N q x mask hm hr)
      (omitted_lt_sentinel w b x mask)
  refine .andI h.andE₁ (.orE (lt_or_le (monus N q) (rank (maskedRows A b N k) b N)) ?_ ?_)
  · have bad : _ :: Γ ⊢[PRAAx] cost w A b N q x k ≐ sentinel w b x :=
      sel_zero (leBit_of_lt Prf.hyp0)
    exact .botE _ (lt_irrefl _ _ (lt_congr (hk.wk.eqSymm.eqTrans bad) (Prf.eqRefl _) low.wk))
  · exact .andI Prf.hyp0 ((sel_one (leBit_of_le Prf.hyp0)).eqSymm.eqTrans hk.wk)

section KernelCut

open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Analysis.GaussianRationalFreeColumnVector (nonzeroVector)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination
  (rowDot dotBody dotData dot_body_at nullRows subst_rowDot subst_dotData)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (nonzero_null_implies_deficit)
open LeanProofs.IPRA.Analysis.GaussianRationalRowSpan (vectorDot)
open LeanProofs.IPRA.Analysis.GaussianRationalMonicReduction (singleton_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_spec)

/-- Every subset digit is a bit. -/
theorem retained_cases (mask i : PTm n) :
    Γ ⊢[PRAAx] (retained mask i ≐ zero) ⋎ (retained mask i ≐ one) := by
  have h : Γ ⊢[PRAAx] lt (retained mask i) two :=
    .andE₂ (divide_spec two (quo mask (pw two i)) (Common.one_le_succ one))
  exact .orE (lt_or_eq_of_le (Order.le_of_lt_succ h))
    (.orI₁ (le_antisymm (Order.le_of_lt_succ Prf.hyp0) (zero_le _))) (.orI₂ Prf.hyp0)

/-- The masked matrix is rectangular whenever the original support table is. -/
theorem masked_rows_shape (A b N mask : PTm n) (hA : Γ ⊢[PRAAx] shape A b N) :
    Γ ⊢[PRAAx] shape (maskedRows A b N mask) b N := by
  refine .andI (sequence_length _ _ _) (.allI (.impI ?_))
  simp only [Syn.shift, subst_maskedRows]
  let r : PTm (n + 1) := var 0
  let A' := Syn.shift A
  let N' := Syn.shift N
  let b' := Syn.shift b
  let m' := Syn.shift mask
  let Δ := lt r b' :: Γ.map Fm.shift
  have rowLength : Δ ⊢[PRAAx] length (entry A' r) ≐ N' :=
    .impE hA.andE₂.allOpen.wk Prf.hyp0
  have read := masked_row_at (Γ := Δ) A' b' N' m' r Prf.hyp0
  refine (congrFst read).eqTrans (.orE (retained_cases m' r) ?_ ?_)
  · exact (congrFst (sel_zero Prf.hyp0)).eqTrans (sequence_length _ _ _)
  · exact (congrFst (sel_one Prf.hyp0)).eqTrans rowLength.wk

private def kernelData (A N l : PTm n) : PTm n := pairT A (pairT N l)

ipra_subst kernelData [subst_pairT]

private def kernelBody : PTm 2 :=
  eqb (rowDot (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)) qzero

private theorem kernel_body_at (A N l i : PTm n) :
    Γ ⊢[PRAAx] inst2 kernelBody i (kernelData A N l) ≐ eqb (rowDot A N l i) qzero := by
  simp only [inst2, kernelBody, subst_eqb, subst_rowDot, subst_qzero, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let d := kernelData A N l
  have first : Γ ⊢[PRAAx] fstT d ≐ A := fst_pair _ _
  have rest : Γ ⊢[PRAAx] sndT d ≐ pairT N l := snd_pair _ _
  ipra_congr (eqb (rowDot (var 0) (var 1) (var 2) (var 3)) qzero : PTm 4)
    with [first, (congrFst rest).eqTrans (fst_pair _ _),
      (congrSnd rest).eqTrans (snd_pair _ _), .eqRefl i]
    using [subst_eqb, subst_rowDot, subst_qzero]

private abbrev binaryRadix : PTm 2 := two

private theorem binary_at (i d : PTm n) : inst2 binaryRadix i d = two := by
  simp [binaryRadix, inst2]

/-- Pack a primitive-recursive row body into a binary word. -/
def packMask (body : PTm 2) (b x : PTm n) : PTm n :=
  MixedRadix.Cd binaryRadix body b x

ipra_subst packMask [MixedRadix.Cd, subst_ap2]

/-- Every digit below the specified cutoff is binary. -/
def binaryDigits (body : PTm 2) (b x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift b) ⟶ lt (inst2 body (var 0) (Syn.shift x)) two)

private theorem binary_places (d i : PTm n) :
    Γ ⊢[PRAAx] MixedRadix.Pl binaryRadix i d ≐ pw two i := by
  refine prod_const_of _ _ _ _ (.allI (.impI ?_))
  simp [binaryRadix, inst2]
  exact .eqRefl _

/-- Packing binary digits yields a word below the exact enumeration cutoff. -/
theorem pack_mask_bound (body : PTm 2) (b x : PTm n) (h : Γ ⊢[PRAAx] binaryDigits body b x) :
    Γ ⊢[PRAAx] lt (packMask body b x) (pw two b) :=
  lt_congr (.eqRefl _) (binary_places _ _) (MixedRadix.code_lt _ _ _ _
    (by simpa only [binaryDigits, binary_at] using h))

/-- Reading a bounded position recovers the original binary digit. -/
theorem pack_mask_at (body : PTm 2) (b x i : PTm n) (h : Γ ⊢[PRAAx] binaryDigits body b x)
    (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] retained (packMask body b x) i ≐ inst2 body i x := by
  let t := monus b (succ i)
  have hb : Γ ⊢[PRAAx] succ i + t ≐ b := (eq_add_of_le hi).eqSymm
  have pack : Γ ⊢[PRAAx] packMask body (succ i + t) x ≐ packMask body b x :=
    congrAp2 (sumF _) hb (.eqRefl _)
  have digits : Γ ⊢[PRAAx] binaryDigits body (succ i + t) x := by
    refine .allI (.impI ?_)
    have span : Γ.map Fm.shift ⊢[PRAAx] Syn.shift (succ i + t) ≐ Syn.shift b := by
      simpa only [Fm.shift, Fm.subst_eq, Syn.shift] using hb.shift
    exact .impE h.allOpen.wk (lt_congr (.eqRefl _) span.wk Prf.hyp0)
  have e := MixedRadix.decode (Γ := Γ) (r := binaryRadix) (d := body) (x := x) (i := i) (t := t)
    (by simpa only [binaryDigits, binary_at] using digits)
  rw [binary_at] at e
  exact (congrAp2 remF (congrAp2 quoF pack (binary_places x i)) (.eqRefl _)).eqSymm.eqTrans e

/-- Pack the original rows annihilating `l` into a single binary subset word. -/
def kernelMask (A b N l : PTm n) : PTm n :=
  packMask kernelBody b (kernelData A N l)

ipra_subst kernelMask [subst_packMask, subst_kernelData]

private theorem kernel_digit_bound (A b N l : PTm n) :
    Γ ⊢[PRAAx] binaryDigits kernelBody b (kernelData A N l) := by
  refine .allI (.impI ?_)
  simp only [Syn.shift, subst_kernelData]
  exact lt_congr (kernel_body_at _ _ _ _).eqSymm (.eqRefl _)
    (Order.lt_succ_of_le (Common.eqb_le_one _ _))

/-- The kernel mask is among the words searched by the minimum. -/
theorem kernel_mask_bound (A b N l : PTm n) :
    Γ ⊢[PRAAx] lt (kernelMask A b N l) (pw two b) :=
  pack_mask_bound _ _ _ (kernel_digit_bound A b N l)

/-- A bit of the concrete mask is exactly the test for vanishing on the null vector. -/
theorem kernel_mask_at (A b N l i : PTm n) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] retained (kernelMask A b N l) i ≐ eqb (rowDot A N l i) qzero :=
  (pack_mask_at _ _ _ _ (kernel_digit_bound A b N l) hi).eqTrans (kernel_body_at _ _ _ _)

private theorem dot_eq_of_row_eq {A B N l i j : PTm n}
    (h : Γ ⊢[PRAAx] entry A i ≐ entry B j) :
    Γ ⊢[PRAAx] rowDot A N l i ≐ rowDot B N l j := by
  refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift, subst_dotData]
  have hs : Γ.map Fm.shift ⊢[PRAAx] entry (Syn.shift A) (Syn.shift i) ≐ entry (Syn.shift B) (Syn.shift j) := by
    simpa only [Fm.shift, Fm.subst_eq, Syn.shift, subst_entry] using h.shift
  refine (dot_body_at _ _ _ _).eqTrans ?_
  exact (qmul_congr (entry_congr hs.wk (.eqRefl _)) (.eqRefl _)).eqTrans
    (dot_body_at _ _ _ _).eqSymm

/-- The computed matrix-row pairing agrees with the pairing of the selected row vector. -/
theorem row_dot_vector (A N l i : PTm n) :
    Γ ⊢[PRAAx] rowDot A N l i ≐ vectorDot N (entry A i) l :=
  dot_eq_of_row_eq (singleton_lookup _).eqSymm

/-- A row encoded by the canonical zero sequence has zero dot product. -/
theorem dot_zero_of_zero_row {A N l i : PTm n} (h : Γ ⊢[PRAAx] entry A i ≐ zeroRow N) :
    Γ ⊢[PRAAx] rowDot A N l i ≐ qzero := by
  refine LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.sum_zero_of_terms
    dotBody N (dotData A l i) (.allI (.impI ?_))
  simp only [Syn.shift, subst_dotData]
  have hs : Γ.map Fm.shift ⊢[PRAAx] entry (Syn.shift A) (Syn.shift i) ≐ zeroRow (Syn.shift N) := by
    simpa only [Fm.shift, Fm.subst_eq, Syn.shift, subst_entry, subst_zeroRow] using h.shift
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hcol : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  have cellZero := (entry_congr hs.wk (.eqRefl _)).eqTrans (zero_row_at (Syn.shift N) (var 0) hcol)
  exact (dot_body_at _ _ _ _).eqTrans
    ((qmul_congr cellZero (.eqRefl _)).eqTrans (qmul_zero_left _))

/-- Retained rows vanish on the given vector, as do the padded rows. -/
theorem kernel_mask_null (A b N l : PTm n) :
    Γ ⊢[PRAAx] nullRows (maskedRows A b N (kernelMask A b N l)) b N l := by
  refine .allI (.impI ?_)
  simp only [Syn.shift, subst_maskedRows, subst_kernelMask]
  let i : PTm (n + 1) := var 0
  let A' := Syn.shift A
  let N' := Syn.shift N
  let b' := Syn.shift b
  let l' := Syn.shift l
  let m := kernelMask A' b' N' l'
  let Δ := lt i b' :: Γ.map Fm.shift
  have read := masked_row_at (Γ := Δ) A' b' N' m i Prf.hyp0
  have bit := kernel_mask_at (Γ := Δ) A' b' N' l' i Prf.hyp0
  refine .orE (Common.eqb_zero_or_one (rowDot A' N' l' i) qzero) ?_ ?_
  · exact dot_zero_of_zero_row (read.wk.eqTrans (sel_zero (bit.wk.eqTrans Prf.hyp0)))
  · exact (dot_eq_of_row_eq (read.wk.eqTrans (sel_one (bit.wk.eqTrans Prf.hyp0)))).eqTrans
      (Common.eq_of_eqb Prf.hyp0)

/-- A nonzero null direction certifies the mask for the first codimension cut. -/
theorem kernel_mask_eligible_one (A b N l : PTm n) (hA : Γ ⊢[PRAAx] shape A b N)
    (hl : Γ ⊢[PRAAx] nonzeroVector l N) :
    Γ ⊢[PRAAx] eligible A b N one (kernelMask A b N l) := by
  let m := kernelMask A b N l
  have deficit := nonzero_null_implies_deficit (maskedRows A b N m) b N l
    (masked_rows_shape A b N m hA) (kernel_mask_null A b N l) hl
  have hN := MixedRadix.pos_of_lt deficit
  exact le_congr (.eqRefl _) ((monus_succ N zero).eqTrans (congrPred (monus_zero N))).eqSymm
    (Order.le_of_lt_succ (lt_congr (.eqRefl _) hN deficit))

/-- The weight of rows visible on a nonzero null direction is at least `Ω₁`. -/
theorem omega_one_le_kernel_visible (w : PTm 2) (A b N x l : PTm n)
    (hA : Γ ⊢[PRAAx] shape A b N) (hl : Γ ⊢[PRAAx] nonzeroVector l N) :
    Γ ⊢[PRAAx] le (omega w A b N one x) (omittedWeight w b x (kernelMask A b N l)) :=
  omega_le_omitted w A b N one x _ (kernel_mask_bound A b N l) (kernel_mask_eligible_one A b N l hA hl)

end KernelCut

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSupportMinimum
