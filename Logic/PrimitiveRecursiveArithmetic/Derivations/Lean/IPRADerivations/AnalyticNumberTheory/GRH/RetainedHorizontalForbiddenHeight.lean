import IPRADerivations.AnalyticNumberTheory.GRH.RetainedSelectedMeshSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalContourClearance
import IPRADerivations.Probability.MedianWeighted
import IPRADerivations.Foundations.BoundedSyntax
import IPRADerivations.Foundations.FilteredEnumeration
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.SumSplit

/-! # Bounded forbidden heights at the original report safety radius -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalForbiddenHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (le_add_ad)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit bit_subst formula_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_lt_of_kept sel sel_spec)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open GaussianRationalL1 (rawDen rawGaussian)
open ComplexLogarithmRemainder (im)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedHorizontalContourClearance (rootGapNumerator rootGapDenominator)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The safety radius in units of the prescribed mesh. -/
def radiusSteps (R : PTm n) : PTm n := num 1024*succ (length R)*succ (length R)

theorem height_divisions_factor (R : PTm n) :
    Γ ⊢[PRAAx] reportHeightDivisions R ≐ safetyDenominator R*radiusSteps R := by
  let z := succ (length R)
  have cube : Γ ⊢[PRAAx] pw z (num 3) ≐ z*z*z :=
    (pw_succ z two).eqTrans (congrMul (Common.pw_two z) (.eqRefl z))
  have square := Common.pw_two (Γ := Γ) (num 1024 : PTm n)
  exact (congrMul square cube).eqTrans (by dsimp only [safetyDenominator,radiusSteps,z]; ipra_ring)

/-- The same signed numerator used by the original horizontal guard. -/
def signedGap (J R b r : PTm n) (top : Bool) : PTm n :=
  let M := reportHeightDivisions R
  let U := J*M+b
  rootGapNumerator M (if top then U else zero) (if top then zero else U) r

/-- A root occurrence rules out this mark on the specified signed side. -/
def forbidden (J R b r : PTm n) (top : Bool) : Fm PTm n :=
  lt (safetyDenominator R*signedGap J R b r top)
    (one*rootGapDenominator (reportHeightDivisions R) r)

private theorem deficit_to_radius (J R b r : PTm n) (top : Bool)
    (bad : Γ ⊢[PRAAx] forbidden J R b r top) :
    Γ ⊢[PRAAx] lt (signedGap J R b r top) (radiusSteps R*rawDen r) := by
  let G := safetyDenominator R
  let K := radiusSteps R
  let d := rawDen r
  have e : Γ ⊢[PRAAx] one*rootGapDenominator (reportHeightDivisions R) r ≐ G*(K*d) :=
    (one_mul _).eqTrans ((congrMul (height_divisions_factor R) (.eqRefl d)).eqTrans (mul_assoc _ _ _))
  exact Order.lt_of_mul_lt_mul_left (lt_congr (.eqRefl _) e bad)

private def coordinate (J R b r : PTm n) (top : Bool) : PTm n :=
  rawDen r*(J*reportHeightDivisions R+b)+
    reportHeightDivisions R*(if top then (im (rawGaussian r)).neg else (im (rawGaussian r)).pos)

private def rootHeight (R r : PTm n) (top : Bool) : PTm n :=
  reportHeightDivisions R*(if top then (im (rawGaussian r)).pos else (im (rawGaussian r)).neg)

private theorem ad_congr {a b c d : PTm n} (h : Γ ⊢[PRAAx] a ≐ c) (j : Γ ⊢[PRAAx] b ≐ d) :
    Γ ⊢[PRAAx] ad a b ≐ ad c d := by
  ipra_congr (ad (var 0) (var 1) : PTm 2) with [h,j] using [ad]

private theorem ad_swap (a b : PTm n) : Γ ⊢[PRAAx] ad a b ≐ ad b a :=
  add_comm _ _

private theorem gap_coordinates (J R b r : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] signedGap J R b r top ≐ ad (coordinate J R b r top) (rootHeight R r top) := by
  cases top <;> simp only [signedGap,rootGapNumerator,coordinate,rootHeight,if_true,if_false,Bool.false_eq_true]
  · exact (ad_swap _ _).eqTrans (ad_congr (.eqRefl _) (by ipra_ring))
  · exact ad_congr (.eqRefl _) (by ipra_ring)

private theorem add_le_lt {a b c d : PTm n} (h : Γ ⊢[PRAAx] le a b) (g : Γ ⊢[PRAAx] lt c d) :
    Γ ⊢[PRAAx] lt (a+c) (b+d) :=
  le_congr (add_succ _ _) (.eqRefl _) (add_le_add₂ h g)

/-- For a fixed returned occurrence and side, any two marks ruled out by
the original safety radius differ by fewer than twice that radius in
mesh units. This is an object iPRA inequality on the actual indices. -/
theorem forbidden_span (J R b c r : PTm n) (top : Bool)
    (hb : Γ ⊢[PRAAx] forbidden J R b r top)
    (hc : Γ ⊢[PRAAx] forbidden J R c r top) :
    Γ ⊢[PRAAx] lt c (b+two*radiusSteps R) := by
  let x := coordinate J R b r top
  let y := coordinate J R c r top
  let z := rootHeight R r top
  let d := rawDen r
  let K := radiusSteps R
  have gap_b : Γ ⊢[PRAAx] lt (ad x z) (K*d) :=
    lt_congr (gap_coordinates J R b r top) (.eqRefl _) (deficit_to_radius J R b r top hb)
  have gap_c : Γ ⊢[PRAAx] lt (ad y z) (K*d) :=
    lt_congr (gap_coordinates J R c r top) (.eqRefl _) (deficit_to_radius J R c r top hc)
  have gaps : Γ ⊢[PRAAx] lt (ad x z+ad y z) (d*(two*K)) :=
    lt_congr (.eqRefl _) (by ipra_ring) (add_le_lt (le_of_lt gap_b) gap_c)
  have xz : Γ ⊢[PRAAx] le z (x+ad x z) :=
    le_congr (.eqRefl _) (congrAdd (.eqRefl _) (ad_swap z x)) (le_add_ad z x)
  have bound : Γ ⊢[PRAAx] le y (x+(ad x z+ad y z)) :=
    le_trans (le_add_ad y z) (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (ad y z) xz))
  have early : Γ ⊢[PRAAx] lt y (coordinate J R (b+two*K) r top) :=
    lt_congr (.eqRefl _) (by dsimp only [x,coordinate,d]; ipra_ring)
      (lt_of_le_of_lt bound (add_le_lt (le_refl x) gaps))
  refine .orE (lt_or_le c (b+two*K)) Prf.hyp0 ?_
  have reverse : le (b+two*K) c :: Γ ⊢[PRAAx] le (coordinate J R (b+two*K) r top) y :=
    add_le_add_right _ (mul_le_mul_left d (add_le_add_left (J*reportHeightDivisions R) Prf.hyp0))
  exact le_lt_absurd _ reverse early.wk

ipra_subst safetyDenominator [PTm.subst_num]
ipra_subst reportHeightDivisions [PTm.subst_num]

@[simp] theorem subst_signedGap {m : ℕ} (σ : Fin n → PTm m) (J R b r : PTm n) (top : Bool) :
    Syn.subst σ (signedGap J R b r top) =
      signedGap (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ b) (Syn.subst σ r) top := by
  cases top <;> simp only [signedGap,Bool.false_eq_true,if_false,if_true,PTm.subst_zero,
    PTm.subst_add,PTm.subst_mul,subst_reportHeightDivisions,RetainedHorizontalContourClearance.subst_rootGapNumerator]

private def strictTest : BFm 2 := BFm.lt (var 0) (var 1)

/-- A bit of one means strict failure of the actual original signed guard. -/
def forbiddenBit (J R b r : PTm n) (top : Bool) : PTm n :=
  bit strictTest ![safetyDenominator R*signedGap J R b r top,
    one*rootGapDenominator (reportHeightDivisions R) r]

@[simp] theorem subst_forbiddenBit {m : ℕ} (σ : Fin n → PTm m) (J R b r : PTm n) (top : Bool) :
    Syn.subst σ (forbiddenBit J R b r top) =
      forbiddenBit (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ b) (Syn.subst σ r) top := by
  simp only [forbiddenBit,bit_subst]
  congr 1
  funext i
  fin_cases i <;> change Syn.subst σ (_*_) = _*_ <;>
    simp only [PTm.subst_mul,subst_signedGap,subst_safetyDenominator,subst_reportHeightDivisions,
      RetainedHorizontalContourClearance.subst_rootGapDenominator,one,PTm.subst_succ,PTm.subst_zero]

private theorem strict_reflection (a b : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (bit strictTest ![a,b] ≐ one) (lt a b) := by
  have h := bounded_reflection (Γ := Γ) strictTest ![a,b]
  rw [← formula_subst] at h
  simpa only [strictTest,BFm.lt,BFm.le,BFm.subst,LeanProofs.IPRA.Foundations.BoundedSyntax.formula,
    PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,lt,le] using h

theorem forbidden_bit_one_iff (J R b r : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] Fm.iff (forbiddenBit J R b r top ≐ one) (forbidden J R b r top) :=
  strict_reflection _ _

theorem forbidden_bit_cases (J R b r : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] (forbiddenBit J R b r top ≐ zero) ⋎ (forbiddenBit J R b r top ≐ one) :=
  LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases strictTest _

def countData (J R r : PTm n) : PTm n := pairT (pairT J R) r

def countBody (top : Bool) : PTm 2 :=
  let p := fstT (var 1)
  forbiddenBit (fstT p) (sndT p) (var 0) (sndT (var 1)) top

/-- The bounded rank counts the forbidden marks of this occurrence and
sign, including both ends of the original grid. -/
def forbiddenCount (J R r : PTm n) (top : Bool) : PTm n :=
  rank (countBody top) (succ (reportHeightDivisions R)) (countData J R r)

theorem count_body_at (J R b r : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (countBody top) b (countData J R r) ≐ forbiddenBit J R b r top := by
  simp only [inst2,countBody,subst_forbiddenBit,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) (pairT J R) r
  ipra_congr (forbiddenBit (var 0) (var 1) (var 2) (var 3) top : PTm 4)
    with [p.fstE,p.sndE,.eqRefl b,snd_pair _ _] using [countData,subst_forbiddenBit]

private theorem forbidden_of_kept (J R b r : PTm n) (top : Bool)
    (kept : Γ ⊢[PRAAx] neg (inst2 (countBody top) b (countData J R r) ≐ zero)) :
    Γ ⊢[PRAAx] forbidden J R b r top := by
  refine .orE (forbidden_bit_cases J R b r top) ?_
    ((forbidden_bit_one_iff J R b r top).wk.iffMp Prf.hyp0)
  exact .botE _ (.impE kept.wk ((count_body_at J R b r top).eqTrans Prf.hyp0))

private theorem rank_span_bound (K : PTm 2) (x A B : PTm n) :
    Γ ⊢[PRAAx] le (rank K (A+B) x) (rank K A x+B) := by
  let g := sgB K
  have tail : Γ ⊢[PRAAx] le (ap2 (sumF (offB g)) B (pairT A x)) (B*one) := by
    refine sum_le_uniform_bound (offB g) (.allI (.impI ?_))
    rw [show Syn.shift (pairT A x) = pairT (Syn.shift A) (Syn.shift x) by
      simp only [Syn.shift,subst_pairT]]
    refine le_congr (inst2_offB_pair g _ _ _).eqSymm (.eqRefl _) ?_
    unfold g
    rw [inst2_sgB]
    simpa only [Syn.shift, one, PTm.subst_succ, PTm.subst_zero] using Common.sg_le_one (inst2 K (Syn.shift A + var 0) (Syn.shift x))
  have h := add_le_add_left (rank K A x) (le_congr (.eqRefl _) (Common.mul_one_right B) tail)
  exact le_congr (sum_split g A B x).eqSymm (.eqRefl _) h

/-- For one side and one root, the number of excluded original grid marks
is at most twice the safety radius in mesh units. The proof compares the
first excluded mark with the one at that purported rank. -/
theorem forbidden_count_bound (J R r : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] le (forbiddenCount J R r top) (two*radiusSteps R) := by
  let K := countBody top
  let p := countData J R r
  let N := succ (reportHeightDivisions R)
  let W := two*radiusSteps R
  let C := rank K N p
  refine .orE (lt_or_le W C) ?_ Prf.hyp0
  let Δ := lt W C :: Γ
  have big : Δ ⊢[PRAAx] lt W C := .hyp0
  have positive : Δ ⊢[PRAAx] lt zero C := lt_of_le_of_lt (zero_le W) big
  let i := sel K zero N p
  let j := sel K W N p
  have hi := sel_spec K positive
  have hj := sel_spec K big
  have between : Δ ⊢[PRAAx] lt j (i+W) :=
    forbidden_span J R i j r top (forbidden_of_kept J R i r top hi.andE₂.andE₁)
      (forbidden_of_kept J R j r top hj.andE₂.andE₁)
  have increase := rank_lt_of_kept K hj.andE₂.andE₁ between
  have cap : Δ ⊢[PRAAx] le (rank K (i+W) p) W :=
    le_congr (.eqRefl _) ((congrAdd hi.andE₂.andE₂ (.eqRefl W)).eqTrans (zero_add W))
      (rank_span_bound K p i W)
  exact lt_irrefl W _ (lt_congr hj.andE₂.andE₂ (.eqRefl _) (lt_of_lt_of_le increase cap))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalForbiddenHeight
