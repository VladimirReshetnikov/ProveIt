import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedExponentialFoldComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterCommonTaylorRow
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedOuterWindowRootBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterTaylorMeshRetiming
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RSA

import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonPoleTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedLocalTermCountBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorDegreeRefinement

/-!
# Exact common sampling schedule at a rational point near the report center

The degree stage grows exponentially in the inputs. The common cutoff is
geometric in a linear function of those inputs, so its logarithmic row
radius is linear. The original Taylor degree and clocks can pay both.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLocalComparisonSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (termCountFor coefficientPrecisionFor strictBinaryLength)
open NonprincipalTaylorCoefficientProgram (cutoff)
open RawCharacterPrunedSampling (shortCutoff inputPrecision)
open RetainedTaylorCommonSampling (rootClock logClock)
open RawCharacterTaylorMeshRetiming (meshPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

def scale (q J s R : PTm n) : PTm n := ((q+one)+(J+num 12))+(s+R+num 1024)
def degreeStage (q J s R : PTm n) : PTm n := unit (scale q J s R)
def shell (q J s R : PTm n) : PTm n := num 16*scale q J s R
def radius (q J s R : PTm n) : PTm n := binaryLength q+two*shell q J s R
def precision (q J s R : PTm n) : PTm n := inputPrecision s (shortCutoff q (shell q J s R))

theorem scale_lower (q J s R : PTm n) :
    let u := scale q J s R
    Γ ⊢[PRAAx] le (num 1024) u ⋏ le (succ q) u ⋏ le (J+num 12) u ⋏ le s u ⋏ le R u := by
  let A := q+one
  let B := J+num 12
  let C := s+R+num 1024
  have hu : Γ ⊢[PRAAx] le C (scale q J s R) := le_add_left C (A+B)
  exact .andI (le_trans (le_add_left _ _) hu)
    (.andI (le_congr (succ_eq_add_one q).eqSymm (.eqRefl _) (le_trans (le_add_right A B) (le_add_right _ C)))
      (.andI (le_trans (le_add_left B A) (le_add_right _ C))
        (.andI (le_trans (le_trans (le_add_right s R) (le_add_right _ (num 1024))) hu)
          (le_trans (le_trans (le_add_left R s) (le_add_right _ (num 1024))) hu))))

private theorem unit_mono {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (unit a) (unit b) := pw_le_pw_exp Common.one_le_two h

private theorem product_budget {a b u v : PTm n} (ha : Γ ⊢[PRAAx] le a (unit u))
    (hb : Γ ⊢[PRAAx] le b (unit v)) :
    Γ ⊢[PRAAx] le (a*b) (unit (u+v)) :=
  le_congr (.eqRefl _) (pw_add two u v).eqSymm (le_mul_mono ha hb)

private theorem length_budget (a u : PTm n) (h : Γ ⊢[PRAAx] le a (unit u)) :
    Γ ⊢[PRAAx] le (binaryLength a) u := by
  refine .orE (lt_or_le u (binaryLength a)) ?_ Prf.hyp0
  exact .botE _ (.impE (binary_length_minimal a u Prf.hyp0) h.wk)

private theorem stage_large (q J s R : PTm n) :
    Γ ⊢[PRAAx] le (num 256*scale q J s R) (degreeStage q J s R) := by
  let u := scale q J s R
  let v := monus u (num 9)
  have h1024 := (scale_lower (Γ := Γ) q J s R).andE₁
  have h16 : Γ ⊢[PRAAx] le (num 16) u :=
    le_trans (le_of_eq_add (d := num 1008) (by ipra_ring)) h1024
  have h9 : Γ ⊢[PRAAx] le (num 9) u :=
    le_trans (le_of_eq_add (d := num 7) (by ipra_ring)) h16
  have e : Γ ⊢[PRAAx] u ≐ num 9+v := eq_add_of_le h9
  have ee := natEq e
  have lo : Γ ⊢[PRAAx] le (num 256*u) (num 512*succ v) := by
    ipra_le 256*sl h16 using rw [ee]; ring
  have rhs : Γ ⊢[PRAAx] unit u ≐ num 512*unit v :=
    (congrAp2 powF e (.eqRefl _)).eqTrans
      ((pw_add two (num 9) v).eqTrans (congrMul (pw_numeral 2 9) (.eqRefl _)))
  exact le_trans lo (le_congr (.eqRefl _) rhs.eqSymm
    (mul_le_mul_left (num 512) (RationalClosure.succ_le_two_pow v)))

private theorem radius_upper (q J s R : PTm n) :
    Γ ⊢[PRAAx] le (radius q J s R) (num 33*scale q J s R) := by
  have qcap := le_trans (le_succ_self q) (scale_lower (Γ := Γ) q J s R).andE₂.andE₁
  have h := le_trans (binary_length_correct (Γ := Γ) q).andE₂ qcap
  dsimp only [radius,shell]
  ipra_le sl h

private theorem precision_upper (q J s R : PTm n) :
    Γ ⊢[PRAAx] le (precision q J s R) (num 34*scale q J s R) := by
  let u := scale q J s R
  let t := shell q J s R
  let H := shortCutoff q t
  have lo := scale_lower (Γ := Γ) q J s R
  have qcap : Γ ⊢[PRAAx] le q (unit u) :=
    le_trans (le_trans (le_succ_self q) lo.andE₂.andE₁)
      (le_trans (le_succ_self u) (RationalClosure.succ_le_two_pow u))
  have hH : Γ ⊢[PRAAx] le H (unit (u+two*t)) :=
    product_budget qcap (le_refl (unit (two*t)))
  have len := length_budget H (u+two*t) hH
  have hs := lo.andE₂.andE₂.andE₂.andE₁
  dsimp only [precision,inputPrecision]
  have e : Γ ⊢[PRAAx] le (s+binaryLength H) (num 34*u) := by
    dsimp only [t,shell] at len
    ipra_le sl hs + sl len
  exact e

private theorem mesh_upper (q J s R : PTm n) :
    Γ ⊢[PRAAx] le (meshPrecision (precision q J s R) (radius q J s R))
      (num 101*scale q J s R) := by
  let u := scale q J s R
  let P := precision q J s R
  let B := radius q J s R
  have lo := (scale_lower (Γ := Γ) q J s R).andE₁
  have h3u : Γ ⊢[PRAAx] le (num 3) u :=
    le_trans (le_of_eq_add (d := num 1021) (by ipra_ring)) lo
  have three : Γ ⊢[PRAAx] le (num 3) (unit two) :=
    le_congr (.eqRefl _) (pw_numeral 2 2).eqSymm (le_succ_self (num 3))
  have hB : Γ ⊢[PRAAx] le (pw (num 3) B) (unit (two*B)) :=
    le_congr (.eqRefl _) (LeanProofs.IPRA.AnalyticNumberTheory.RSA.pw_mul two two B)
      (pw_le_pw B three)
  have twoCap : Γ ⊢[PRAAx] le two (unit one) :=
    le_congr (.eqRefl _) (Common.pw_one two).eqSymm (le_refl two)
  have m := length_budget (pw (num 3) B*two) (two*B+one) (product_budget hB twoCap)
  have hb := radius_upper (Γ := Γ) q J s R
  have hp := precision_upper (Γ := Γ) q J s R
  change Γ ⊢[PRAAx] le (P+(binaryLength (pw (num 3) B*two)+two)) (num 101*u)
  ipra_le sl hp + 2*sl hb + sl m + sl h3u

/-- The inequalities used by the two literal short-prefix comparisons.
The row cap uses the logarithm of the geometric cutoff. -/
structure Bounds (Γ : List (Fm PTm n)) (q J s R : PTm n) : Prop where
  rawCutoff : Γ ⊢[PRAAx] le s (shell q J s R)
  start : Γ ⊢[PRAAx] le R (shortCutoff q (shell q J s R))
  taylorCutoff : Γ ⊢[PRAAx] le (shortCutoff q (shell q J s R))
    (cutoff q J (coefficientPrecisionFor q J (degreeStage q J s R)))
  degreePayment : Γ ⊢[PRAAx] le (termCountFor q J (degreeStage q J s R)*unit s)
    (shortCutoff q (shell q J s R))
  taylorStage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) (degreeStage q J s R)
  root : Γ ⊢[PRAAx] le (phasePrecisionFloor (precision q J s R)) (rootClock q J (degreeStage q J s R))
  mesh : Γ ⊢[PRAAx] le (meshPrecision (precision q J s R) (radius q J s R))
    (logClock q J (degreeStage q J s R))
  factorial : Γ ⊢[PRAAx] le (precision q J s R+one+num 4*radius q J s R)
    (termCountFor q J (degreeStage q J s R))

private theorem stage_le_termCount (q J k : PTm n) : Γ ⊢[PRAAx] le k (termCountFor q J k) := by
  let a := anchor J
  let ν := unit (num 7)*a
  let x := strictBinaryLength (two*(unit (num 11)*succ q*pw (succ a) two)*ν)
  have νpos : Γ ⊢[PRAAx] le one ν :=
    Common.one_le_mul _ _ (unit_positive (num 7)) (QuarticTaylorBudgets.anchor_positive J)
  exact le_trans (le_add_right k x) (le_congr (one_mul _) (.eqRefl _)
    (mul_le_mul_right (k+x) νpos))

theorem bounds (q J s R : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hM : Γ ⊢[PRAAx] le (termCountFor q J (degreeStage q J s R)) (unit (num 21*scale q J s R))) :
    Bounds Γ q J s R := by
  let u := scale q J s R
  let k := degreeStage q J s R
  let t := shell q J s R
  let H := shortCutoff q t
  let M := termCountFor q J k
  let S := coefficientPrecisionFor q J k
  let P := precision q J s R
  let B := radius q J s R
  have lo := scale_lower (Γ := Γ) q J s R
  have hs : Γ ⊢[PRAAx] le s u := lo.andE₂.andE₂.andE₂.andE₁
  have hR : Γ ⊢[PRAAx] le R u := lo.andE₂.andE₂.andE₂.andE₂
  have hu1 : Γ ⊢[PRAAx] le one u :=
    le_trans (le_of_eq_add (d := num 1023) (by ipra_ring)) lo.andE₁
  have hu526 : Γ ⊢[PRAAx] le (num 526) u :=
    le_trans (le_of_eq_add (d := num 498) (by ipra_ring)) lo.andE₁
  have hu543 : Γ ⊢[PRAAx] le (num 543) u :=
    le_trans (le_of_eq_add (d := num 481) (by ipra_ring)) lo.andE₁
  have large : Γ ⊢[PRAAx] le (num 256*u) k := stage_large q J s R
  have kS : Γ ⊢[PRAAx] le k S := le_trans (le_succ_self _) (le_add_right _ _)
  have kM := stage_le_termCount (Γ := Γ) q J k
  have huH : Γ ⊢[PRAAx] le (unit (two*t)) H :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (two*t)) hq)
  have hu : Γ ⊢[PRAAx] le u (two*t) := by dsimp only [t,shell]; ipra_le 31*sl (zero_le u)
  have start : Γ ⊢[PRAAx] le R H :=
    le_trans hR (le_trans (le_succ_self u)
      (le_trans (RationalClosure.succ_le_two_pow u) (le_trans (unit_mono hu) huH)))
  have taylorClock : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k := by
    apply le_trans _ large
    dsimp only [RetainedTaylorEvaluationName.clock]
    ipra_le sl hs + sl hu543 + 254*sl (zero_le u)
  have innerPower : Γ ⊢[PRAAx] le (unit (two*t)) (unit (succ S)) := by
    apply unit_mono
    have ht : Γ ⊢[PRAAx] le (two*t) (num 256*u) := by dsimp only [t,shell]; ipra_le 224*sl (zero_le u)
    exact le_trans (le_trans ht large) (le_trans kS (le_succ_self S))
  have hcut : Γ ⊢[PRAAx] le H (cutoff q J S) :=
    mul_le_mul_left q (le_trans innerPower
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (succ S)) (le_add_left one (anchor J)))))
  have pay : Γ ⊢[PRAAx] le (M*unit s) H := by
    have hsmall : Γ ⊢[PRAAx] le (num 21*u+s) (two*t) := by
      dsimp only [t,shell]
      ipra_le sl hs + 10*sl (zero_le u)
    exact le_trans (product_budget hM (unit_mono (le_refl s)))
      (le_trans (unit_mono hsmall) huH)
  have hp := precision_upper (Γ := Γ) q J s R
  have hB := radius_upper (Γ := Γ) q J s R
  have root : Γ ⊢[PRAAx] le (phasePrecisionFloor P) (rootClock q J k) := by
    have h : Γ ⊢[PRAAx] le (phasePrecisionFloor P) (num 256*u) := by
      dsimp only [phasePrecisionFloor]
      ipra_le sl hp + sl hu526 + 221*sl (zero_le u)
    exact le_trans (le_trans h large) (le_trans kS
      (le_trans (le_add_right S two) (le_add_right (S+two) _)))
  have mesh : Γ ⊢[PRAAx] le (meshPrecision P B) (logClock q J k) :=
    le_trans (mesh_upper q J s R) (le_trans (by ipra_le 155*sl (zero_le u))
      (le_trans large (le_trans kS (le_add_right S _))))
  have factorial : Γ ⊢[PRAAx] le (P+one+num 4*B) M := by
    have h : Γ ⊢[PRAAx] le (P+one+num 4*B) (num 256*u) := by
      ipra_le sl hp + sl hu1 + 4*sl hB + 89*sl (zero_le u)
    exact le_trans (le_trans h large) kM
  have ht : Γ ⊢[PRAAx] le s t := le_trans hs (by dsimp only [t,shell]; ipra_le 15*sl (zero_le u))
  exact ⟨ht,start,hcut,pay,taylorClock,root,mesh,factorial⟩

open RawCharacterCommonTaylorRow (meshPrecisionAtRadius)

private def cube (x : PTm n) : PTm n := x*x*x
ipra_subst cube

private def cubicStage (v : PTm n) : Fm PTm n :=
  le (num 268435456*cube (num 1024+v)) (unit (num 1024+v))

ipra_subst cubicStage

private theorem cubicStage_zero : Γ ⊢[PRAAx] cubicStage (zero : PTm n) := by
  have two10 : Γ ⊢[PRAAx] unit (num 10) ≐ (num 1024 : PTm n) := pw_numeral 2 10
  have two28 : Γ ⊢[PRAAx] unit (num 28) ≐ (num 268435456 : PTm n) := pw_numeral 2 28
  let x : PTm n := num 10
  let y : PTm n := num 28
  have p₁ := (pw_add (Γ := Γ) two y x).eqSymm
  have p₂ := (pw_add (Γ := Γ) two (y+x) x).eqSymm
  have p₃ := (pw_add (Γ := Γ) two (y+x+x) x).eqSymm
  have powers := (congrMul ((congrMul p₁ (.eqRefl (unit x))).eqTrans p₂) (.eqRefl (unit x))).eqTrans p₃
  have e : Γ ⊢[PRAAx] num 268435456*cube (num 1024+zero) ≐ unit (num 58) := by
    have lhs : Γ ⊢[PRAAx] num 268435456*cube (num 1024+zero) ≐
        ((unit y*unit x)*unit x)*unit x := by
      unfold cube
      have pre := (add_zero (num 1024)).eqTrans two10.eqSymm
      exact (congrMul two28.eqSymm (congrMul (congrMul pre pre) pre)).eqTrans (by ipra_ring)
    exact lhs.eqTrans (powers.eqTrans (congrAp2 powF (by dsimp only [x,y]; ipra_ring) (.eqRefl two)))
  exact le_congr e.eqSymm (.eqRefl _) (unit_mono
    (le_of_eq_add (d := num 966) (by ipra_ring)))

private theorem cubicStage_succ (v : PTm n) (h : Γ ⊢[PRAAx] cubicStage v) :
    Γ ⊢[PRAAx] cubicStage (succ v) := by
  let x := num 1024+v
  have h7 : Γ ⊢[PRAAx] le (num 7) x :=
    le_trans (le_of_eq_add (d := num 1017) (by ipra_ring)) (le_add_right _ _)
  have hx : Γ ⊢[PRAAx] le one x :=
    le_trans (le_of_eq_add (d := num 6) (by ipra_ring)) h7
  have hxsq : Γ ⊢[PRAAx] le x (x*x) :=
    le_congr (one_mul x) (.eqRefl _) (mul_le_mul_right x hx)
  have h1sq := le_trans hx hxsq
  have e : Γ ⊢[PRAAx] num 1024+succ v ≐ succ x := by dsimp only [x]; ipra_ring
  have upper : Γ ⊢[PRAAx] le (cube (succ x)) (cube x+num 7*(x*x)) := by
    unfold cube
    ipra_le 3*sl hxsq + sl h1sq
  have hCube : Γ ⊢[PRAAx] le (num 7*(x*x)) (cube x) :=
    le_congr (.eqRefl _) (by unfold cube; ipra_ring) (mul_le_mul_right (x*x) h7)
  have hPoly : Γ ⊢[PRAAx] le (cube (succ x)) (two*cube x) :=
    le_trans upper (by unfold cube at *; ipra_le sl hCube)
  have payment := mul_le_mul_left (num 268435456) hPoly
  have base : Γ ⊢[PRAAx] le (num 268435456*cube x) (unit x) := h
  have double : Γ ⊢[PRAAx] le ((num 268435456*cube x)*two) (unit (succ x)) :=
    le_congr (.eqRefl _) (pw_succ two x).eqSymm (mul_le_mul_right two base)
  have out : Γ ⊢[PRAAx] le (num 268435456*cube (succ x)) (unit (succ x)) :=
    le_trans payment (le_congr (by ipra_ring) (.eqRefl _) double)
  have left := congrMul (.eqRefl (num 268435456)) (congrMul (congrMul e e) e)
  have right := congrAp2 powF e (.eqRefl two)
  exact le_congr left.eqSymm right.eqSymm out

private theorem cubic_stage_large (u : PTm n) (h1024 : Γ ⊢[PRAAx] le (num 1024) u) :
    Γ ⊢[PRAAx] le (num 268435456*cube u) (unit u) := by
  have all : Γ ⊢[PRAAx] .all (cubicStage (var 0)) := by
    ipra_qfind [subst_cubicStage]
    · exact cubicStage_zero
    · exact cubicStage_succ _ Prf.hyp0
  let v := monus u (num 1024)
  have bound : Γ ⊢[PRAAx] cubicStage v := by
    simpa only [subst_cubicStage,Syn.subst_var,Syn.inst_zero] using all.allE v
  have e : Γ ⊢[PRAAx] u ≐ num 1024+v := eq_add_of_le h1024
  exact le_congr (congrMul (.eqRefl _) (congrMul (congrMul e e) e)).eqSymm
    (congrAp2 powF e (.eqRefl two)).eqSymm bound

private theorem numerical_row_guards (q J s R L B P : PTm n)
    (hL : Γ ⊢[PRAAx] le L (anchor J))
    (hB : Γ ⊢[PRAAx] le B (num 16385*scale q J s R))
    (hP : Γ ⊢[PRAAx] le P (num 16386*scale q J s R)) :
    let k := degreeStage q J s R
    Γ ⊢[PRAAx] le (meshPrecisionAtRadius P B L) k ⋏ le (succ (P+one+num 4*(B*L))) k := by
  let u := scale q J s R
  have lo := scale_lower (Γ := Γ) q J s R
  have big := cubic_stage_large u lo.andE₁
  have hu1 : Γ ⊢[PRAAx] le one u :=
    le_trans (le_of_eq_add (d := num 1023) (by ipra_ring)) lo.andE₁
  have uSq : Γ ⊢[PRAAx] le u (u*u) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right u hu1)
  have sqCube : Γ ⊢[PRAAx] le (u*u) (cube u) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (u*u) hu1)
  have uCube := le_trans uSq sqCube
  have oneCube := le_trans hu1 uCube
  have hA : Γ ⊢[PRAAx] le (anchor J) (num 1024*(u*u)) := by
    unfold anchor
    have ub := lo.andE₂.andE₂.andE₁
    have ee : Γ ⊢[PRAAx] pw (J+num 12) two ≐ (J+num 12)*(J+num 12) :=
      (pw_succ (J+num 12) one).eqTrans (congrMul (Common.pw_one _) (.eqRefl _))
    exact le_congr (congrMul (pw_numeral 2 10) ee).eqSymm (.eqRefl _)
      (mul_le_mul_left (num 1024) (le_mul_mono ub ub))
  have Lsq := le_trans hL hA
  have Lcube := le_trans Lsq (mul_le_mul_left (num 1024) sqCube)
  have rad : Γ ⊢[PRAAx] le (B*L) (num 16778240*cube u) :=
    le_congr (.eqRefl _) (by unfold cube; ipra_ring) (le_mul_mono hB Lsq)
  have prec : Γ ⊢[PRAAx] le P (num 16386*cube u) :=
    le_trans hP (mul_le_mul_left (num 16386) uCube)
  have three : Γ ⊢[PRAAx] le (num 3) (unit two) :=
    le_congr (.eqRefl _) (pw_numeral 2 2).eqSymm (le_succ_self (num 3))
  have hPow : Γ ⊢[PRAAx] le (pw (num 3) (B*L)) (unit (two*(B*L))) :=
    le_congr (.eqRefl _) (LeanProofs.IPRA.AnalyticNumberTheory.RSA.pw_mul two two _)
      (pw_le_pw _ three)
  have twoCap : Γ ⊢[PRAAx] le two (unit one) :=
    le_congr (.eqRefl _) (Common.pw_one two).eqSymm (le_refl two)
  have l2 : Γ ⊢[PRAAx] le (L*two) (unit (L+one)) :=
    product_budget (le_trans (le_succ_self L) (RationalClosure.succ_le_two_pow L)) twoCap
  have m := length_budget (pw (num 3) (B*L)*(L*two)) (two*(B*L)+(L+one)) (product_budget hPow l2)
  have mesh : Γ ⊢[PRAAx] le (meshPrecisionAtRadius P B L) (num 268435456*cube u) := by
    change Γ ⊢[PRAAx] le (P+(binaryLength (pw (num 3) (B*L)*(L*two))+two)) (num 268435456*cube u)
    ipra_le sl prec + sl m + 2*sl rad + sl Lcube + 3*sl oneCube + 234861563*sl (zero_le (cube u))
  have fact : Γ ⊢[PRAAx] le (succ (P+one+num 4*(B*L))) (num 268435456*cube u) := by
    ipra_le sl prec + 2*sl oneCube + 4*sl rad + 201306108*sl (zero_le (cube u))
  exact .andI (le_trans mesh big) (le_trans fact big)

private theorem wide_row_guards_of_caps (q J s R L B P : PTm n)
    (hL : Γ ⊢[PRAAx] le L (anchor J))
    (hB : Γ ⊢[PRAAx] le B (num 16385*scale q J s R))
    (hP : Γ ⊢[PRAAx] le P (num 16386*scale q J s R)) :
    let k := degreeStage q J s R
    Γ ⊢[PRAAx] le (meshPrecisionAtRadius P B L) (logClock q J k) ⋏
      le (P+one+num 4*(B*L)) (termCountFor q J k) := by
  have numeric := numerical_row_guards q J s R L B P hL hB hP
  let k := degreeStage q J s R
  have kS : Γ ⊢[PRAAx] le k (coefficientPrecisionFor q J k) := le_trans (le_succ_self k) (le_add_right _ _)
  exact .andI (le_trans numeric.andE₁ (le_trans kS (le_add_right _ _)))
    (le_trans (le_succ_self _) (le_trans numeric.andE₂ (stage_le_termCount q J k)))

/-- On the shorter cutoff the smaller clock bounds imply the same row
guards on every bounded integral disk. -/
theorem wide_row_guards (q J s R L : PTm n) (hL : Γ ⊢[PRAAx] le L (anchor J)) :
    let B := radius q J s R
    let P := precision q J s R
    let k := degreeStage q J s R
    Γ ⊢[PRAAx] le (meshPrecisionAtRadius P B L) (logClock q J k) ⋏
      le (P+one+num 4*(B*L)) (termCountFor q J k) :=
  wide_row_guards_of_caps q J s R L _ _ hL
    (le_trans (radius_upper q J s R) (by ipra_le 16352*sl (zero_le (scale q J s R))))
    (le_trans (precision_upper q J s R) (by ipra_le 16352*sl (zero_le (scale q J s R))))

def outerShell (q J s R : PTm n) : PTm n := num 8192*scale q J s R
def outerRadius (q J s R : PTm n) : PTm n := binaryLength q+two*outerShell q J s R
def outerPrecision (q J s R : PTm n) : PTm n := inputPrecision s (shortCutoff q (outerShell q J s R))
def suffixPrecision (q J s R : PTm n) : PTm n := num 32*scale q J s R

open RetainedOuterWindowRootBudget (meanPrecision)

structure OuterBounds (Γ : List (Fm PTm n)) (q J s R : PTm n) : Prop where
  rawCutoff : Γ ⊢[PRAAx] le s (outerShell q J s R)
  start : Γ ⊢[PRAAx] le R (shortCutoff q (outerShell q J s R))
  taylorCutoff : Γ ⊢[PRAAx] le (shortCutoff q (outerShell q J s R))
    (cutoff q J (coefficientPrecisionFor q J (degreeStage q J s R)))
  taylorStage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) (degreeStage q J s R)
  cap : Γ ⊢[PRAAx] le (shortCutoff q (outerShell q J s R)) (unit (outerRadius q J s R))
  root : Γ ⊢[PRAAx] le (phasePrecisionFloor (outerPrecision q J s R)) (rootClock q J (degreeStage q J s R))
  mesh : Γ ⊢[PRAAx] le (meshPrecisionAtRadius (outerPrecision q J s R) (outerRadius q J s R) (anchor J))
    (logClock q J (degreeStage q J s R))
  factorial : Γ ⊢[PRAAx] le (outerPrecision q J s R+one+num 4*(outerRadius q J s R*anchor J))
    (termCountFor q J (degreeStage q J s R))
  suffix : Γ ⊢[PRAAx] le (unit (num 257*suffixPrecision q J s R)) (succ (shortCutoff q (outerShell q J s R)))
  suffixPayment : Γ ⊢[PRAAx] le (termCountFor q J (degreeStage q J s R)*unit s)
    (unit (suffixPrecision q J s R))

/-- The original retained Taylor stage also pays the slower Abel
suffix by enlarging the common raw geometric cutoff. -/
theorem outer_bounds (q J s R : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hM : Γ ⊢[PRAAx] le (termCountFor q J (degreeStage q J s R)) (unit (num 21*scale q J s R))) :
    OuterBounds Γ q J s R := by
  let u := scale q J s R
  let k := degreeStage q J s R
  let S := coefficientPrecisionFor q J k
  let t := outerShell q J s R
  let H := shortCutoff q t
  let r := suffixPrecision q J s R
  let B := outerRadius q J s R
  let P := outerPrecision q J s R
  have lo := scale_lower (Γ := Γ) q J s R
  have cubeStage := cubic_stage_large u lo.andE₁
  have inner := bounds q J s R hq hM
  have hu1 : Γ ⊢[PRAAx] le one u :=
    le_trans (le_of_eq_add (d := num 1023) (by ipra_ring)) lo.andE₁
  have uSq : Γ ⊢[PRAAx] le u (u*u) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right u hu1)
  have sqCube : Γ ⊢[PRAAx] le (u*u) (cube u) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (u*u) hu1)
  have reserve : Γ ⊢[PRAAx] le (num 32768*u) k :=
    le_trans (mul_le_mul_left (num 32768) (le_trans uSq sqCube))
      (le_trans (by ipra_le 268402688*sl (zero_le (cube u))) cubeStage)
  have hs := lo.andE₂.andE₂.andE₂.andE₁
  have hTwoT : Γ ⊢[PRAAx] le (two*t) k :=
    le_trans (by dsimp only [t,outerShell]; ipra_le 16384*sl (zero_le u)) reserve
  have hst : Γ ⊢[PRAAx] le s t :=
    le_trans hs (by dsimp only [t,outerShell]; ipra_le 8191*sl (zero_le u))
  have ht : Γ ⊢[PRAAx] le (shell q J s R) t := by
    dsimp only [shell,t,outerShell]
    ipra_le 8176*sl (zero_le u)
  have hStart : Γ ⊢[PRAAx] le R H :=
    le_trans inner.start (mul_le_mul_left q (unit_mono (mul_le_mul_left two ht)))
  have hS : Γ ⊢[PRAAx] le k S := le_trans (le_succ_self _) (le_add_right _ _)
  have hCut : Γ ⊢[PRAAx] le H (cutoff q J S) :=
    mul_le_mul_left q (le_trans (unit_mono (le_trans hTwoT (le_trans hS (le_succ_self S))))
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (succ S)) (le_add_left one (anchor J)))))
  have hCap := product_budget (binary_length_correct (Γ := Γ) q).andE₁ (le_refl (unit (two*t)))
  have hB : Γ ⊢[PRAAx] le B (num 16385*u) := by
    have hq' := le_trans (le_succ_self q) lo.andE₂.andE₁
    have hLen := le_trans (binary_length_correct (Γ := Γ) q).andE₂ hq'
    dsimp only [B,outerRadius,t,outerShell]
    ipra_le sl hLen
  have hP : Γ ⊢[PRAAx] le P (num 16386*u) := by
    have hLen : Γ ⊢[PRAAx] le (binaryLength H) B := length_budget H B hCap
    change Γ ⊢[PRAAx] le (s+binaryLength H) (num 16386*u)
    ipra_le sl hs + sl hLen + sl hB
  have h526 : Γ ⊢[PRAAx] le (num 526) u :=
    le_trans (le_of_eq_add (d := num 498) (by ipra_ring)) lo.andE₁
  have hRoot : Γ ⊢[PRAAx] le (phasePrecisionFloor P) (rootClock q J k) := by
    have h : Γ ⊢[PRAAx] le (phasePrecisionFloor P) (num 32768*u) := by
      unfold phasePrecisionFloor
      ipra_le sl hP + sl h526 + 16381*sl (zero_le u)
    exact le_trans (le_trans h reserve) (le_trans hS
      (le_trans (le_add_right S two) (le_add_right (S+two) _)))
  have row := wide_row_guards_of_caps q J s R (anchor J) B P (le_refl (anchor J)) hB hP
  have hSuffix : Γ ⊢[PRAAx] le (unit (num 257*r)) (succ H) := by
    have h : Γ ⊢[PRAAx] le (num 257*r) (two*t) := by
      dsimp only [r,suffixPrecision,t,outerShell]
      ipra_le 8160*sl (zero_le u)
    have target : Γ ⊢[PRAAx] le (unit (two*t)) H :=
      le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (two*t)) hq)
    exact le_trans (unit_mono h) (le_trans target (le_succ_self H))
  have hCount : Γ ⊢[PRAAx] le (num 21*u+s) r := by
    dsimp only [r,suffixPrecision]
    ipra_le sl hs + 10*sl (zero_le u)
  have hPay := le_trans (product_budget hM (le_refl (unit s))) (unit_mono hCount)
  exact ⟨hst,hStart,hCut,inner.taylorStage,hCap,hRoot,row.andE₁,row.andE₂,hSuffix,hPay⟩

theorem outer_mean_guards (q J s R : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hCut : Γ ⊢[PRAAx] le (shortCutoff q (outerShell q J s R))
      (cutoff q J (coefficientPrecisionFor q J (degreeStage q J s R)))) :
    let H := shortCutoff q (outerShell q J s R)
    let N := cutoff q J (coefficientPrecisionFor q J (degreeStage q J s R))
    let v := meanPrecision N (suffixPrecision q J s R)
    Γ ⊢[PRAAx] le (phasePrecisionFloor (RetainedCharacterDyadicCycle.cyclePrecision q v))
      (rootClock q J (degreeStage q J s R)) ⋏ le ((N+H)*unit (suffixPrecision q J s R)) (unit v) :=
  RetainedOuterWindowRootBudget.root_and_mean_guards q J (degreeStage q J s R) _ _ hq
    (le_trans (by unfold suffixPrecision; ipra_le 224*sl (zero_le (scale q J s R))) (stage_large q J s R)) hCut

/-- The outer geometric cutoff and both adjacent Taylor degrees fit
any original report stage within the corresponding dyadic interval. -/
theorem principal_outer_window (q J s R k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hlo : Γ ⊢[PRAAx] le (degreeStage q J s R) k)
    (hhi : Γ ⊢[PRAAx] le k (unit (succ (scale q J s R)))) :
    let H := shortCutoff q (outerShell q J s R)
    let B := outerRadius q J s R
    let P := outerPrecision q J s R
    let S := coefficientPrecisionFor q J k
    let r := suffixPrecision q J s R
    Γ ⊢[PRAAx]
    le H (PrincipalTaylorCoefficientProgram.cutoff J S) ⋏
      le (meshPrecisionAtRadius P B (anchor J)) (PrincipalTaylorCommonPoleTable.commonClock q J k) ⋏
      le (P+one+num 4*(B*anchor J)) (pred (termCountFor q J k)) ⋏
      le (unit (num 257*r)) H ⋏
      le (termCountFor q J k*unit s) (unit r) := by
  let u := scale q J s R
  let H := shortCutoff q (outerShell q J s R)
  let B := outerRadius q J s R
  let P := outerPrecision q J s R
  let S := coefficientPrecisionFor q J k
  let r := suffixPrecision q J s R
  let A := anchor J
  let M := termCountFor q J k
  let f := P+one+num 4*(B*A)
  have lo := scale_lower (Γ := Γ) q J s R
  have hM := RetainedLocalTermCountBound.term_count_upper q J u lo.andE₁ lo.andE₂.andE₁ lo.andE₂.andE₂.andE₁
  have outer := outer_bounds q J s R hq hM
  have hQ := le_trans (le_succ_self q) lo.andE₂.andE₁
  have hLen := le_trans (binary_length_correct (Γ := Γ) q).andE₂ hQ
  have hb : Γ ⊢[PRAAx] le B (num 16385*u) := by
    dsimp only [B,outerRadius,outerShell]
    ipra_le sl hLen
  have hp : Γ ⊢[PRAAx] le P (num 16386*u) := by
    have len := length_budget H B outer.cap
    change Γ ⊢[PRAAx] le (s+binaryLength H) (num 16386*u)
    ipra_le sl lo.andE₂.andE₂.andE₂.andE₁ + sl len + sl hb
  have hu : Γ ⊢[PRAAx] le one u :=
    le_trans (le_of_eq_add (d := num 1023) (by ipra_ring)) lo.andE₁
  have hSq : Γ ⊢[PRAAx] le u (u*u) :=
    le_congr (one_mul u) (.eqRefl _) (mul_le_mul_right u hu)
  have hCube : Γ ⊢[PRAAx] le u (cube u) :=
    le_trans hSq (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (u*u) hu))
  have hk : Γ ⊢[PRAAx] le (num 16385*u) k :=
    le_trans (mul_le_mul_left (num 16385) hCube)
      (le_trans (by ipra_le 268419071*sl (zero_le (cube u))) (le_trans (cubic_stage_large u lo.andE₁) hlo))
  have hS : Γ ⊢[PRAAx] le k (succ S) :=
    le_trans (le_succ_self _) (le_trans (le_add_right _ _) (le_succ_self _))
  have cut : Γ ⊢[PRAAx] le H (PrincipalTaylorCoefficientProgram.cutoff J S) :=
    le_trans outer.cap (le_trans (unit_mono (le_trans hb (le_trans hk hS)))
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (succ S))
        (le_trans (le_succ_self one) (le_add_left two A)))))
  have guard := numerical_row_guards q J s R A B P (le_refl A) hb hp
  have stage : Γ ⊢[PRAAx] le k (PrincipalTaylorCommonPoleTable.commonClock q J k) :=
    le_trans (le_succ_self k) (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _)))
  have degree : Γ ⊢[PRAAx] le f (pred M) :=
    (succ_monus_succ f (pred M)).eqSymm.eqTrans
      (le_congr (.eqRefl _) (Common.pos_of_one_le (QuarticTaylorBudgets.termCountFor_positive q J k))
        (le_trans guard.andE₂ (le_trans hlo (stage_le_termCount q J k))))
  have rawLower : Γ ⊢[PRAAx] le (unit (two*outerShell q J s R)) H :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hq)
  have late : Γ ⊢[PRAAx] le (unit (num 257*r)) H :=
    le_trans (unit_mono (by dsimp only [r,suffixPrecision,outerShell]; ipra_le 8160*sl (zero_le u))) rawLower
  have step := le_succ_self (Γ := Γ) u
  have count := le_trans (RetainedTaylorDegreeRefinement.term_count_mono q J k (unit (succ u)) hhi)
    (RetainedLocalTermCountBound.term_count_upper q J (succ u)
      (le_trans lo.andE₁ step) (le_trans lo.andE₂.andE₁ step) (le_trans lo.andE₂.andE₂.andE₁ step))
  have payExponent : Γ ⊢[PRAAx] le (num 21*succ u+s) r := by
    change Γ ⊢[PRAAx] le (num 21*succ u+s) (num 32*u)
    have hs : Γ ⊢[PRAAx] le s u := lo.andE₂.andE₂.andE₂.andE₁
    have hu21 : Γ ⊢[PRAAx] le (num 21) u :=
      le_trans (le_of_eq_add (d := num 1003) (by ipra_ring)) lo.andE₁
    ipra_le sl hs + sl hu21 + 9*sl (zero_le u)
  have pay := le_trans (product_budget count (le_refl (unit s))) (unit_mono payExponent)
  exact .andI cut (.andI (le_trans guard.andE₁ (le_trans hlo stage)) (.andI degree (.andI late pay)))

/-- The original outer schedule is the first stage in its dyadic window. -/
theorem principal_outer_guards (q J s R : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let k := degreeStage q J s R
    let H := shortCutoff q (outerShell q J s R)
    let B := outerRadius q J s R
    let P := outerPrecision q J s R
    let S := coefficientPrecisionFor q J k
    let r := suffixPrecision q J s R
    Γ ⊢[PRAAx]
    le H (PrincipalTaylorCoefficientProgram.cutoff J S) ⋏
      le (meshPrecisionAtRadius P B (anchor J)) (PrincipalTaylorCommonPoleTable.commonClock q J k) ⋏
      le (P+one+num 4*(B*anchor J)) (pred (termCountFor q J k)) ⋏
      le (unit (num 257*r)) H ⋏
      le (termCountFor q J k*unit s) (unit r) :=
  principal_outer_window q J s R (degreeStage q J s R) hq (le_refl _) (unit_mono (le_succ_self _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLocalComparisonSchedule
