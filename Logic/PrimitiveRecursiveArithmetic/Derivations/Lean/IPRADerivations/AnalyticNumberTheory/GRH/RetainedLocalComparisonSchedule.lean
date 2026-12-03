import IPRADerivations.AnalyticNumberTheory.GRH.RetainedExponentialFoldComparison
import IPRADerivations.AnalyticNumberTheory.GRH.RawCharacterTaylorMeshRetiming
import IPRADerivations.AnalyticNumberTheory.RSA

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
  have kM : Γ ⊢[PRAAx] le k M := by
    let a := anchor J
    let ν := unit (num 7)*a
    let x := strictBinaryLength (two*(unit (num 11)*succ q*pw (succ a) two)*ν)
    have νpos : Γ ⊢[PRAAx] le one ν :=
      Common.one_le_mul _ _ (unit_positive (num 7)) (QuarticTaylorBudgets.anchor_positive J)
    exact le_trans (le_add_right k x) (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right (k+x) νpos))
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLocalComparisonSchedule
