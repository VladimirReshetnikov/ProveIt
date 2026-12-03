import IPRADerivations.AnalyticNumberTheory.GRH.RawCharacterPrecision

/-! # A primitive-recursive Cauchy name for the original raw weighted samples -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterCauchyName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_from_later_observations)
open GeneratedExponentTables (count subst_count)
open ComplexQuarticDyadicTail (dyadic dyadic_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open RawCharacterPrecision (cofinalSample cofinalCost cofinal_sample_cauchy
  subst_cofinalSample subst_cofinalCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (q ordinal a b tpos tneg den R : PTm n) : Fm PTm n :=
  le one q ⋏ (lt ordinal (count q) ⋏ (le one b ⋏ (le b (two*a) ⋏
    (le one den ⋏ bounded (ComplexPhase.coefficient tpos tneg den) R one))))

/-- Pay the finite tail constant and start beyond the ordinate bound. -/
def reserve (q R : PTm n) : PTm n := R+binaryLength (cofinalCost q R)
def stage (s q R : PTm n) : PTm n := s+reserve q R

def sample (s q ordinal K a b tpos tneg den R : PTm n) : PTm n :=
  cofinalSample (stage s q R) q ordinal K a b tpos tneg den

ipra_subst source [subst_count,ComplexPhase.subst_coefficient,two,one,
  ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
ipra_subst reserve [subst_cofinalCost,subst_binaryLength]
ipra_subst stage
ipra_subst sample [subst_cofinalSample]

private theorem sample_stage_congr (q ordinal K a b tpos tneg den : PTm n) {s v : PTm n}
    (h : Γ ⊢[PRAAx] s ≐ v) : Γ ⊢[PRAAx]
    cofinalSample s q ordinal K a b tpos tneg den ≐ cofinalSample v q ordinal K a b tpos tneg den := by
  ipra_congr (cofinalSample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [h,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]

/-- Compare the actual later raw sample with the actual earlier one
at the requested unit dyadic rate. -/
theorem later_sample (s v q ordinal K a b tpos tneg den R : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal a b tpos tneg den R) (hsv : Γ ⊢[PRAAx] le s v) :
    Γ ⊢[PRAAx] distanceBounded (sample v q ordinal K a b tpos tneg den R)
      (sample s q ordinal K a b tpos tneg den R) one (unit s) := by
  let r := reserve q R
  let t := stage s q R
  let j := monus v s
  have hq := h.andE₁
  have hi := h.andE₂.andE₁
  have hb := h.andE₂.andE₂.andE₁
  have hab := h.andE₂.andE₂.andE₂.andE₁
  have hd := h.andE₂.andE₂.andE₂.andE₂.andE₁
  have hR := h.andE₂.andE₂.andE₂.andE₂.andE₂
  have hRt : Γ ⊢[PRAAx] le R t :=
    le_trans (le_add_right R (binaryLength (cofinalCost q R))) (le_add_left r s)
  have hStart := le_trans (RawCharacterCofinalTail.cutoff_cofinal q R hq)
    (mul_le_mul_left q (dyadic_monotone hRt))
  have eq : Γ ⊢[PRAAx] stage v q R ≐ t+j :=
    (congrAdd (eq_add_of_le hsv) (.eqRefl r)).eqTrans (by dsimp only [t,stage]; ipra_ring)
  have ref := distance_congr (sample_stage_congr q ordinal K a b tpos tneg den eq.eqSymm)
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (cofinal_sample_cauchy t j q ordinal K a b tpos tneg den R hq hi hb hab hd hR hStart)
  have cap : Γ ⊢[PRAAx] le (cofinalCost q R) (unit r) :=
    le_trans (binary_length_correct (cofinalCost q R)).andE₁
      (GaussianExponentialReference.unit_monotone (le_add_left (binaryLength (cofinalCost q R)) R))
  have scale : Γ ⊢[PRAAx] unit t ≐ unit s*unit r := pw_add two s r
  have pay : Γ ⊢[PRAAx] le (cofinalCost q R*unit s) (one*unit t) :=
    le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (scale.eqSymm.eqTrans (one_mul _).eqSymm))
      (mul_le_mul_right (unit s) cap)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive t) (unit_positive s) pay ref

def data (q ordinal K a b tpos tneg den R : PTm n) : PTm n :=
  pack ![q,ordinal,K,a,b,tpos,tneg,den,R]

private def field (j : Fin 9) (x : PTm n) : PTm n := at1 (projections 9 j) x

private theorem subst_field {m : ℕ} (j : Fin 9) (f : Fin n → PTm m) (x : PTm n) :
    Syn.subst f (field j x) = field j (Syn.subst f x) := at1_subst _ _ _

private def packed (s x : PTm n) : PTm n :=
  sample s (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x)
    (field 5 x) (field 6 x) (field 7 x) (field 8 x)

/-- A fixed primitive-recursive program for the original weighted samples. -/
def nameF : PR 2 := PTm.toPR (packed (var 0) (var 1))

ipra_subst data [subst_pack]
ipra_subst packed [subst_field]

theorem sample_at (s q ordinal K a b tpos tneg den R : PTm n) : Γ ⊢[PRAAx]
    ap2 nameF s (data q ordinal K a b tpos tneg den R) ≐ sample s q ordinal K a b tpos tneg den R := by
  let xs : Fin 9 → PTm n := ![q,ordinal,K,a,b,tpos,tneg,den,R]
  let x := pack xs
  have run : Γ ⊢[PRAAx] ap2 nameF s x ≐ packed s x := by
    simpa only [nameF,ap2,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![s,x]
  have get (j : Fin 9) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  refine run.eqTrans ?_
  have read : Γ ⊢[PRAAx] packed s x ≐
      sample s (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7) (xs 8) := by
    unfold packed
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 10)
      with [.eqRefl s,get 0,get 1,get 2,get 3,get 4,get 5,get 6,get 7,get 8]
  simpa [xs] using read

/-- The actual primitive-recursive weighted evaluator is a regular
Gaussian point name in the object theory. -/
theorem name_pointCN (q ordinal K a b tpos tneg den R : PTm n)
    (h : Γ ⊢[PRAAx] source q ordinal a b tpos tneg den R) :
    Γ ⊢[PRAAx] pointCN nameF (data q ordinal K a b tpos tneg den R) := by
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let s : PTm (n+2) := var 1
  let v : PTm (n+2) := var 0
  have hs : Δ ⊢[PRAAx] source (sh q) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using h.shift.shift
  have both := distance_from_later_observations
    (sample s (sh q) (sh ordinal) (sh K) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R))
    (sample v (sh q) (sh ordinal) (sh K) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R)) s v
    (later_sample s v _ _ _ _ _ _ _ _ _ hs.wk Prf.hyp0)
    (later_sample v s _ _ _ _ _ _ _ _ _ hs.wk Prf.hyp0)
  refine .allI (.allI ?_)
  simpa only [pointCN,s,v,sh,Syn.shift,subst_data,Δ,GaussianEuclideanPointDistance.unit,
    GaussianCoefficientNameBounds.unit] using
    distance_congr (sample_at s (sh q) (sh ordinal) (sh K) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R)).eqSymm
      (sample_at v (sh q) (sh ordinal) (sh K) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R)).eqSymm
      (.eqRefl _) (.eqRefl _) both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterCauchyName
