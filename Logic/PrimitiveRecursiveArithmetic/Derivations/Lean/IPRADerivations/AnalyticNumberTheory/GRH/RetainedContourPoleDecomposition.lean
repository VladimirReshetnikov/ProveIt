import IPRADerivations.AnalyticNumberTheory.GRH.RetainedRightContourRootSum
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! # Exact constant-pole and divided-difference components of a contour column -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedContourPoleDecomposition

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qadd qmul qzero qmul_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFubini (columnBody column_entry)
open GaussianRationalFiniteSum (sum addBody inst2_addBody multiplyBody multiply_body_at sum_multiply sum_add)
open RetainedRightContourRootSum (rootCell foldData subst_foldData cell_at rootContribution)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def factor (r V j : PTm n) : PTm n := reciprocal (qsub (entry V j) r)
ipra_subst factor

private def poleBody : PTm 2 := factor (fstT (var 1)) (sndT (var 1)) (var 0)
private def poleData (R V i : PTm n) : PTm n := pairT (entry R i) V

private def regularBody : PTm 2 :=
  let d := var 1
  let w := fstT d
  let c := fstT (sndT d)
  let rV := sndT (sndT d)
  qmul (qsub (entry w (var 0)) c) (factor (fstT rV) (sndT rV) (var 0))

private def splitData (R V W i c : PTm n) : PTm n := pairT W (pairT c (poleData R V i))

private def constantBody : PTm 2 :=
  let d := sndT (var 1)
  qmul (fstT d) (factor (fstT (sndT d)) (sndT (sndT d)) (var 0))

ipra_subst poleData
ipra_subst splitData

/-- Sum the bare pole along the actual query array of one returned root
occurrence. The caller supplies the corresponding oriented differential
with its residue multiplier. -/
def poleSum (R V M i : PTm n) : PTm n := sum poleBody M (poleData R V i)

def regularContribution (R V W M i c : PTm n) : PTm n :=
  sum regularBody M (splitData R V W i c)

private theorem pole_at (R V i j : PTm n) :
    Γ ⊢[PRAAx] inst2 poleBody j (poleData R V i) ≐ factor (entry R i) V j := by
  simp only [inst2,poleBody,subst_factor,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (factor (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair (entry R i) V,snd_pair (entry R i) V,.eqRefl j] using [poleData]

private theorem constant_at (R V W i c j : PTm n) :
    Γ ⊢[PRAAx] inst2 constantBody j (splitData R V W i c) ≐ qmul c (factor (entry R i) V j) := by
  simp only [inst2,constantBody,GaussianRationalHorner.subst_qmul,subst_factor,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have q := snd_pair (Γ := Γ) W (pairT c (poleData R V i))
  have rv := q.sndE
  ipra_congr (qmul (var 0) (factor (var 1) (var 2) (var 3)) : PTm 4)
    with [q.fstE,rv.fstE,rv.sndE,.eqRefl j] using [poleData,splitData]

private theorem regular_at (R V W i c j : PTm n) :
    Γ ⊢[PRAAx] inst2 regularBody j (splitData R V W i c) ≐
      qmul (qsub (entry W j) c) (factor (entry R i) V j) := by
  simp only [inst2,regularBody,GaussianRationalHorner.subst_qmul,GaussianRationalMetric.subst_qsub,
    subst_entry,subst_factor,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have q := snd_pair (Γ := Γ) W (pairT c (poleData R V i))
  have rv := q.sndE
  ipra_congr (qmul (qsub (entry (var 0) (var 4)) (var 1)) (factor (var 2) (var 3) (var 4)) : PTm 5)
    with [fst_pair W (pairT c (poleData R V i)),q.fstE,rv.fstE,rv.sndE,.eqRefl j] using [poleData,splitData]

private theorem constant_sum (R V W M i c : PTm n) :
    Γ ⊢[PRAAx] sum constantBody M (splitData R V W i c) ≐ qmul c (poleSum R V M i) := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded constantBody (multiplyBody poleBody) M
    (splitData R V W i c) (pairT c (poleData R V i)) (.allI (.impI ?_))).eqTrans (sum_multiply _ _ _ _)
  let s (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let Δ := lt j (s M) :: Γ.map Fm.shift
  have e := constant_at (Γ := Δ) (s R) (s V) (s W) (s i) (s c) j
  have f := (multiply_body_at (Γ := Δ) poleBody (s c) j (poleData (s R) (s V) (s i))).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (pole_at (s R) (s V) (s i) j))
  simpa only [s,j,Δ,Syn.shift,subst_pairT,subst_splitData,subst_poleData] using e.eqTrans f.eqSymm

/-- Isolate the bare pole with its residue multiplier from one exact
original weighted root contribution. The difference part uses the same
query rows and the original kernel weight minus its pole value. -/
theorem root_contribution_split (R V W M i c : PTm n) :
    Γ ⊢[PRAAx] rootContribution R V W M i ≐
      qadd (qmul c (poleSum R V M i)) (regularContribution R V W M i c) := by
  let X := splitData R V W i c
  have split : Γ ⊢[PRAAx] sum (columnBody rootCell) M (pairT i (foldData R V W)) ≐
      sum (GaussianRationalFiniteSum.addBody constantBody regularBody) M X := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (columnBody rootCell) _ M _ X (.allI (.impI ?_))
    let s (z : PTm n) := Syn.shift z
    let j : PTm (n+1) := var 0
    let Δ := lt j (s M) :: Γ.map Fm.shift
    let a := factor (entry (s R) (s i)) (s V) j
    let b := entry (s W) j
    let u := qmul b a
    let v := qmul (s c) a
    have e := (column_entry (Γ := Δ) rootCell j (s i) (foldData (s R) (s V) (s W))).eqTrans
      (cell_at (s R) (s V) (s W) j (s i))
    have d : Δ ⊢[PRAAx] qmul (qsub b (s c)) a ≐ qsub u v :=
      (qmul_commutative _ _).eqTrans
        ((GaussianRationalRoundedPower.multiplication_difference a _ _).eqSymm.eqTrans
          (qsub_congr (qmul_commutative _ _) (qmul_commutative _ _)))
    have c₀ := constant_at (Γ := Δ) (s R) (s V) (s W) (s i) (s c) j
    have c₁ := (regular_at (Γ := Δ) (s R) (s V) (s W) (s i) (s c) j).eqTrans d
    have total : Δ ⊢[PRAAx] u ≐ qadd v (qsub u v) :=
      ((GaussianReciprocalHorner.qadd_commutative _ _).eqTrans
        ((qadd_congr (.eqRefl _) (GaussianRationalReconstruction.qsub_zero_right v (qmul_canonical (s c) a)).eqSymm).eqTrans
          ((GaussianReconstructionRoots.difference_chain u v qzero).eqTrans
            (GaussianRationalReconstruction.qsub_zero_right u (qmul_canonical b a))))).eqSymm
    have eq := e.eqTrans (total.eqTrans (qadd_congr c₀.eqSymm c₁.eqSymm))
    simpa only [s,j,Δ,X,Syn.shift,subst_pairT,subst_foldData,subst_splitData,GaussianRationalFiniteSum.inst2_addBody] using eq
  exact split.eqTrans ((GaussianRationalFiniteSum.sum_add _ _ _ _).eqTrans (qadd_congr (constant_sum R V W M i c) (.eqRefl _)))

/-- The same root column with a constant weight on every actual query. -/
def weightedPoleBody : PTm 2 := multiplyBody poleBody

def weightedPoleData (R V i c : PTm n) : PTm n := pairT c (poleData R V i)

ipra_subst weightedPoleData

theorem weighted_pole_at (R V i c j : PTm n) :
    Γ ⊢[PRAAx] inst2 weightedPoleBody j (weightedPoleData R V i c) ≐
      qmul c (reciprocal (qsub (entry V j) (entry R i))) :=
  (multiply_body_at poleBody c j (poleData R V i)).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (pole_at R V i j))

theorem weighted_pole_sum (R V M i c : PTm n) :
    Γ ⊢[PRAAx] sum weightedPoleBody M (weightedPoleData R V i c) ≐ qmul c (poleSum R V M i) :=
  sum_multiply poleBody c M (poleData R V i)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedContourPoleDecomposition
