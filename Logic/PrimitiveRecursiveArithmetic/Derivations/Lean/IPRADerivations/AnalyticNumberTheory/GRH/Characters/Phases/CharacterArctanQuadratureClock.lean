import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterArctanFiniteComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterArctangentCoherence
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinPhaseAlgebra

/-!
# The literal Machin branch and dyadic reciprocal grid

The branch uses the exact arctangent truncation at precision `(p+3)+5`
that occurs in the Machin full-turn sampler. The reciprocal grid uses
the native mesh (4 cdot 2^{2p+13}), with an object error budget
(2^{-(p+6)}).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctanQuadratureClock

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open CharacterArctanFiniteComparison (gridSum rowDenominator row_sum_error column_sum_error row_denominator_positive)
open CharacterArctanQuadratureTranspose (transpose)
open CharacterArctanQuadratureAtoms (doubleImaginary)
open CharacterMachinPhaseAlgebra (twiceImaginary)
open CharacterPiObservation (arctanSample subst_arctanSample)
open GaussianRationalHorner (ofGaussian ofGaussian_represents positive_product qmul)
open GaussianRationalMetric (bounded bounded_of_same_denominator distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open ComplexLogarithmRemainder (code)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cutoff (p : PTm n) : PTm n := (p+num 3)+num 5

def meshStage (p : PTm n) : PTm n := two*p+num 13
def meshSize (p : PTm n) : PTm n := num 4*pw two (meshStage p)
def branch (p b : PTm n) : PTm n := qmul twiceImaginary (arctanSample b (cutoff p))

def branchF : PR 2 := PTm.toPR (branch (var 0) (var 1) : PTm 2)

theorem subst_twiceImaginary {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (twiceImaginary : PTm n) = (twiceImaginary : PTm m) := by
  change Syn.subst σ (ofGaussian (code (ZT.ofNat zero) (ZT.ofNat two)) one) =
    ofGaussian (code (ZT.ofNat zero) (ZT.ofNat two)) one
  simp only [GaussianRationalHorner.subst_ofGaussian, ComplexLogarithmRemainder.subst_code,
    ZT.subst, ZT.ofNat, one, two, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]
ipra_subst cutoff
ipra_subst branch [subst_twiceImaginary]

theorem branch_at (p b : PTm n) : Γ ⊢[PRAAx] ap2 branchF p b ≐
    qmul twiceImaginary (arctanSample b ((p+num 3)+num 5)) := by
  change Γ ⊢[PRAAx] ap2 branchF p b ≐ branch p b
  simpa only [branchF, ap2, subst_branch, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one] using
    toPR_eq (Γ := Γ) (branch (var 0) (var 1) : PTm 2) ![p,b]

theorem double_eq_twice : Γ ⊢[PRAAx] (doubleImaginary : PTm n) ≐ twiceImaginary := by
  change Γ ⊢[PRAAx] ofGaussian (code (ZT.ofNat zero) (ZT.ofNat (two*one))) one ≐
    ofGaussian (code (ZT.ofNat zero) (ZT.ofNat two)) one
  ipra_congr (ofGaussian (code (ZT.ofNat zero) (ZT.ofNat (var 0))) one : PTm 1)
    with [by ipra_ring] using [ComplexLogarithmRemainder.subst_code, ZT.subst, ZT.ofNat]

private theorem two_positive : Γ ⊢[PRAAx] le one (two : PTm n) := le_succ_self one

private theorem power_two_positive (a : PTm n) : Γ ⊢[PRAAx] le one (pw two a) :=
  GaussianFactorBudget.power_positive _ _ two_positive

private theorem four_eq_square : Γ ⊢[PRAAx] (num 4 : PTm n) ≐ pw two two :=
  ((Common.pw_two two).eqTrans (by ipra_ring)).eqSymm

theorem mesh_positive (p : PTm n) : Γ ⊢[PRAAx] le one (meshSize p) :=
  positive_product _ _ (le_of_eq_add (d := num 3) (by ipra_ring))
    (power_two_positive (meshStage p))

private theorem mesh_size_eq (p : PTm n) :
    Γ ⊢[PRAAx] meshSize p ≐ pw two (succ ((p+num 7)+(p+num 7))) :=
  (congrMul four_eq_square (.eqRefl _)).eqTrans ((pw_add two two (meshStage p)).eqSymm.eqTrans
    (congrAp2 powF (by unfold meshStage; ipra_ring) (.eqRefl _)))

private theorem column_budget (p : PTm n) :
    Γ ⊢[PRAAx] le ((cutoff p*two)*pw two (p+num 7)) (one*meshSize p) := by
  let a := p+num 7
  let W := pw two a
  have hP : Γ ⊢[PRAAx] le (cutoff p) W :=
    le_congr (by unfold cutoff a; ipra_ring) (.eqRefl _) (RationalClosure.succ_le_two_pow a)
  have hx : Γ ⊢[PRAAx] W*two*W ≐ meshSize p :=
    (by ipra_ring : Γ ⊢[PRAAx] W*two*W ≐ (W*W)*two).eqTrans
      ((congrMul (pw_add two a a).eqSymm (.eqRefl _)).eqTrans
        ((pw_succ two (a+a)).eqSymm.eqTrans (mesh_size_eq p).eqSymm))
  exact le_congr (.eqRefl _) (hx.eqTrans (by ipra_ring))
    (mul_le_mul_right W (mul_le_mul_right two hP))

private theorem base_positive {b : PTm n} (hb : Γ ⊢[PRAAx] le (num 5) b) :
    Γ ⊢[PRAAx] le one b :=
  le_trans (le_of_eq_add (d := num 4) (by ipra_ring)) hb

private theorem row_budget (b p : PTm n) (hb : Γ ⊢[PRAAx] le (num 5) b) :
    Γ ⊢[PRAAx] le ((meshSize p*two)*pw two (p+num 7))
      (one*rowDenominator b (meshSize p) (cutoff p)) := by
  let N := meshSize p
  let a := p+num 7
  let P := cutoff p
  let W := pw two a
  have hbb : Γ ⊢[PRAAx] le (num 4) (b*b) :=
    le_trans (le_of_eq_add (d := num 21) (by ipra_ring)) (le_mul_mono hb hb)
  have hexp : Γ ⊢[PRAAx] le (succ a) (two*P) :=
    le_of_eq_add (d := P) (by unfold a P cutoff; ipra_ring)
  have hbase : Γ ⊢[PRAAx] pw (num 4) P ≐ pw two (two*P) :=
    (congrAp2 powF (.eqRefl _) four_eq_square).eqTrans (pw_pow two two P)
  have htail : Γ ⊢[PRAAx] le (two*W) (pw (b*b) P) :=
    le_trans
      (le_congr ((pw_succ two a).eqTrans (mul_comm _ _)) hbase.eqSymm
        (pw_le_pw_exp two_positive hexp))
      (pw_le_pw P hbb)
  have hmesh : Γ ⊢[PRAAx] le N (b*N) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right N (base_positive hb))
  exact le_congr (by ipra_ring) (by unfold rowDenominator; ipra_ring) (le_mul_mono hmesh htail)

/-- A literal branch at its requested clock is close to the native reciprocal
grid at mesh stage `2*p+13`. -/
theorem branch_error (b p : PTm n) (hb : Γ ⊢[PRAAx] le (num 5) b) :
    Γ ⊢[PRAAx] distanceBounded (gridSum b (meshSize p)) (ap2 branchF p b)
      one (pw two (p+num 6)) := by
  let N := meshSize p
  let P := cutoff p
  let W := pw two (p+num 7)
  let V := pw two (p+num 6)
  have hN := mesh_positive (Γ := Γ) p
  have hb' := base_positive hb
  have hW := power_two_positive (Γ := Γ) (p+num 7)
  have hr := distance_radius_mono _ _ _ _ one W
    (row_denominator_positive b N P hb' hN) hW (row_budget b p hb) (row_sum_error b N P hb' hN)
  have hc := distance_radius_mono _ _ _ _ one W hN hW (column_budget p) (column_sum_error b N P hb' hN)
  have e := distance_triangle_same _ _ _ one one W hW
    (distance_congr (.eqRefl _) (transpose (b*N) N P) (.eqRefl _) (.eqRefl _) hr)
    (distance_symmetric _ _ one W hW hc)
  have hrad : Γ ⊢[PRAAx] le ((one+one)*V) (one*W) := by
    have he : Γ ⊢[PRAAx] W ≐ V*two :=
      (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] p+num 7 ≐ succ (p+num 6)) (.eqRefl two)).eqTrans
        (pw_succ two (p+num 6))
    exact le_congr (by ipra_ring) (he.eqSymm.eqTrans (by ipra_ring)) (le_refl (V*two))
  have he := GaussianRationalSyntheticDivision.qmul_congr (Γ := Γ) double_eq_twice
    (Prf.eqRefl (arctanSample b P))
  exact distance_congr (.eqRefl _) (he.eqTrans (branch_at p b).eqSymm) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hW (power_two_positive _) hrad e)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctanQuadratureClock
