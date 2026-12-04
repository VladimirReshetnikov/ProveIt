import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorPolynomial
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialBuffers
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootAdequacySchedule

/-! # The common finite polynomial of the affine-factor logarithms -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (evaluate qmul qadd qzero subst_qmul)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalReconstruction (evaluate_congr)
open GaussianRationalPolynomialBuffers
  (zeros added subst_zeros subst_added zeros_length added_length zeros_evaluation added_evaluation)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalMetric (bounded subst_bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianBalancedRadiusSyntax (unit subst_unit unit_positive)
open GaussianFiniteLogarithmPolynomial (value subst_value)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open GaussianRootAdequacySchedule (binary_power_budget)
open CountedDiskMercatorPolynomial (terms table table_length table_value paid_table_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst table

def tableBase : PTm 1 := zeros (succ (sndT (var 0)))

def tableStep : PTm 3 := added (var 1)
  (table (entry (fstT (var 2)) (var 0)) (sndT (var 2))) (succ (sndT (var 2)))

def polynomial (S N d : PTm n) : PTm n := ap2 (rec2 tableBase tableStep) N (pairT S d)

ipra_subst polynomial

private theorem polynomial_zero (S d : PTm n) : Γ ⊢[PRAAx] polynomial S zero d ≐ zeros (succ d) := by
  have step : Γ ⊢[PRAAx] polynomial S zero d ≐ zeros (succ (sndT (pairT S d))) := by
    simpa only [polynomial, tableBase, subst_zeros, subst_sndT, ConciseIPRA.PTm.subst_succ,
      Syn.subst_var, Matrix.cons_val_zero]
      using rec2_zero (Γ := Γ) tableBase tableStep (pairT S d)
  refine step.eqTrans ?_
  ipra_congr (zeros (succ (var 0)) : PTm 1) with [snd_pair S d]

private theorem polynomial_succ (S N d : PTm n) : Γ ⊢[PRAAx]
    polynomial S (succ N) d ≐ added (polynomial S N d) (table (entry S N) d) (succ d) := by
  have step : Γ ⊢[PRAAx] polynomial S (succ N) d ≐ added (polynomial S N d)
      (table (entry (fstT (pairT S d)) N) (sndT (pairT S d))) (succ (sndT (pairT S d))) := by
    simpa only [polynomial, tableStep, subst_added, subst_table, subst_entry, subst_fstT, subst_sndT,
      ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      using rec2_succ (Γ := Γ) tableBase tableStep N (pairT S d)
  refine step.eqTrans ?_
  ipra_congr (added (var 0) (table (entry (var 1) (var 2)) (var 3)) (succ (var 3)) : PTm 4)
    with [.eqRefl _, fst_pair S d, .eqRefl _, snd_pair S d]

def seriesData (S d z : PTm n) : PTm n := pairT S (pairT d z)

ipra_subst seriesData

def seriesBody : PTm 2 :=
  value (fstT (sndT (var 1))) (qmul (entry (fstT (var 1)) (var 0)) (sndT (sndT (var 1))))

theorem series_at (S d z i : PTm n) : Γ ⊢[PRAAx]
    inst2 seriesBody i (seriesData S d z) ≐ value d (qmul (entry S i) z) := by
  simp only [inst2, seriesBody, subst_value, subst_qmul, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) S (pairT d z)
  unfold seriesData
  ipra_congr (value (var 0) (qmul (entry (var 1) (var 2)) (var 3)) : PTm 4)
    with [tail.fstE, fst_pair _ _, .eqRefl _, tail.sndE]

def seriesSum (S N d z : PTm n) : PTm n := sum seriesBody N (seriesData S d z)

ipra_subst seriesSum

private def polynomialLaw (S N d z : PTm n) : Fm PTm n :=
  length (polynomial S N d) ≐ succ d ⋏ evaluate (polynomial S N d) z ≐ seriesSum S N d z

ipra_subst polynomialLaw

private theorem polynomial_law_zero (S d z : PTm n) : Γ ⊢[PRAAx] polynomialLaw S zero d z :=
  .andI ((congrFst (polynomial_zero S d)).eqTrans (zeros_length _))
    ((evaluate_congr (polynomial_zero S d) (.eqRefl _)).eqTrans
      ((zeros_evaluation _ _).eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm))

private theorem polynomial_law_succ (S N d z : PTm n)
    (ih : Γ ⊢[PRAAx] polynomialLaw S N d z) : Γ ⊢[PRAAx] polynomialLaw S (succ N) d z := by
  have step := polynomial_succ (Γ := Γ) S N d
  refine .andI ((congrFst step).eqTrans (added_length _ _ _)) ?_
  exact (evaluate_congr step (.eqRefl _)).eqTrans
    ((added_evaluation _ _ _ _ ih.andE₁ (table_length _ _)).eqTrans
      ((qadd_congr ih.andE₂ ((table_value _ _ _).eqTrans (series_at S d z N).eqSymm)).eqTrans
        (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm))

/-- The actual sum of all factor polynomials has one common degree
and reads as the finite sum of original Mercator values. -/
theorem polynomial_evaluation (S N d z : PTm n) : Γ ⊢[PRAAx]
    length (polynomial S N d) ≐ succ d ⋏ evaluate (polynomial S N d) z ≐ seriesSum S N d z := by
  have all : Γ ⊢[PRAAx] .all (polynomialLaw (Syn.shift S) (var 0) (Syn.shift d) (Syn.shift z)) := by
    ipra_qfind (⟨trivial, trivial⟩) [subst_polynomialLaw]
    · exact polynomial_law_zero S d z
    · exact polynomial_law_succ _ _ _ _ Prf.hyp0
  change Γ ⊢[PRAAx] polynomialLaw S N d z
  simpa only [subst_polynomialLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N

def slopesBounded (S N D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ bounded (entry (Syn.shift S) (var 0)) (pred (Syn.shift D)) (Syn.shift D))

ipra_subst slopesBounded [Syn.subst_shift, Syn.shift_subst]

def precision (N k : PTm n) : PTm n := k+binaryLength N

ipra_subst precision

def degree (N D k : PTm n) : PTm n := terms D (precision N k)

ipra_subst degree

/-- Pay the number of actual factors before fixing the shared
Mercator degree. Every longer finite factor sum satisfies the same
dyadic bound on the closed unit disk. -/
theorem paid_polynomial_tail (S N D k r z : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] slopesBounded S N D)
    (hz : Γ ⊢[PRAAx] bounded z one one) : Γ ⊢[PRAAx]
    distanceBounded (seriesSum S N (degree N D k+r) z) (evaluate (polynomial S N (degree N D k)) z)
      one (unit k) := by
  let K := precision N k
  let d := degree N D k
  have rows : Γ ⊢[PRAAx] termsDistance seriesBody seriesBody N
      (seriesData S (d+r) z) (seriesData S d z) one (unit K) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let A := Syn.shift S
    let M := Syn.shift D
    let T := Syn.shift K
    let b := terms M T
    let Z := Syn.shift z
    let j : PTm (n+1) := var 0
    have hs : Δ ⊢[PRAAx] bounded (entry A j) (pred M) M := hS.allOpen.wk.impE Prf.hyp0
    have hM : Δ ⊢[PRAAx] le one M := by
      simpa only [M, Fm.shift, Syn.shift, subst_le, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
        using hD.shift.wk
    have hZ : Δ ⊢[PRAAx] bounded Z one one := by
      simpa only [Z, Fm.shift, Syn.shift, subst_bounded, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
        using hz.shift.wk
    have room : Δ ⊢[PRAAx] lt (pred M) M :=
      le_congr (.eqRefl _) (Common.pos_of_one_le hM).eqSymm (le_refl _)
    have point := paid_table_tail (entry A j) Z (pred M) M T (Syn.shift r) hM room hs hZ
    have bound := distance_congr (series_at A (b+Syn.shift r) Z j).eqSymm
      ((table_value (entry A j) b Z).eqTrans (series_at A b Z j).eqSymm) (.eqRefl _) (.eqRefl _) point
    simpa only [Δ, A, M, T, K, b, d, Z, j, Syn.shift, subst_seriesData, subst_degree, degree,
      CountedDiskMercatorPolynomial.subst_terms, subst_precision, subst_unit, PTm.subst_add,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using bound
  have total := sum_distance seriesBody seriesBody N _ _ one (unit K) (unit_positive K) rows
  have read := distance_congr (.eqRefl (seriesSum S N (d+r) z))
    (polynomial_evaluation (Γ := Γ) S N d z).andE₂.eqSymm (Common.mul_one_right N) (.eqRefl _) total
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive K) (unit_positive k)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (binary_power_budget N k)) read

theorem actual_paid_mercator_sum_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    ((le one (var 3) ⋏ slopesBounded (var 5) (var 4) (var 3) ⋏ bounded (var 0) one one) ⟶
      distanceBounded (seriesSum (var 5) (var 4) (degree (var 4) (var 3) (var 2) + var 1) (var 0))
        (evaluate (polynomial (var 5) (var 4) (degree (var 4) (var 3) (var 2))) (var 0)) one (unit (var 2))) :=
  closeUniv 6 (.impI (paid_polynomial_tail _ _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorSum
