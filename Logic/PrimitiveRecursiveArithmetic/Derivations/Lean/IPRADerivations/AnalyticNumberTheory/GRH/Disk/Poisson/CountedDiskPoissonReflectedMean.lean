import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonGeometricError
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugationFiniteOperations
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonSeries

/-! # Reflected positive frequencies of the finite Poisson mean -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonReflectedMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qadd qmul subst_qmul)
open GaussianRationalReciprocal (power powerF subst_power power_zero qone bound_congr bounded_power bounded_product_one_left)
open GaussianRationalMetric (bounded subst_bounded qsub)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_congr qadd_sub_cancel)
open GaussianRationalConjugation (point subst_point point_power point_mul point_congr point_involution_canonical point_bound)
open GaussianRationalPowerAlgebra (power_add power_product qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalOrbitMoments (powerBody powerSum subst_powerSum)
open GaussianRationalFiniteSum
  (sum subst_sum sum_shift_first multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (row column rowBody columnBody rowFirst columnFirst columnSumBody row_entry column_entry column_sum_at)
open GaussianBalancedRadiusSyntax (unit subst_unit unit_positive)
open GaussianRationalDyadicOrbit (rotation degree_sum)
open CountedDiskPoissonGeometricMean (gridData subst_gridData)
open CountedDiskPoissonGeometricError
  (samples sampleCount momentError subst_samples subst_sampleCount subst_momentError)
open CountedDiskCircularPowerExpansion (momentBody momentSum moment_at)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open CountedDiskRationalOrbitRows (orbit_row_sum)
open GaussianRationalCoefficientRecursion (inversePoint)
open GaussianRationalConjugationFiniteOperations (pointBody point_body_at point_sum)
open GaussianRationalSumAlgebra (qadd_associative)
open CountedDiskPoissonSeries (finiteValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gridBody : PTm 3 :=
  qmul (point (power (fstT (sndT (var 2))) (succ (var 1))))
    (power (entry (fstT (var 2)) (var 0)) (sndT (sndT (var 2))+succ (var 1)))

private theorem grid_at (S w e i j : PTm n) : Γ ⊢[PRAAx]
    inst3 gridBody i j (gridData S w e) ≐
      qmul (point (power w (succ j))) (power (entry S i) (e+succ j)) := by
  simp only [gridBody, gridData, inst3, subst_qmul, subst_point, subst_power, subst_entry, subst_fstT,
    subst_sndT, PTm.subst_add, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  let tail := snd_pair (Γ := Γ) S (pairT w e)
  have coeff : Γ ⊢[PRAAx]
      power (fstT (sndT (pairT S (pairT w e)))) (succ j) ≐ power w (succ j) :=
    congrAp2 powerF (.eqRefl (succ j)) tail.fstE
  have sample : Γ ⊢[PRAAx] entry (fstT (pairT S (pairT w e))) i ≐ entry S i :=
    LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (fst_pair _ _) (.eqRefl i)
  have exponent : Γ ⊢[PRAAx] sndT (sndT (pairT S (pairT w e)))+succ j ≐ e+succ j :=
    congrAdd tail.sndE (.eqRefl (succ j))
  exact qmul_congr (point_congr coeff) (congrAp2 powerF exponent sample)

private theorem power_at (z j : PTm n) : inst2 powerBody j z = power z j := by
  simp only [powerBody, inst2, subst_power, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem reflected_term (w z e j : PTm n) : Γ ⊢[PRAAx]
    qmul (point (power w j)) (power z (e+j)) ≐ qmul (power z e) (power (point (qmul w (point z))) j) := by
  let a := point (power w j)
  let b := power z e
  let c := power z j
  have expansion : Γ ⊢[PRAAx] power (point (qmul w (point z))) j ≐ qmul a c :=
    (point_power _ _).eqSymm.eqTrans ((point_congr (power_product w (point z) j)).eqTrans
      ((point_mul _ _).eqTrans (qmul_congr (.eqRefl a)
        ((point_congr (point_power z j).eqSymm).eqTrans
          (point_involution_canonical c (GaussianRationalReciprocal.power_canonical z j))))))
  exact (qmul_congr (.eqRefl a) (power_add z e j)).eqTrans
    ((qmul_associative a b c).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative a b) (.eqRefl c)).eqTrans
        ((qmul_associative b a c).eqTrans (qmul_congr (.eqRefl b) expansion.eqSymm))))

def rowTail (z M : PTm n) : PTm n := sum (shiftBody powerBody) M (point z)
ipra_subst rowTail

theorem grid_row (S w e i M : PTm n) : Γ ⊢[PRAAx]
    row gridBody i M (gridData S w e) ≐
      qmul (power (entry S i) e) (rowTail (qmul w (point (entry S i))) M) := by
  let a := power (entry S i) e
  let z := point (qmul w (point (entry S i)))
  have read : Γ ⊢[PRAAx] row gridBody i M (gridData S w e) ≐
      sum (multiplyBody (shiftBody powerBody)) M (pairT a z) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (rowBody gridBody)
      (multiplyBody (shiftBody powerBody)) M _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    let T := Syn.shift S
    let W := Syn.shift w
    let E := Syn.shift e
    let I := Syn.shift i
    let Z := entry T I
    let arg := point (qmul W (point Z))
    have lhs : Δ ⊢[PRAAx] inst2 (rowBody gridBody) (var 0) (pairT I (gridData T W E)) ≐
        qmul (power Z E) (power arg (succ (var 0))) :=
      (row_entry gridBody I (var 0) _).eqTrans
        ((grid_at T W E I (var 0)).eqTrans (reflected_term W Z E (succ (var 0))))
    have rhs : Δ ⊢[PRAAx] inst2 (multiplyBody (shiftBody powerBody)) (var 0)
        (pairT (power Z E) arg) ≐ qmul (power Z E) (power arg (succ (var 0))) := by
      simpa only [inst2_shiftBody, power_at] using
        (multiply_body_at (Γ := Δ) (shiftBody powerBody) (power Z E) (var 0) arg)
    simpa only [Δ, a, z, I, T, W, E, Z, arg, Syn.shift, subst_pairT, subst_gridData,
      subst_qmul, subst_power, subst_entry, subst_point] using lhs.eqTrans rhs.eqSymm
  exact read.eqTrans (sum_multiply (shiftBody powerBody) a M z)

private theorem grid_column (S w e j N : PTm n) : Γ ⊢[PRAAx]
    column gridBody j N (gridData S w e) ≐ qmul (point (power w (succ j))) (momentSum S N (e+succ j)) := by
  have read : Γ ⊢[PRAAx] column gridBody j N (gridData S w e) ≐
      sum (multiplyBody momentBody) N (pairT (point (power w (succ j))) (pairT S (e+succ j))) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (columnBody gridBody) (multiplyBody momentBody) N _ _
      (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let T := Syn.shift S
    let W := Syn.shift w
    let E := Syn.shift e
    let J := Syn.shift j
    let c := point (power W (succ J))
    have lhs : Δ ⊢[PRAAx] inst2 (columnBody gridBody) (var 0) (pairT J (gridData T W E)) ≐
        qmul c (power (entry T (var 0)) (E+succ J)) :=
      (column_entry gridBody (var 0) J _).eqTrans (grid_at T W E (var 0) J)
    have rhs : Δ ⊢[PRAAx] inst2 (multiplyBody momentBody) (var 0)
        (pairT c (pairT T (E+succ J))) ≐ qmul c (power (entry T (var 0)) (E+succ J)) :=
      (multiply_body_at momentBody c (var 0) _).eqTrans (qmul_congr (.eqRefl _) (moment_at T (var 0) (E+succ J)))
    simpa only [Δ, c, T, W, E, J, Syn.shift, subst_pairT, subst_gridData, subst_power, subst_point,
      PTm.subst_add, ConciseIPRA.PTm.subst_succ] using lhs.eqTrans rhs.eqSymm
  exact read.eqTrans (sum_multiply momentBody (point (power w (succ j))) N _)

def reflectedSum (S w e N M : PTm n) : PTm n := rowFirst gridBody N M (gridData S w e)

private theorem column_bound (a T w e j : PTm n) (hw : Γ ⊢[PRAAx] bounded w one one)
    (h : Γ ⊢[PRAAx] lt (e+succ j) (sampleCount a))
    (hf : Γ ⊢[PRAAx] le (num 4*unit a*unit a) (unit T)) :
    Γ ⊢[PRAAx] bounded (column gridBody j (sampleCount a) (gridData (samples a T) w e))
      (momentError a) (unit T) := by
  let k := e+succ j
  have hpos : Γ ⊢[PRAAx] le one k := le_trans (Common.one_le_succ j) (le_add_left _ _)
  have moment : Γ ⊢[PRAAx] bounded (momentSum (samples a T) (sampleCount a) k) (momentError a) (unit T) :=
    bound_congr (orbit_row_sum (rotation a T) (sampleCount a) k).eqSymm (.eqRefl _) (.eqRefl _)
      (degree_sum a T k hpos h hf)
  have hp : Γ ⊢[PRAAx] bounded (power w (succ j)) one one :=
    bound_congr (.eqRefl _) (pw_base_one _) (pw_base_one _) (bounded_power w one one (succ j) (le_refl one) hw)
  exact bound_congr (grid_column (samples a T) w e j (sampleCount a)).eqSymm (one_mul _) (.eqRefl _)
    (bounded_product_one_left (unit_positive T) (point_bound _ _ _ (le_refl one) hp) moment)

/-- The reflected positive degrees have no matching frequency. -/
theorem reflected_sum_bound (a T w e M : PTm n) (hw : Γ ⊢[PRAAx] bounded w one one)
    (h : Γ ⊢[PRAAx] lt (e+M) (sampleCount a))
    (hf : Γ ⊢[PRAAx] le (num 4*unit a*unit a) (unit T)) :
    Γ ⊢[PRAAx] bounded (reflectedSum (samples a T) w e (sampleCount a) M) (M*momentError a) (unit T) := by
  let S := samples a T
  let N := sampleCount a
  let D := gridData S w e
  let x := pairT N D
  have rows : Γ ⊢[PRAAx] summandsBounded (columnSumBody gridBody) M x (momentError a) (unit T) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    let A := Syn.shift a
    let B := Syn.shift T
    let W := Syn.shift w
    let E := Syn.shift e
    have sw : Δ ⊢[PRAAx] bounded W one one := by
      simpa only [W, Fm.shift, Syn.shift, subst_bounded, ConciseIPRA.PTm.subst_zero,
        ConciseIPRA.PTm.subst_succ] using hw.shift.wk
    have sh : Δ ⊢[PRAAx] lt (E+Syn.shift M) (sampleCount A) := by
      simpa only [A, E, Syn.shift, PTm.subst_add, subst_sampleCount] using (Order.shift_lt h).wk
    have sf : Δ ⊢[PRAAx] le (num 4*unit A*unit A) (unit B) := by
      simpa only [A, B, Fm.shift, Syn.shift, subst_le, PTm.subst_mul, PTm.subst_num, subst_unit] using hf.shift.wk
    have bound := column_bound A B W E (var 0) sw (lt_of_le_of_lt (add_le_add_left E Prf.hyp0) sh) sf
    have move := bound_congr
      (column_sum_at (Γ := Δ) gridBody (var 0) (sampleCount A) (gridData (samples A B) W E)).eqSymm
      (.eqRefl _) (.eqRefl _) bound
    simpa only [Δ, x, D, S, N, A, B, W, E, Syn.shift, subst_pairT, subst_gridData, subst_samples,
      subst_sampleCount, subst_momentError, subst_unit] using move
  exact bound_congr (GaussianRationalFubini.fubini gridBody N M D).eqSymm (.eqRefl _) (.eqRefl _)
    (uniform_sum_bound (columnSumBody gridBody) M x (momentError a) (unit T) (unit_positive T) rows)

private theorem point_power_sum (z M : PTm n) : Γ ⊢[PRAAx]
    point (powerSum z M) ≐ powerSum (point z) M := by
  have rows : Γ ⊢[PRAAx] sum (pointBody powerBody) M z ≐ powerSum (point z) M := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (pointBody powerBody) powerBody M _ _
      (.allI (.impI ?_))
    simp only [Syn.shift, subst_point, point_body_at, power_at]
    exact point_power _ _
  exact (point_sum powerBody M z).eqTrans rows

theorem row_tail_read (z M : PTm n) : Γ ⊢[PRAAx]
    qsub (point (powerSum z (succ M))) qone ≐ rowTail z M := by
  have tail : Γ ⊢[PRAAx] powerSum (point z) (succ M) ≐ qadd qone (rowTail z M) := by
    have split := sum_shift_first (Γ := Γ) powerBody M (point z)
    rw [power_at] at split
    exact split.eqTrans (qadd_congr (power_zero _) (.eqRefl _))
  exact (qsub_congr ((point_power_sum z (succ M)).eqTrans tail) (.eqRefl qone)).eqTrans
    (qadd_sub_cancel qone _ (GaussianRationalFiniteSum.sum_canonical _ _ _))

/-- Pair the geometric sum with the reflected strictly positive tail
using the literal finite Poisson code at this query. -/
theorem finite_value_halves (z M : PTm n) :
    Γ ⊢[PRAAx] finiteValue z (succ M) ≐ qadd (powerSum z (succ M)) (rowTail z M) := by
  let a := powerSum z (succ M)
  change Γ ⊢[PRAAx] qadd (qadd a (point a)) (GaussianRationalMetric.qnegative qone) ≐ _
  exact (qadd_associative a (point a) (GaussianRationalMetric.qnegative qone)).eqTrans
    (qadd_congr (.eqRefl a) (row_tail_read z M))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonReflectedMean
