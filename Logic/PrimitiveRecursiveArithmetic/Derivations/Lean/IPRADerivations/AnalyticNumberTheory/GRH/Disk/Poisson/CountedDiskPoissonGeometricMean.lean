import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskMixedOrbitMoments
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini

/-! # Geometric Fourier means on the counted disk

The finite geometric half of the Poisson series is multiplied by an
orbit monomial. Interchanging the two actual finite sums gives the
query powers times the mixed moments of the same sample rows.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonGeometricMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalConjugation (point point_power subst_point)
open GaussianRationalPowerAlgebra (power_product qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalOrbitMoments (powerBody powerSum subst_powerSum)
open GaussianRationalFiniteSum (sum subst_sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini
  (row column rowBody columnBody rowFirst columnFirst rowSumBody columnSumBody
    row_entry column_entry row_sum_at column_sum_at)
open CountedDiskMixedOrbitMoments (mixedPower mixedBody mixedSum mixed_at subst_mixedPower subst_mixedSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gridData (S w e : PTm n) : PTm n := pairT S (pairT w e)
ipra_subst gridData

def gridBody : PTm 3 :=
  qmul (power (fstT (sndT (var 2))) (var 1))
    (mixedPower (entry (fstT (var 2)) (var 0)) (sndT (sndT (var 2))) (var 1))

theorem grid_at (S w e i j : PTm n) : Γ ⊢[PRAAx]
    inst3 gridBody i j (gridData S w e) ≐ qmul (power w j) (mixedPower (entry S i) e j) := by
  simp only [gridBody, gridData, inst3, subst_qmul, subst_power, subst_mixedPower, subst_entry, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let tail := snd_pair (Γ := Γ) S (pairT w e)
  ipra_congr (qmul (power (var 0) (var 1))
    (mixedPower (entry (var 2) (var 3)) (var 4) (var 1)) : PTm 5)
    with [tail.fstE, .eqRefl j, fst_pair _ _, .eqRefl i, tail.sndE]

private theorem geometric_term (w z e j : PTm n) : Γ ⊢[PRAAx]
    qmul (power w j) (mixedPower z e j) ≐ qmul (power z e) (power (qmul w (point z)) j) := by
  let W := power w j
  let Z := power z e
  let P := point (power z j)
  have argument : Γ ⊢[PRAAx] qmul W P ≐ power (qmul w (point z)) j :=
    (qmul_congr (.eqRefl W) (point_power z j)).eqTrans (power_product w (point z) j).eqSymm
  change Γ ⊢[PRAAx] qmul W (qmul Z P) ≐ _
  exact (qmul_associative W Z P).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative W Z) (.eqRefl P)).eqTrans
      ((qmul_associative Z W P).eqTrans (qmul_congr (.eqRefl Z) argument)))

private theorem grid_row (S w e i M : PTm n) : Γ ⊢[PRAAx]
    row gridBody i M (gridData S w e) ≐ qmul (power (entry S i) e) (powerSum (qmul w (point (entry S i))) M) := by
  let a := power (entry S i) e
  let z := qmul w (point (entry S i))
  have read : Γ ⊢[PRAAx] row gridBody i M (gridData S w e) ≐
      sum (multiplyBody powerBody) M (pairT a z) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (rowBody gridBody) (multiplyBody powerBody) M _ _
      (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    let T := Syn.shift S
    let W := Syn.shift w
    let E := Syn.shift e
    let I := Syn.shift i
    let Z := entry T I
    have power_at : inst2 powerBody (var 0 : PTm (n+1)) (qmul W (point Z)) =
        power (qmul W (point Z)) (var 0) := by
      simp only [powerBody, inst2, subst_power, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    have lhs : Δ ⊢[PRAAx] inst2 (rowBody gridBody) (var 0) (pairT I (gridData T W E)) ≐
        qmul (power Z E) (power (qmul W (point Z)) (var 0)) :=
      (row_entry gridBody I (var 0) _).eqTrans
        ((grid_at T W E I (var 0)).eqTrans (geometric_term W Z E (var 0)))
    have rhs : Δ ⊢[PRAAx] inst2 (multiplyBody powerBody) (var 0)
        (pairT (power Z E) (qmul W (point Z))) ≐ qmul (power Z E) (power (qmul W (point Z)) (var 0)) := by
      simpa only [power_at] using (multiply_body_at (Γ := Δ) powerBody (power Z E) (var 0) (qmul W (point Z)))
    simpa only [Δ, a, z, I, T, W, E, Z, Syn.shift, subst_pairT, subst_gridData,
      subst_qmul, subst_power, subst_entry, subst_point] using lhs.eqTrans rhs.eqSymm
  exact read.eqTrans (sum_multiply powerBody a M z)

theorem grid_column (S w e j N : PTm n) : Γ ⊢[PRAAx]
    column gridBody j N (gridData S w e) ≐ qmul (power w j) (mixedSum S N e j) := by
  have read : Γ ⊢[PRAAx] column gridBody j N (gridData S w e) ≐
      sum (multiplyBody mixedBody) N (pairT (power w j) (pairT S (pairT e j))) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (columnBody gridBody) (multiplyBody mixedBody) N _ _
      (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let T := Syn.shift S
    let W := Syn.shift w
    let E := Syn.shift e
    let J := Syn.shift j
    have lhs : Δ ⊢[PRAAx] inst2 (columnBody gridBody) (var 0) (pairT J (gridData T W E)) ≐
        qmul (power W J) (mixedPower (entry T (var 0)) E J) :=
      (column_entry gridBody (var 0) J _).eqTrans (grid_at T W E (var 0) J)
    have rhs : Δ ⊢[PRAAx] inst2 (multiplyBody mixedBody) (var 0)
        (pairT (power W J) (pairT T (pairT E J))) ≐ qmul (power W J) (mixedPower (entry T (var 0)) E J) :=
      (multiply_body_at mixedBody (power W J) (var 0) _).eqTrans (qmul_congr (.eqRefl _) (mixed_at T (var 0) E J))
    simpa only [Δ, T, W, E, J, Syn.shift, subst_pairT, subst_gridData, subst_power] using lhs.eqTrans rhs.eqSymm
  exact read.eqTrans (sum_multiply mixedBody (power w j) N _)

def evaluationBody : PTm 2 :=
  qmul (power (entry (fstT (sndT (var 1))) (var 0)) (sndT (sndT (sndT (var 1)))))
    (powerSum (qmul (fstT (sndT (sndT (var 1)))) (point (entry (fstT (sndT (var 1))) (var 0))))
      (fstT (var 1)))

def geometricSum (S w e N M : PTm n) : PTm n :=
  sum evaluationBody N (pairT M (gridData S w e))
ipra_subst geometricSum

theorem evaluation_at (S w e M i : PTm n) : Γ ⊢[PRAAx]
    inst2 evaluationBody i (pairT M (gridData S w e)) ≐
      qmul (power (entry S i) e) (powerSum (qmul w (point (entry S i))) M) := by
  simp only [evaluationBody, inst2, subst_qmul, subst_power, subst_powerSum, subst_entry, subst_point,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let tail := snd_pair (Γ := Γ) M (gridData S w e)
  let rest := tail.sndE
  ipra_congr (qmul (power (entry (var 0) (var 1)) (var 2))
    (powerSum (qmul (var 3) (point (entry (var 0) (var 1)))) (var 4)) : PTm 5)
    with [tail.fstE, .eqRefl i, rest.sndE, rest.fstE, fst_pair _ _]

/-- Swap the exact circle and frequency loops before estimating the mixed moments. -/
theorem geometric_sum_by_degree (S w e N M : PTm n) : Γ ⊢[PRAAx]
    geometricSum S w e N M ≐ columnFirst gridBody N M (gridData S w e) := by
  have read : Γ ⊢[PRAAx] geometricSum S w e N M ≐ rowFirst gridBody N M (gridData S w e) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded evaluationBody (rowSumBody gridBody)
      N (pairT M (gridData S w e)) (pairT M (gridData S w e)) (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let T := Syn.shift S
    let W := Syn.shift w
    let E := Syn.shift e
    let L := Syn.shift M
    have lhs := evaluation_at (Γ := Δ) T W E L (var 0)
    have rhs := (row_sum_at (Γ := Δ) gridBody (var 0) L _).eqTrans (grid_row T W E (var 0) L)
    simpa only [Δ, T, W, E, L, Syn.shift, subst_pairT, subst_gridData] using lhs.eqTrans rhs.eqSymm
  exact read.eqTrans (GaussianRationalFubini.fubini gridBody N M (gridData S w e))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonGeometricMean
