import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorAnchorFold
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini

/-!
# Swapping finite Taylor degrees with the original retained Dirichlet rows

The cutoff, root table, and harmonic observation are held fixed on the
whole finite rectangle. Its two orders of summation read the original
Taylor coefficients and the original truncated scalar exponentials.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorFiniteExponential

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative power_product)
open GaussianRationalPolynomialExponential
  (inverseFactorial factorial_positive scalarBody scalarSum scalar_body_at)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply sum_congr_bounded)
open GaussianRationalFubini (row column row_entry column_entry)
open GaussianDominantPairAlgebra (radiusPoint radius_multiply radius_congr)
open NonprincipalTaylorCoefficientProgram (coefficient)
open NonprincipalTaylorWeightBounds (weight summand_factor)
open RetainedTaylorAnchorFold (reciprocal summand)
open QuarticTaylorCoefficientProgram (negativeLog)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weight_times_power (p a N j z : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] qmul (weight p a j N) (power z j) ≐
      qmul (reciprocal a N) (qmul (inverseFactorial j) (power (qmul (negativeLog p N) z) j)) := by
  let D := pw N a
  let F := LeanProofs.IPRA.Analysis.Products.fact j
  let L := negativeLog p N
  let A := reciprocal a N
  let B := inverseFactorial j
  let P := power L j
  let Q := power z j
  have hd := GaussianFactorBudget.power_positive (Γ := Γ) N a hN
  have hF := factorial_positive (Γ := Γ) j
  have split : Γ ⊢[PRAAx] radiusPoint one (D*F) ≐ qmul A B :=
    (radius_congr (one_mul one).eqSymm (.eqRefl (D*F))).eqTrans
      (radius_multiply one D one F hd hF).eqSymm
  exact (qmul_congr (qmul_congr split (.eqRefl P)) (.eqRefl Q)).eqTrans
    ((qmul_associative (qmul A B) P Q).eqTrans
      ((qmul_congr (.eqRefl (qmul A B)) (power_product L z j).eqSymm).eqTrans
        (qmul_associative A B (power (qmul L z) j))))

def data (C p q a z : PTm n) : PTm n := pairT (pairT C p) (pairT (pairT q a) z)

ipra_subst data

private def cellTerm (C p q a z i j : PTm n) : PTm n :=
  qmul (NonprincipalTaylorCoefficientProgram.summand C p q a j (succ i)) (power z j)

ipra_subst cellTerm

def cell : PTm 3 :=
  cellTerm (fstT (fstT (var 2))) (sndT (fstT (var 2))) (fstT (fstT (sndT (var 2))))
    (sndT (fstT (sndT (var 2)))) (sndT (sndT (var 2))) (var 0) (var 1)

private theorem cell_at (C p q a z i j : PTm n) :
    Γ ⊢[PRAAx] inst3 cell i j (data C p q a z) ≐ cellTerm C p q a z i j := by
  let d := data C p q a z
  have f : Γ ⊢[PRAAx] fstT d ≐ pairT C p := fst_pair _ _
  have s : Γ ⊢[PRAAx] sndT d ≐ pairT (pairT q a) z := snd_pair _ _
  have r : Γ ⊢[PRAAx] fstT (sndT d) ≐ pairT q a := (congrFst s).eqTrans (fst_pair _ _)
  simp only [cell,inst3,subst_cellTerm,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_congr (cellTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7) with
    [(congrFst f).eqTrans (fst_pair _ _),(congrSnd f).eqTrans (snd_pair _ _),
      (congrFst r).eqTrans (fst_pair _ _),(congrSnd r).eqTrans (snd_pair _ _),
      (congrSnd s).eqTrans (snd_pair _ _),.eqRefl i,.eqRefl j]

private theorem cell_as_exponential (C p q a z i j : PTm n) :
    Γ ⊢[PRAAx] cellTerm C p q a z i j ≐ qmul
      (summand C q a (succ i))
      (qmul (inverseFactorial j) (power (qmul (negativeLog p (succ i)) z) j)) := by
  let N := succ i
  let E := entry C (rem N q)
  let W := weight p a j N
  let P := power z j
  let B := qmul (inverseFactorial j) (power (qmul (negativeLog p N) z) j)
  exact (qmul_congr (summand_factor C p q a j N) (.eqRefl P)).eqTrans
    ((qmul_associative E W P).eqTrans
      ((qmul_congr (.eqRefl E) (weight_times_power p a N j z (Common.one_le_succ i))).eqTrans
        (qmul_associative E (reciprocal a N) B).eqSymm))

private theorem row_as_exponential (C p q a z i L : PTm n) :
    Γ ⊢[PRAAx] row cell i (succ L) (data C p q a z) ≐
      qmul (summand C q a (succ i)) (scalarSum (qmul (negativeLog p (succ i)) z) L) := by
  let x := summand C q a (succ i)
  let u := qmul (negativeLog p (succ i)) z
  have same : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual
      (GaussianRationalFubini.rowBody cell) (multiplyBody scalarBody) (succ L)
      (pairT i (data C p q a z)) (pairT x u) := by
    refine .allI (.impI ?_)
    let sh (t : PTm n) := Syn.shift t
    let j : PTm (n+1) := var 0
    let Δ := lt j (sh (succ L)) :: Γ.map Fm.shift
    let X := summand (sh C) (sh q) (sh a) (succ (sh i))
    let U := qmul (negativeLog (sh p) (succ (sh i))) (sh z)
    have lr := (row_entry (Γ := Δ) cell (sh i) j (data (sh C) (sh p) (sh q) (sh a) (sh z))).eqTrans
      ((cell_at (sh C) (sh p) (sh q) (sh a) (sh z) (sh i) j).eqTrans
        (cell_as_exponential (sh C) (sh p) (sh q) (sh a) (sh z) (sh i) j))
    have rr := multiply_body_at (Γ := Δ) scalarBody X j U
    rw [scalar_body_at] at rr
    simpa only [sh,j,Δ,x,u,X,U,Syn.shift,subst_data,subst_pairT,
      RetainedTaylorAnchorFold.subst_summand,GaussianRationalHorner.subst_qmul,
      QuarticTaylorCoefficientProgram.subst_negativeLog,ConciseIPRA.PTm.subst_succ] using lr.eqTrans rr.eqSymm
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ same).eqTrans
    (sum_multiply scalarBody x (succ L) u)

private theorem column_as_coefficient (C p q a z j N : PTm n) :
    Γ ⊢[PRAAx] column cell j N (data C p q a z) ≐ qmul (coefficient C N p q a j) (power z j) := by
  let u := power z j
  let x := NonprincipalTaylorCoefficientProgram.data C p q a j
  have same : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual
      (GaussianRationalFubini.columnBody cell) (multiplyBody NonprincipalTaylorCoefficientProgram.body)
      N (pairT j (data C p q a z)) (pairT u x) := by
    refine .allI (.impI ?_)
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh N) :: Γ.map Fm.shift
    let U := power (sh z) (sh j)
    let X := NonprincipalTaylorCoefficientProgram.data (sh C) (sh p) (sh q) (sh a) (sh j)
    let W := NonprincipalTaylorCoefficientProgram.summand (sh C) (sh p) (sh q) (sh a) (sh j) (succ i)
    have lr := (column_entry (Γ := Δ) cell i (sh j) (data (sh C) (sh p) (sh q) (sh a) (sh z))).eqTrans
      (cell_at (sh C) (sh p) (sh q) (sh a) (sh z) i (sh j))
    have rr := (multiply_body_at (Γ := Δ) NonprincipalTaylorCoefficientProgram.body U i X).eqTrans
      ((qmul_congr (.eqRefl U) (NonprincipalTaylorCoefficientProgram.body_at i (sh C) (sh p) (sh q) (sh a) (sh j))).eqTrans
        (qmul_commutative U W))
    simpa only [sh,i,Δ,u,x,X,U,Syn.shift,subst_pairT,subst_data,
      GaussianRationalReciprocal.subst_power,NonprincipalTaylorCoefficientProgram.subst_data] using lr.eqTrans rr.eqSymm
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ same).eqTrans
    ((sum_multiply NonprincipalTaylorCoefficientProgram.body u N x).eqTrans (qmul_commutative _ _))

/-- Summing each Dirichlet column reads the original Taylor coefficient
at the common character and logarithm clocks, multiplied by the query power. -/
theorem degree_term (C p q a z j N : PTm n) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalFubini.columnSumBody cell) j (pairT N (data C p q a z)) ≐
      qmul (coefficient C N p q a j) (power z j) :=
  (GaussianRationalFubini.column_sum_at cell j N (data C p q a z)).eqTrans
    (column_as_coefficient C p q a z j N)

/-- Summing each degree row reads the exact reciprocal-power character
summand times the ordinary finite exponential of the actual sampled log. -/
theorem dirichlet_term (C p q a z i L : PTm n) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalFubini.rowSumBody cell) i (pairT (succ L) (data C p q a z)) ≐
      qmul (summand C q a (succ i)) (scalarSum (qmul (negativeLog p (succ i)) z) L) :=
  (GaussianRationalFubini.row_sum_at cell i (succ L) (data C p q a z)).eqTrans
    (row_as_exponential C p q a z i L)

/-- The exact finite Taylor fold with a shared cutoff and shared clocks
equals the fold of original Dirichlet rows times truncated exponentials. -/
theorem interchange (C p q a z N L : PTm n) :
    Γ ⊢[PRAAx] sum (GaussianRationalFubini.columnSumBody cell) (succ L) (pairT N (data C p q a z)) ≐
      sum (GaussianRationalFubini.rowSumBody cell) N (pairT (succ L) (data C p q a z)) :=
  (GaussianRationalFubini.fubini cell N (succ L) (data C p q a z)).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorFiniteExponential
