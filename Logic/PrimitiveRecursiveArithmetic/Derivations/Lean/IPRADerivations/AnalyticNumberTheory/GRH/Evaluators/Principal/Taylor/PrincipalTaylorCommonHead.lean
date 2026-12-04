import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCoefficientProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedExponentialFoldComparison

/-! At one cutoff and one logarithm clock, the literal principal
coefficient fold is the finite exponential fold with exact unit-bit
rows. The comparison reuses the coefficient and row interchange. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCommonHead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (gcd_rem rem_lt')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPolynomialExponential (factorial_positive)
open GaussianRationalHorner (positive_product)
open GaussianReciprocalHorner (qmul_associative)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply subst_radiusPoint)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalFubini (rowSumBody columnSumBody)
open PrincipalTaylorCoefficientProgram (coefficient)
open RetainedExponentialFoldComparison (finiteWeight)
open RetainedTaylorFiniteExponential (cell degree_term dirichlet_term interchange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitSample (q m : PTm n) : PTm n := radiusPoint (eqb (gcd m q) one) one

private def unitBody : PTm 2 := unitSample (var 1) (var 0)

def unitTable (q : PTm n) : PTm n := sequence unitBody q q

@[simp] theorem subst_unitSample {m : ℕ} (σ : Fin n → PTm m) (q u : PTm n) :
    Syn.subst σ (unitSample q u) = unitSample (Syn.subst σ q) (Syn.subst σ u) := by
  simp only [unitSample,subst_radiusPoint,subst_eqb,LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum.subst_gcd',
    one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
ipra_subst unitTable [subst_sequence]

theorem unit_entry (q i : PTm n) (hi : Γ ⊢[PRAAx] lt i q) :
    Γ ⊢[PRAAx] entry (unitTable q) i ≐ unitSample q i := by
  have e : Γ ⊢[PRAAx] entry (unitTable q) i ≐ inst2 unitBody i q :=
    sequence_decode unitBody hi
  simpa only [unitBody,inst2,subst_unitSample,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using e

theorem unit_table_at (q m : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] entry (unitTable q) (rem m q) ≐ unitSample q m :=
  (unit_entry q (rem m q) (rem_lt' hq m)).eqTrans
    (radius_congr (Common.congrEqb (gcd_rem hq m) (.eqRefl _)) (.eqRefl _))

private theorem summand_eq (q p a j m : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] NonprincipalTaylorCoefficientProgram.summand (unitTable q) p q a j m ≐
      PrincipalTaylorCoefficientProgram.summand p q a j m := by
  let D := pw m a*Products.fact j
  let b := eqb (gcd m q) one
  let F := power (QuarticTaylorCoefficientProgram.negativeLog p m) j
  have hD := positive_product _ _ (pw_one_le hm a) (factorial_positive j)
  have e : Γ ⊢[PRAAx] qmul (unitSample q m) (radiusPoint one D) ≐ radiusPoint b D :=
    (radius_multiply b one one D (le_refl one) hD).eqTrans
      (radius_congr (Common.mul_one_right b) (one_mul D))
  exact (qmul_congr (unit_table_at q m hq) (.eqRefl _)).eqTrans
    ((qmul_associative (unitSample q m) (radiusPoint one D) F).eqSymm.eqTrans (qmul_congr e (.eqRefl _)))

/-- The shared finite-weight table uses the literal principal
coefficient terms at every index. -/
theorem coefficient_eq (q N p a j : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] NonprincipalTaylorCoefficientProgram.coefficient (unitTable q) N p q a j ≐
      coefficient N p q a j := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh N) :: Γ.map Fm.shift
  have qs : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
    simpa only [Δ,sh,Fm.shift,Fm.subst_eq,Syn.shift,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift.wk
  have e := (NonprincipalTaylorCoefficientProgram.body_at (Γ := Δ) i (unitTable (sh q)) (sh p) (sh q) (sh a) (sh j)).eqTrans
    ((summand_eq (sh q) (sh p) (sh a) (sh j) (succ i) qs (Common.one_le_succ _)).eqTrans
      (PrincipalTaylorCoefficientProgram.body_at i (sh p) (sh q) (sh a) (sh j)).eqSymm)
  simpa only [Δ,sh,i,Syn.shift,PrincipalTaylorCoefficientProgram.subst_data,
    NonprincipalTaylorCoefficientProgram.subst_data,subst_unitTable] using e

def sharedData (q p a z : PTm n) : PTm n :=
  RetainedTaylorFiniteExponential.data (unitTable q) p q a z

def finiteHead (q N p a z d : PTm n) : PTm n :=
  sum (rowSumBody cell) N (pairT (succ d) (sharedData q p a z))

ipra_subst sharedData [RetainedTaylorFiniteExponential.subst_data]
ipra_subst finiteHead

theorem finite_head_canonical (q N p a z d : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalHorner.canonical (finiteHead q N p a z d) :=
  sum_canonical _ _ _

/-- The exact shared finite exponential head is the finite degree fold
of the original principal coefficients at that cutoff and clock. -/
theorem finite_head_eq (q N p a z d : PTm n) :
    Γ ⊢[PRAAx] finiteHead q N p a z d ≐
      sum (columnSumBody cell) (succ d) (pairT N (sharedData q p a z)) :=
  (interchange (unitTable q) p q a z N d).eqSymm

theorem degree_row (q N p a z j : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] inst2 (columnSumBody cell) j (pairT N (sharedData q p a z)) ≐
      qmul (coefficient N p q a j) (power z j) :=
  (degree_term (unitTable q) p q a z j N).eqTrans (qmul_congr (coefficient_eq q N p a j hq) (.eqRefl _))

/-- The exact same head reads each live Dirichlet index as its principal
unit bit times the shared finite exponential row. -/
theorem principal_row (q p a z i d : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] inst2 (rowSumBody cell) i (pairT (succ d) (sharedData q p a z)) ≐
      qmul (unitSample q (succ i)) (finiteWeight a p d z (succ i)) := by
  let m := succ i
  let x := GaussianRationalPolynomialExponential.scalarSum
    (qmul (QuarticTaylorCoefficientProgram.negativeLog p m) z) d
  let y := RetainedTaylorAnchorFold.reciprocal a m
  have h := unit_table_at q m hq
  exact (dirichlet_term (unitTable q) p q a z i d).eqTrans
    ((qmul_congr (qmul_congr h (.eqRefl y)) (.eqRefl x)).eqTrans (qmul_associative _ _ _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCommonHead
