import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskNormalization
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskChart
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalChartProduct

/-! The same returned split on the marked disk, with its unchanged roots
and exact selected radius factored from every linear term. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qadd qmul qzero evaluate)
open GaussianRationalFiniteProduct (product_zero product_succ product_index_congr)
open GaussianRationalProductReverse (reversed reverseBody reverse_at reverse_product)
open GaussianRationalReconstruction (factors factors_zero factors_succ)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qmul_zero_right qsub_congr)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalReciprocal (power power_zero power_succ)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open RetainedRadiusMark (radiusMark)
open RetainedHorizontalSelectedDiskChart (selectedRadius selectedVertex selected_physical_factor wideQuery wide_query_point)
open RetainedHorizontalSelectedDiskNormalization (data linearBody linear_at normalizedProduct)
open RetainedHorizontalChartProduct (splitChart split_chart_value)
open GaussianTaylorSplitCore (status degree returnedRoots returnedLead returned_product_evaluation root_count)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

@[simp] private theorem subst_radiusMark {m : ℕ} (σ : Fin n → PTm m) (J R : PTm n) (top : Bool) :
    Syn.subst σ (radiusMark J R top) = radiusMark (Syn.subst σ J) (Syn.subst σ R) top := by
  simp [radiusMark, Search.mu]

ipra_subst selectedRadius [RetainedHorizontalCostDiskMask.subst_radiusNumerator,
  RetainedHorizontalCostDiskMask.subst_radiusDenominator, GaussianDominantPairAlgebra.subst_radiusPoint]
ipra_subst selectedVertex [RetainedHorizontalCostDiskMask.subst_center, subst_selectedRadius]

private theorem factor_step (J R N z i : PTm n) (top : Bool)
    (ih : Γ ⊢[PRAAx] factors R N (selectedVertex J R (radiusMark J R top) z top) i ≐
      qmul (power (selectedRadius R (radiusMark J R top)) i) (reversed (linearBody top) N (data J R z top) i)) :
    Γ ⊢[PRAAx] factors R N (selectedVertex J R (radiusMark J R top) z top) (succ i) ≐
      qmul (power (selectedRadius R (radiusMark J R top)) (succ i))
        (reversed (linearBody top) N (data J R z top) (succ i)) := by
  let j := monus N (succ i)
  let t := linearBody top
  let x := data J R z top
  let a := radiusMark J R top
  let ρ := selectedRadius R a
  let b := inst2 (reverseBody t) i (pairT N x)
  have row := (reverse_at (Γ := Γ) t N x i).eqTrans (linear_at J R z j top)
  have f := (selected_physical_factor (Γ := Γ) J R a (entry R j) z top).eqTrans (qmul_congr (.eqRefl ρ) row.eqSymm)
  exact (factors_succ R N (selectedVertex J R a z top) i).eqTrans
    ((qmul_congr f ih).eqTrans
      ((qmul_shuffle ρ b (power ρ i) (reversed t N x i)).eqTrans
        (qmul_congr ((qmul_commutative _ _).eqTrans (power_succ _ _).eqSymm)
          ((qmul_commutative _ _).eqTrans (product_succ (reverseBody t) i (pairT N x)).eqSymm))))

theorem selected_root_product (J R N z : PTm n) (top : Bool)
    (hN : Γ ⊢[PRAAx] length R ≐ N) :
    let a := radiusMark J R top
    Γ ⊢[PRAAx] GaussianRationalReconstruction.product R N (selectedVertex J R a z top) ≐
      qmul (power (selectedRadius R a) N) (normalizedProduct J R z top) := by
  let t := linearBody top
  let x := data J R z top
  let a := radiusMark J R top
  let ρ := selectedRadius R a
  let s (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let law := factors (s R) (s N) (selectedVertex (s J) (s R) (radiusMark (s J) (s R) top) (s z) top) i ≐
    qmul (power (selectedRadius (s R) (radiusMark (s J) (s R) top)) i)
      (reversed t (s N) (data (s J) (s R) (s z) top) i)
  have h : Γ ⊢[PRAAx] law.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have e : Γ ⊢[PRAAx] factors R N (selectedVertex J R a z top) zero ≐
          qmul (power ρ zero) (reversed t N x zero) :=
        (factors_zero _ _ _).eqTrans
          ((qmul_congr (power_zero ρ) (product_zero (reverseBody t) (pairT N x))).eqTrans
            (qmul_one_right qone qone_canonical)).eqSymm
      simpa [law,s,i,reversed,t,x,a,ρ] using e
    · simp [law,s,i]
      exact .impI (factor_step (s J) (s R) (s N) (s z) i top Prf.hyp1)
  have done : Γ ⊢[PRAAx] GaussianRationalReconstruction.product R N (selectedVertex J R a z top) ≐
      qmul (power ρ N) (reversed t N x N) := by
    simpa [law,s,i,t,x,a,ρ,GaussianRationalReconstruction.product] using h
  exact done.eqTrans (qmul_congr (.eqRefl _)
    ((reverse_product t N x).eqTrans (product_index_congr t hN.eqSymm (.eqRefl x))))

def splitLeading (S B T J : PTm n) (top : Bool) : PTm n :=
  let R := returnedRoots S B T
  qmul (returnedLead S B T) (power (selectedRadius R (radiusMark J R top)) (degree S B))

/-- The actual split evaluation at an interior unit query is exactly the
new finite factor product scaled by its original leading coefficient. -/
theorem split_selected_value (S B T J ξ : PTm n) (top : Bool) (hs : Γ ⊢[PRAAx] status S B ≐ one) :
    let R := returnedRoots S B T
    let w := wideQuery R (radiusMark J R top) ξ
    Γ ⊢[PRAAx] evaluate (splitChart S B T J top) w ≐
      qmul (splitLeading S B T J top) (normalizedProduct J R ξ top) := by
  let R := returnedRoots S B T
  let a := radiusMark J R top
  let w := wideQuery R a ξ
  let v := selectedVertex J R a ξ top
  have e := GaussianRationalReconstruction.evaluate_congr (Γ := Γ) (.eqRefl (GaussianTaylorSplitCore.returnedPolynomial S B T))
    (wide_query_point J R a ξ top)
  have f := selected_root_product J R (degree S B) ξ top (root_count S B T hs)
  exact (split_chart_value S B T J w top hs).eqTrans (e.eqTrans
    ((returned_product_evaluation S B T v hs).eqTrans
      ((qmul_congr (.eqRefl _) f).eqTrans (qmul_associative _ _ _).eqSymm)))

theorem split_selected_center (S B T J : PTm n) (top : Bool) (hs : Γ ⊢[PRAAx] status S B ≐ one) :
    Γ ⊢[PRAAx] evaluate (splitChart S B T J top) qzero ≐
      qmul (splitLeading S B T J top) (normalizedProduct J (returnedRoots S B T) qzero top) := by
  let R := returnedRoots S B T
  let a := radiusMark J R top
  have e : Γ ⊢[PRAAx] wideQuery R a qzero ≐ qzero :=
    (qmul_congr (.eqRefl _) (qmul_zero_right (selectedRadius R a))).eqTrans (qmul_zero_right _)
  exact (GaussianRationalReconstruction.evaluate_congr (.eqRefl _) e.eqSymm).eqTrans
    (split_selected_value S B T J qzero top hs)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskSplit
