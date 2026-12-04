import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorDegreeBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorHornerRefinement
import IPRADerivations.Analysis.Polynomials.Horner.GaussianContractiveHornerTail
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling

/-!
# Degree refinement of the actual retained Taylor polynomial

At a shared coefficient clock the lower-degree table is the genuine
low-degree part of every longer table. A cap on the larger table's
scaled coefficients then gives an explicit dyadic error at the original
degree. The coefficient-clock comparisons can be applied separately.
-/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorDegreeRefinement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GeneratedExponentTables (block)
open QuarticTaylorBudgets (termCountFor termCountFor_positive subst_termCountFor)
open RetainedTaylorHornerRefinement (tableAt subst_tableAt)
open NonprincipalExponentTaylorTable (packed_at_pack)
open NonprincipalExponentCoefficient (scheduledExponentCoefficient)
open GaussianRationalHorner (canonical evaluate hornerF qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalPowerExpansion (partialSum terms terms_lookup terms_length)
open GaussianRationalSumSegments (entriesEqual prefix_entries_congr)
open GaussianRationalPolynomialDilation (dilated)
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianRationalTravelScaling (radius ratio inverse_radius)
open RetainedTaylorDegreeBudget (innerNumerator outerNumerator magnitude half_precision radius_numerators)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem term_count_mono (q J k l : PTm n) (hkl : Γ ⊢[PRAAx] le k l) :
    Γ ⊢[PRAAx] le (termCountFor q J k) (termCountFor q J l) :=
  mul_le_mul_left _ (add_le_add_right _ hkl)

theorem table_length (q b J k s : PTm n) :
    Γ ⊢[PRAAx] length (tableAt q b J k s) ≐ termCountFor q J k :=
  GaussianTaylorRows.table_length _ _ _ _ _

private theorem coefficient_at_degree (q b J k s j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (termCountFor q J k)) :
    let T := entry (block q) b
    let N := termCountFor q J k
    Γ ⊢[PRAAx] GaussianBalancedRadiusSyntax.coefficient (tableAt q b J k s) (pred N) j ≐
      scheduledExponentCoefficient (sndT T) q (fstT T) J s j := by
  let T := entry (block q) b
  let N := termCountFor q J k
  let i := monus N (succ j)
  have form : Γ ⊢[PRAAx] succ i+j ≐ N := (AnalyticNumberTheory.Totatives.split_lt hj).eqSymm
  have hi : Γ ⊢[PRAAx] lt i N := le_congr (.eqRefl _) form (le_add_right (succ i) j)
  have he : Γ ⊢[PRAAx] monus N (succ i) ≐ j :=
    (congrMonus form.eqSymm (.eqRefl _)).eqTrans (add_monus' _ _)
  have idx : Γ ⊢[PRAAx] monus (pred N) j ≐ i :=
    ((congrMonus (Common.pos_of_one_le (termCountFor_positive q J k)) (.eqRefl (succ j))).eqTrans
      (succ_monus_succ _ _)).eqSymm
  exact (entry_congr (.eqRefl (tableAt q b J k s)) idx).eqTrans
    ((GaussianTaylorRows.lookup _ _ _ _ _ _ hi).eqTrans
      ((packed_at_pack (sndT T) q (fstT T) J s (monus N (succ i))).eqTrans (by
        ipra_congr (scheduledExponentCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
          with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,he])))

private theorem term_at_degree (q b J k s z j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (termCountFor q J k)) :
    let T := entry (block q) b
    let N := termCountFor q J k
    Γ ⊢[PRAAx] entry (terms (tableAt q b J k s) (pred N) z) j ≐
      qmul (scheduledExponentCoefficient (sndT T) q (fstT T) J s j)
        (GaussianRationalReciprocal.power z j) := by
  let N := termCountFor q J k
  have hN := Common.pos_of_one_le (termCountFor_positive (Γ := Γ) q J k)
  have hj' : Γ ⊢[PRAAx] le j (pred N) := Common.le_of_lt_succ (lt_congr (.eqRefl _) hN hj)
  exact (terms_lookup _ _ _ _ hj').eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (coefficient_at_degree q b J k s j hj) (.eqRefl _))

/-- At a common coefficient clock, the exact shorter Horner program is
the low-degree part of the longer original program. -/
theorem low_part (q b J k l s z : PTm n) (hkl : Γ ⊢[PRAAx] le k l) :
    let N := termCountFor q J k
    let M := termCountFor q J l
    Γ ⊢[PRAAx] partialSum (tableAt q b J l s) (pred M) z N ≐ evaluate (tableAt q b J k s) z := by
  let C := tableAt q b J l s
  let D := tableAt q b J k s
  let N := termCountFor q J k
  let M := termCountFor q J l
  have hn : Γ ⊢[PRAAx] N ≐ succ (pred N) := Common.pos_of_one_le (termCountFor_positive q J k)
  have same : Γ ⊢[PRAAx] entriesEqual (terms C (pred M) z) (terms D (pred N) z) N := by
    refine .allI (.impI ?_)
    let sh (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh N) :: Γ.map Fm.shift
    have hs : Δ ⊢[PRAAx] le (sh k) (sh l) := (Order.shift_le hkl).wk
    have hi : Δ ⊢[PRAAx] lt i (termCountFor (sh q) (sh J) (sh k)) := by
      simpa only [sh,N,Syn.shift,subst_termCountFor,Δ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh N))
    have hj := lt_of_lt_of_le hi (term_count_mono (sh q) (sh J) (sh k) (sh l) hs)
    simpa only [Δ,i,sh,N,M,C,D,Syn.shift,subst_termCountFor,subst_tableAt,PTm.subst_pred,
      GaussianRationalPowerExpansion.subst_terms] using
      (term_at_degree (sh q) (sh b) (sh J) (sh l) (sh s) (sh z) i hj).eqTrans
        (term_at_degree (sh q) (sh b) (sh J) (sh k) (sh s) (sh z) i hi).eqSymm
  have hp := prefix_entries_congr _ _ N N same (le_refl N)
  have hD : Γ ⊢[PRAAx] length D ≐ succ (pred N) := (table_length q b J k s).eqTrans hn
  have full := GaussianRationalPowerExpansion.power_expansion D (pred N) z hD
  have hcount := (terms_length (Γ := Γ) D (pred N) z).eqTrans hn.eqSymm
  exact hp.eqTrans ((congrAp3 hornerF hcount.eqSymm (.eqRefl _) (.eqRefl _)).eqTrans full.eqSymm)

/-- Scaling by the reciprocal of the outer radius puts the original
rational query in the contractive disk with successive integer radii. -/
theorem normalized_query (J z : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128)) :
    Γ ⊢[PRAAx] bounded (ratio (outerNumerator J) (num 128) z)
      (innerNumerator J) (outerNumerator J) := by
  let p := innerNumerator J
  let B := outerNumerator J
  let V : PTm n := num 128
  have hV : Γ ⊢[PRAAx] le one V := Common.one_le_succ (num 127)
  have hB : Γ ⊢[PRAAx] le one B := (radius_numerators J).andE₁
  have hBV := GaussianRationalHorner.positive_product B V hB hV
  have mul := GaussianRationalReciprocal.bounded_product _ _ _ _ _ _ hB hV
    (GaussianDominantPairAlgebra.radius_bounded V B hB) hz
  exact bounded_radius_mono _ _ _ _ _ hBV hB (le_of_eq_add (d := zero) (by ipra_ring)) mul

theorem recover_query (J z : PTm n) (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] qmul (radius (outerNumerator J) (num 128)) (ratio (outerNumerator J) (num 128) z) ≐ z := by
  let B := outerNumerator J
  let V : PTm n := num 128
  have hV : Γ ⊢[PRAAx] le one V := Common.one_le_succ (num 127)
  have hinv := inverse_radius B V (radius_numerators J).andE₁ hV
  exact (GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm.eqTrans
    ((GaussianRationalSyntheticDivision.qmul_congr
      ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans hinv) (.eqRefl z)).eqTrans
      ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
       (GaussianReciprocalHorner.qmul_one_right z hz)))

/-- Increasing the literal degree at a common coefficient clock costs
at most half a dyadic unit if the larger table has the stated outer
coefficient cap. The query and both Horner programs are the original ones. -/
theorem common_clock_degree_refinement (q b J k l s z : PTm n)
    (hkl : Γ ⊢[PRAAx] le k l) (hz : Γ ⊢[PRAAx] canonical z)
    (hInner : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128))
    (hOuter : Γ ⊢[PRAAx] coefficientBounds
      (dilated (tableAt q b J l s) (pred (termCountFor q J l)) (radius (outerNumerator J) (num 128)))
      (magnitude q J)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (tableAt q b J l s) z)
      (evaluate (tableAt q b J k s) z) one (unit (succ k)) := by
  let C := tableAt q b J l s
  let D := tableAt q b J k s
  let N := termCountFor q J k
  let M := termCountFor q J l
  let A := magnitude q J
  let p := innerNumerator J
  let t := radius (outerNumerator J) (num 128)
  let w := ratio (outerNumerator J) (num 128) z
  have hN : Γ ⊢[PRAAx] N ≐ succ (pred N) := Common.pos_of_one_le (termCountFor_positive q J k)
  have hM : Γ ⊢[PRAAx] M ≐ succ (pred M) := Common.pos_of_one_le (termCountFor_positive q J l)
  have hLen : Γ ⊢[PRAAx] length C ≐ succ (pred M) := (table_length q b J l s).eqTrans hM
  have smaller : Γ ⊢[PRAAx] lt (pred N) M :=
    le_congr hN (.eqRefl _) (term_count_mono q J k l hkl)
  have hpred : Γ ⊢[PRAAx] le (pred N) (pred M) :=
    Common.le_of_lt_succ (lt_congr (.eqRefl _) hM smaller)
  have tail := GaussianContractiveHornerTail.finite_tail C (pred M) (pred N) t w A p hLen hpred hOuter
    (normalized_query J z hInner)
  have back := recover_query J z hz
  have large := GaussianRationalTranslation.evaluate_congr (.eqRefl C) back
  have lowH : Γ ⊢[PRAAx] partialSum C (pred M) (qmul t w) (succ (pred N)) ≐
      partialSum C (pred M) (qmul t w) N :=
    congrAp3 hornerF hN.eqSymm (.eqRefl _) (.eqRefl _)
  have small := lowH.eqTrans ((low_part q b J k l s (qmul t w) hkl).eqTrans
    (GaussianRationalTranslation.evaluate_congr (.eqRefl D) back))
  have en : Γ ⊢[PRAAx] A*succ p*pw p (succ (pred N)) ≐ A*outerNumerator J*pw p N :=
    congrMul (.eqRefl _) (congrAp2 powF hN.eqSymm (.eqRefl p))
  have ed : Γ ⊢[PRAAx] pw (succ p) (succ (pred N)) ≐ pw (outerNumerator J) N :=
    congrAp2 powF hN.eqSymm (.eqRefl (outerNumerator J))
  have err : Γ ⊢[PRAAx] distanceBounded (evaluate C z) (evaluate D z)
      (A*outerNumerator J*pw p N) (pw (outerNumerator J) N) :=
    distance_congr large small en ed tail
  have hden := GaussianFactorBudget.power_positive _ N (radius_numerators (Γ := Γ) J).andE₁
  exact distance_radius_mono _ _ _ _ _ _ hden (unit_positive (succ k))
    (le_congr (.eqRefl _) (one_mul _).eqSymm (half_precision q J k)) err

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorDegreeRefinement
