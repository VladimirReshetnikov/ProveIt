import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskAffineLogFold

/-! # The finite counted Mercator polynomial reads the original norm logarithm -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorLogFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qadd qmul qzero qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open CountedDiskMercatorCell (degree)
open CountedDiskMercatorLogCell (realTwice real_twice_add)
open CountedDiskMercatorRadialBudget (observationStage)
open CountedDiskMercatorRadialTelescope (logSample)
open CountedDiskMercatorSum (seriesData seriesBody seriesSum series_at slopesBounded)
open CountedDiskAffineLogFold (product logSum log_at fold_log)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem real_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] realTwice a ≐ realTwice b :=
  GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
    (RationalGaussianRealPart.embed_congr (congrFst h))

private def realBody (t : PTm 2) : PTm 2 := realTwice t

private theorem real_body_at (t : PTm 2) (i x : PTm n) :
    inst2 (realBody t) i x = realTwice (inst2 t i x) := by
  simp only [realBody, inst2, CountedDiskMercatorLogCell.subst_realTwice]

private theorem real_zero : Γ ⊢[PRAAx] realTwice (qzero : PTm n) ≐ qzero := by
  have h : Γ ⊢[PRAAx] qsub (qzero : PTm n) qzero ≐ qzero := GaussianCoefficientNormOrder.qsub_self _
  have e := real_congr h
  exact e.eqSymm.eqTrans ((CountedDiskMercatorLogCell.real_twice_sub _ _ GaussianRationalSyntheticDivision.qzero_canonical).eqTrans
    (GaussianCoefficientNormOrder.qsub_self _))

private def sumLaw (t : PTm 2) (x i : PTm n) : Fm PTm n :=
  sum (realBody t) i x ≐ realTwice (sum t i x)
ipra_subst sumLaw

private theorem real_sum (t : PTm 2) (x N : PTm n) :
    Γ ⊢[PRAAx] sum (realBody t) N x ≐ realTwice (sum t N x) := by
  have all : Γ ⊢[PRAAx] .all (sumLaw t (Syn.shift x) (var 0)) := by
    ipra_qfind [subst_sumLaw]
    · have e := real_congr (GaussianRationalFiniteSum.sum_zero (Γ := Γ) t x)
      exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans (e.eqTrans real_zero).eqSymm
    · let i : PTm (n+1) := var 0
      let X := Syn.shift x
      let Δ := sumLaw t X i :: Γ.map Fm.shift
      let a := sum t i X
      let b := inst2 t i X
      have ih : Δ ⊢[PRAAx] sum (realBody t) i X ≐ realTwice a := Prf.hyp0
      have row : Δ ⊢[PRAAx] inst2 (realBody t) i X ≐ realTwice b := by
        simp only [real_body_at, b]
        exact .eqRefl _
      have h1 : Δ ⊢[PRAAx] sum (realBody t) (succ i) X ≐ qadd (realTwice a) (realTwice b) :=
        (GaussianRationalFiniteSum.sum_succ (realBody t) i X).eqTrans (qadd_congr ih row)
      have h2 : Δ ⊢[PRAAx] realTwice (sum t (succ i) X) ≐ qadd (realTwice a) (realTwice b) :=
        (real_congr (GaussianRationalFiniteSum.sum_succ t i X)).eqTrans (real_twice_add a b)
      exact h1.eqTrans h2.eqSymm
  change Γ ⊢[PRAAx] sumLaw t x N
  simpa only [subst_sumLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N

private theorem observations (S N D k z : PTm n) (hD : Γ ⊢[PRAAx] le two D)
    (hz : Γ ⊢[PRAAx] bounded z one one) (hS : Γ ⊢[PRAAx] slopesBounded S N D) :
    Γ ⊢[PRAAx] distanceBounded (logSum S N (observationStage D k) z)
      (realTwice (seriesSum S N (degree D k) z)) (N*num 5) (unit k) := by
  let d := degree D k
  let p := observationStage D k
  let x := pairT p (pairT S z)
  let y := seriesData S d z
  have rows : Γ ⊢[PRAAx] termsDistance CountedDiskAffineLogFold.logBody (realBody seriesBody) N x y (num 5) (unit k) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let j : PTm (n+1) := var 0
    let A := Syn.shift S
    let B := Syn.shift D
    let K := Syn.shift k
    let Z := Syn.shift z
    let h := qmul (entry A j) Z
    have hs : Δ ⊢[PRAAx] bounded (entry A j) (pred B) B := hS.allOpen.wk.impE Prf.hyp0
    have hB : Δ ⊢[PRAAx] le two B := by simpa [Δ, B, Fm.shift, Syn.shift] using hD.shift.wk
    have hZ : Δ ⊢[PRAAx] bounded Z one one := by simpa [Δ, Z, Fm.shift, Syn.shift] using hz.shift.wk
    have bound : Δ ⊢[PRAAx] bounded h (pred B) B :=
      bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
        (bounded_product_one_right (le_trans (Common.one_le_succ _) hB) hs hZ)
    have base := CountedDiskMercatorFactorLog.original_affine_log h B K hB (qmul_canonical _ _) bound
    have e : Δ ⊢[PRAAx] realTwice (GaussianFiniteLogarithmPolynomial.value (degree B K) h) ≐
        inst2 (realBody seriesBody) j (seriesData A (degree B K) Z) := by
      rw [real_body_at]
      exact real_congr (series_at A (degree B K) Z j).eqSymm
    have row := distance_congr (log_at A j (observationStage B K) Z).eqSymm e (.eqRefl _) (.eqRefl _) base
    simpa only [Δ,j,A,B,K,Z,x,y,d,p,Syn.shift,subst_pairT,CountedDiskMercatorSum.subst_seriesData,
      CountedDiskMercatorCell.subst_degree,CountedDiskMercatorRadialBudget.subst_observationStage,
      GaussianCoefficientNameBounds.subst_unit,LeanProofs.IPRA.PTm.subst_num] using row
  exact distance_congr (.eqRefl _) (real_sum seriesBody y N) (.eqRefl _) (.eqRefl _)
    (GaussianRationalRiemannRefinement.sum_distance _ _ N x y _ _ (unit_positive _) rows)

/-- The original scalar sample of the exact affine product is within a
uniform explicit error of twice the real part of the finite factor sum. -/
theorem product_log_series (S N D k z : PTm n)
    (hD : Γ ⊢[PRAAx] le two D) (hz : Γ ⊢[PRAAx] bounded z one one)
    (hS : Γ ⊢[PRAAx] slopesBounded S N D) : Γ ⊢[PRAAx]
    distanceBounded (logSample (observationStage D k) (product S N z))
      (realTwice (seriesSum S N (degree D k) z)) (num 25+num 10*N) (unit k) := by
  let p := observationStage D k
  have h := (fold_log S N D p z hD hz hS).andE₂
  have stage : Γ ⊢[PRAAx] le (unit k) (unit p) :=
    pw_le_pw_exp (Common.one_le_succ one) (le_add_right _ _)
  have left := distance_radius_mono _ _ _ _ _ _ (unit_positive p) (unit_positive k)
    (mul_le_mul_left (num 25+num 5*N) stage) h
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive _) left (observations S N D k z hD hz hS))

/-- The same comparison reads the actual summed polynomial by Horner evaluation. -/
theorem product_log_polynomial (S N D k z : PTm n)
    (hD : Γ ⊢[PRAAx] le two D) (hz : Γ ⊢[PRAAx] bounded z one one)
    (hS : Γ ⊢[PRAAx] slopesBounded S N D) : Γ ⊢[PRAAx]
    distanceBounded (logSample (observationStage D k) (product S N z))
      (realTwice (evaluate (CountedDiskMercatorSum.polynomial S N (degree D k)) z))
      (num 25+num 10*N) (unit k) :=
  distance_congr (.eqRefl _)
    (real_congr (CountedDiskMercatorSum.polynomial_evaluation S N (degree D k) z).andE₂.eqSymm)
    (.eqRefl _) (.eqRefl _) (product_log_series S N D k z hD hz hS)

def factorPrecision (N k : PTm n) : PTm n := k+GaussianRootSchedule.binaryLength (num 25+num 10*N)
ipra_subst factorPrecision [GaussianRootSchedule.subst_binaryLength]

/-- The original affine product of the two counted root lists has a paid
scalar logarithm interpretation at the computed common factor precision. -/
theorem paid_original_log_series (R U k z : PTm n)
    (hR : Γ ⊢[PRAAx] CountedDiskBlaschkeCount.rootRadii R (length R))
    (hU : Γ ⊢[PRAAx] CountedDiskMercatorSchedule.outsideRoots U)
    (hz : Γ ⊢[PRAAx] bounded z one one) :
    let N := length R+length U
    let D := CountedDiskMercatorSchedule.denominator U
    let K := factorPrecision N k
    let S := CountedDiskMercatorSchedule.slopes R U
    Γ ⊢[PRAAx] distanceBounded (logSample (observationStage D K) (CountedDiskMercatorNormalization.affineProduct R U z))
      (realTwice (seriesSum S N (degree D K) z)) one (unit k) := by
  let N := length R+length U
  let D := CountedDiskMercatorSchedule.denominator U
  let K := factorPrecision N k
  have hD : Γ ⊢[PRAAx] le two D :=
    le_trans (show Γ ⊢[PRAAx] le two (num 225) by ipra_le 223) (le_add_right _ _)
  have hS := CountedDiskMercatorSchedule.slopes_bounded R U hR hU
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive K) (unit_positive k)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (GaussianRootAdequacySchedule.binary_power_budget (num 25+num 10*N) k))
    (product_log_series _ N D K z hD hz hS)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorLogFold
