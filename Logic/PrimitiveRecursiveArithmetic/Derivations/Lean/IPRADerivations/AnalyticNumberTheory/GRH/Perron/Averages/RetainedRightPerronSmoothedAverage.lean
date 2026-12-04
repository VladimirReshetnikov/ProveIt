import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedRightPerronRamp
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquareMixedTail
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-! Sum scalar Perron errors against the actual sampled prime-power coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightPerronSmoothedAverage

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticDyadicTail (dyadic subst_dyadic)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_represents)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_scale)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum sum_index_congr sum_canonical sum_multiply sum_shift_first
  multiplyBody multiply_body_at)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical qmul qzero positive_product zero_represents)
open GaussianRationalMatrixFiniteSums (negative_as_minusOne sum_zero_of_terms zeroTerms)
open GaussianRationalMetric (bounded distanceBounded qnegative subst_qnegative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSumSegments (subst_segment)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qmul_zero_right qsub_congr
  qzero_add qzero_canonical)
open GaussianReciprocalSquareMixedTail
  (rowNumerator rowDenominator subst_rowNumerator subst_rowDenominator rowsBounded mixed_tail_bound)
open GaussianReciprocalHorner (qadd_zero_right qmul_associative)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count subst_count)
open RetainedPrimeAverageUnsmoothing (rampBody rampNumerator ramp_body_at literal_average_eq smoothed
  windowData subst_windowData subst_rampNumerator)
open RetainedPrimePowerCoefficients (coefficient coefficient_at_one coefficient_at_zero coefficientBody
  coefficientData coefficient_body_at coefficient_table_canonical coefficient_bound subst_coefficientData)
open RetainedPrimePowerEulerName (charClock clock shell subst_charClock subst_clock subst_shell)
open RetainedRightContourRootSum (subst_weightRows)
open RetainedRightPerronRamp (cutoffWindow scalar_ramp_error)
open RetainedRightPerronSeparation (subst_scalarSum perronData perron_summand_at primePowerPerronFold scalarPerronWindow
  subst_perronData)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def sampledData (s q o : PTm n) : PTm n := coefficientData q o (charClock s) (clock s)

ipra_subst sampledData

/-- The original ramp average for the Euler observation's exact coefficient clocks. -/
def sampledAverage (s y h q o : PTm n) : PTm n :=
  smoothed coefficientBody y h (sampledData s q o)

private def targetBody : PTm 2 := multiplyBody (shiftBody (rampBody coefficientBody))

private def targetData (Z s y h q o : PTm n) : PTm n :=
  pairT (qnegative Z) (windowData y h (sampledData s q o))

ipra_subst targetData [subst_windowData]

private theorem move_sign (a Z r : PTm n) :
    Γ ⊢[PRAAx] qmul (qnegative a) (qmul Z r) ≐ qmul (qnegative Z) (qmul r a) :=
  (negative_product a (qmul Z r)).eqSymm.eqTrans
    ((negative_congr ((qmul_commutative a (qmul Z r)).eqTrans (qmul_associative Z r a))).eqTrans
      (negative_product Z (qmul r a)))

private theorem target_at (Z s y h q o i : PTm n) :
    Γ ⊢[PRAAx] inst2 targetBody i (targetData Z s y h q o) ≐
      qmul (qnegative (coefficient q o (charClock s) (clock s) (succ i)))
        (qmul Z (radiusPoint (rampNumerator y h (succ i)) h)) := by
  let x := sampledData s q o
  have v := multiply_body_at (Γ := Γ) (shiftBody (rampBody coefficientBody)) (qnegative Z) i (windowData y h x)
  rw [inst2_shiftBody] at v
  exact v.eqTrans ((qmul_congr (.eqRefl _) ((ramp_body_at coefficientBody y h x (succ i)).eqTrans
      (qmul_congr (.eqRefl _) (coefficient_body_at q o (charClock s) (clock s) (succ i))))).eqTrans
    (move_sign _ _ _).eqSymm)

private theorem ramp_zero_after (y h N : PTm n) (hN : Γ ⊢[PRAAx] le (y+h) N) :
    Γ ⊢[PRAAx] rampNumerator y h N ≐ zero :=
  (congrMonus hN (le_trans (le_add_right y h) hN)).eqTrans (monus_zero zero)

private theorem padded_ramp_eq (s y h q o X : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hX : Γ ⊢[PRAAx] le (y+h) X) :
    Γ ⊢[PRAAx] sum (shiftBody (rampBody coefficientBody)) X (windowData y h (sampledData s q o)) ≐
      sampledAverage s y h q o := by
  let f := rampBody coefficientBody
  let x := sampledData s q o
  let W := windowData y h x
  let N := succ (y+h)
  let r := monus (succ X) N
  have eq : Γ ⊢[PRAAx] succ X ≐ N+r := eq_add_of_le (Order.succ_le_succ hX)
  have tail : Γ ⊢[PRAAx] zeroTerms (offB f) r (pairT N W) := by
    refine .allI (.impI ?_)
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Y := sh y+sh h
    let N' := succ Y+i
    let Δ := lt i (sh r) :: Γ.map Fm.shift
    have read := (offset_at (Γ := Δ) f (succ Y) i (windowData (sh y) (sh h) (sh x))).eqTrans
      (ramp_body_at coefficientBody (sh y) (sh h) (sh x) N')
    have late : Δ ⊢[PRAAx] le Y N' := le_trans (le_succ_self Y) (le_add_right _ _)
    have hh' : Δ ⊢[PRAAx] le one (sh h) := (Order.shift_one_le hh).wk
    have radiusZero : Δ ⊢[PRAAx] radiusPoint zero (sh h) ≐ qzero :=
      canonical_unique _ _ _ (sh h) (ofGaussian_canonical _ _ hh') qzero_canonical hh'
        (radius_represents zero (sh h) hh') (zero_represents _)
    let c := inst2 coefficientBody N' (sh x)
    have atZero : Δ ⊢[PRAAx] qmul (radiusPoint (rampNumerator (sh y) (sh h) N') (sh h)) c ≐ qzero :=
      (qmul_congr ((radius_congr (ramp_zero_after (sh y) (sh h) N' late)
        (.eqRefl (sh h))).eqTrans radiusZero) (.eqRefl c)).eqTrans (qmul_zero_left c)
    simpa only [Δ,zeroTerms,i,sh,Y,N',N,W,Syn.shift,subst_pairT,subst_windowData,PTm.subst_add,PTm.subst_succ]
      using read.eqTrans atZero
  have e := (sum_index_congr f eq (.eqRefl W)).eqTrans ((GaussianRationalMatrixFiniteSums.sum_split f N r W).eqTrans
    ((qadd_congr (.eqRefl _) (sum_zero_of_terms _ _ _ tail)).eqTrans (qadd_zero_right _ (sum_canonical _ _ _))))
  have zeroRow : Γ ⊢[PRAAx] inst2 f zero W ≐ qzero := (ramp_body_at coefficientBody y h x zero).eqTrans
    ((qmul_congr (.eqRefl _) ((coefficient_body_at q o (charClock s) (clock s) zero).eqTrans
      (coefficient_at_zero q o (charClock s) (clock s)))).eqTrans (qmul_zero_right _))
  have dropFirst := (sum_shift_first f X W).eqTrans ((qadd_congr zeroRow (.eqRefl _)).eqTrans
    (qzero_add _ (sum_canonical _ _ _)))
  exact dropFirst.eqSymm.eqTrans (e.eqTrans (literal_average_eq coefficientBody y h x hh
    (coefficient_table_canonical q o (charClock s) (clock s) (succ y))))

/-- At a cutoff covering the smoothing range, the ideal successor-indexed
Perron rows sum to the literal smoothed average with the original sign. -/
theorem normalized_average_eq (Z s y h q o : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hX : Γ ⊢[PRAAx] le (y+h) (dyadic (shell s))) :
    Γ ⊢[PRAAx] sum targetBody (dyadic (shell s)) (targetData Z s y h q o) ≐
      qmul (qnegative Z) (sampledAverage s y h q o) :=
  (sum_multiply (shiftBody (rampBody coefficientBody)) (qnegative Z) _ _).eqTrans
    (qmul_congr (.eqRefl _) (padded_ramp_eq s y h q o _ hh hX))

ipra_subst scalarPerronWindow [subst_scalarSum,subst_segment,subst_weightRows,two,one,PTm.subst_succ,PTm.subst_zero]

/-- Scalar right-edge inversion at the original finite prime-power cutoff.
The error keeps the inverse square at each actual positive coefficient index. -/
def scalarRowErrors (p s y h S H U Z A D : PTm n) : Fm PTm n :=
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let N := succ i
  .all (lt i (dyadic (shell (sh s))) ⟶
    distanceBounded (scalarPerronWindow (sh p) (sh s) (sh y) (sh h) (sh S) (sh H) (sh U) N)
      (qmul (sh Z) (radiusPoint (rampNumerator (sh y) (sh h) N) (sh h)))
      (sh A) (sh D*(N*N)))

ipra_subst scalarRowErrors [Syn.subst_shift,Syn.shift_subst]

private theorem scalar_row_error_at (p s y h S H U Z A D i : PTm n)
    (rows : Γ ⊢[PRAAx] scalarRowErrors p s y h S H U Z A D)
    (hi : Γ ⊢[PRAAx] lt i (dyadic (shell s))) :
    Γ ⊢[PRAAx] distanceBounded (scalarPerronWindow p s y h S H U (succ i))
      (qmul Z (radiusPoint (rampNumerator y h (succ i)) h)) A (D*(succ i*succ i)) := by
  have step := rows.allE i
  simp only [Fm.subst_imp,subst_lt,subst_dyadic,subst_shell,GaussianRationalMetric.subst_distanceBounded,
    subst_scalarPerronWindow,GaussianRationalHorner.subst_qmul,GaussianDominantPairAlgebra.subst_radiusPoint,
    subst_rampNumerator,PTm.subst_mul,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at step
  exact .impE step hi

/-- Alongside the inverse-square scalar error, retain a separate fixed
per-row error from the sampled window. -/
def scalarMixedRowErrors (p s y h S H U Z A D E F : PTm n) : Fm PTm n :=
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let N := succ i
  .all (lt i (dyadic (shell (sh s))) ⟶
    distanceBounded (scalarPerronWindow (sh p) (sh s) (sh y) (sh h) (sh S) (sh H) (sh U) N)
      (qmul (sh Z) (radiusPoint (rampNumerator (sh y) (sh h) N) (sh h)))
      (rowNumerator (sh A) (sh D) (sh E) (sh F) N) (rowDenominator (sh D) (sh F) N))

ipra_subst scalarMixedRowErrors [Syn.subst_shift,Syn.shift_subst]

private theorem scalar_mixed_row_error_at (p s y h S H U Z A D E F i : PTm n)
    (rows : Γ ⊢[PRAAx] scalarMixedRowErrors p s y h S H U Z A D E F)
    (hi : Γ ⊢[PRAAx] lt i (dyadic (shell s))) :
    Γ ⊢[PRAAx] distanceBounded (scalarPerronWindow p s y h S H U (succ i))
      (qmul Z (radiusPoint (rampNumerator y h (succ i)) h))
      (rowNumerator A D E F (succ i)) (rowDenominator D F (succ i)) := by
  have step := rows.allE i
  simp only [Fm.subst_imp,subst_lt,subst_dyadic,subst_shell,GaussianRationalMetric.subst_distanceBounded,
    subst_scalarPerronWindow,GaussianRationalHorner.subst_qmul,GaussianDominantPairAlgebra.subst_radiusPoint,
    subst_rampNumerator,subst_rowNumerator,subst_rowDenominator,
    PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at step
  exact .impE step hi

private theorem mixed_denominator_positive (D F i : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] le one (rowDenominator D F (succ i)) := by
  have hi : Γ ⊢[PRAAx] le one (succ i) := Common.one_le_succ i
  exact positive_product _ _ (positive_product _ _ hD (positive_product _ _ hi hi)) hF

/-- Mixed errors for a single cutoff at all positive indices in the
literal Euler sample. Both cutoffs use the same report window and turn. -/
def cutoffMixedRowErrors (p s B h S H U Z A D E F : PTm n) : Fm PTm n :=
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let N := succ i
  .all (lt i (dyadic (shell (sh s))) ⟶
    distanceBounded (cutoffWindow (sh p) (sh s) (sh B) (sh h) (sh S) (sh H) (sh U) N)
      (qmul (sh Z) (radiusPoint (monus (sh B) N) (sh h)))
      (rowNumerator (sh A) (sh D) (sh E) (sh F) N) (rowDenominator (sh D) (sh F) N))

/-- Combine the actual two cutoffs without folding the uniform sampling
errors into the terms that decay quadratically in the index. -/
theorem scalar_mixed_rows_from_cutoffs (p s y h S H U Z A₁ A₂ D E₁ E₂ F : PTm n)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hh : Γ ⊢[PRAAx] le one h)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (upper : Γ ⊢[PRAAx] cutoffMixedRowErrors p s (y+h) h S H U Z A₁ D E₁ F)
    (lower : Γ ⊢[PRAAx] cutoffMixedRowErrors p s y h S H U Z A₂ D E₂ F) :
    Γ ⊢[PRAAx] scalarMixedRowErrors p s y h S H U Z (A₁+A₂) D (E₁+E₂) F := by
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let N := succ i
  let Δ := lt i (dyadic (shell (sh s))) :: Γ.map Fm.shift
  let r₁ := rowNumerator (sh A₁) (sh D) (sh E₁) (sh F) N
  let r₂ := rowNumerator (sh A₂) (sh D) (sh E₂) (sh F) N
  let den := rowDenominator (sh D) (sh F) N
  have at_row (B A E : PTm n) (rows : Γ ⊢[PRAAx] cutoffMixedRowErrors p s B h S H U Z A D E F) :
      Δ ⊢[PRAAx] distanceBounded (cutoffWindow (sh p) (sh s) (sh B) (sh h) (sh S) (sh H) (sh U) N)
        (qmul (sh Z) (radiusPoint (monus (sh B) N) (sh h)))
        (rowNumerator (sh A) (sh D) (sh E) (sh F) N) den :=
    .impE rows.allOpen.wk Prf.hyp0
  have size : Δ ⊢[PRAAx] le (sh U) (sh S*sh H) := by
    simpa only [Δ,sh,Syn.shift,PTm.subst_mul] using
      (Order.shift_le hU).wk (ψ := lt i (dyadic (shell (sh s))))
  have cap := scalar_ramp_error (Γ := Δ) (sh p) (sh s) (sh y) (sh h) (sh S) (sh H) (sh U) N
    (sh Z) r₁ r₂ den size (Order.shift_one_le hh).wk
    (mixed_denominator_positive (sh D) (sh F) i (Order.shift_one_le hD).wk (Order.shift_one_le hF).wk)
    (by simpa only [r₁,sh,Syn.shift,PTm.subst_add] using at_row (y+h) A₁ E₁ upper)
    (at_row y A₂ E₂ lower)
  exact distance_congr (.eqRefl _) (.eqRefl _)
    (by simp only [r₁,r₂,N,sh,rowNumerator,Syn.shift,PTm.subst_add]; ipra_ring)
    (.eqRefl _) cap

/-- Weight one scalar error by the original prime-power coefficient. -/
private theorem prime_power_successor_error (p s y h q o S H U Z A D E F i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (hi : Γ ⊢[PRAAx] lt i (dyadic (shell s)))
    (rows : Γ ⊢[PRAAx] scalarMixedRowErrors p s y h S H U Z A D E F) :
    let B := num 65*binaryLength (dyadic (shell s))
    Γ ⊢[PRAAx] bounded
      (inst2 (differenceBody RetainedRightPerronSeparation.coefficientBody targetBody) i
        (pairT (perronData p s y h q o S H U) (targetData Z s y h q o)))
      (rowNumerator (B*A) (num 64*D) (B*E) (num 64*F) (succ i))
      (rowDenominator (num 64*D) (num 64*F) (succ i)) := by
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have den := mixed_denominator_positive D F i hD hF
  have coeff := coefficient_bound q o (charClock s) (clock s) (succ i)
    (dyadic (shell s)) hq ho (le_add_left _ _) hi
  have weighted := distance_mul_left h64 den (bounded_negative _ _ _ h64 coeff)
    (scalar_mixed_row_error_at p s y h S H U Z A D E F i rows hi)
  have scaled := distance_radius_scale (positive_product _ _ h64 den) h64 weighted
  have read := (difference_body_at (Γ := Γ) RetainedRightPerronSeparation.coefficientBody targetBody i
    (perronData p s y h q o S H U) (targetData Z s y h q o)).eqTrans
    (qsub_congr (perron_summand_at p s y h q o S H U i) (target_at Z s y h q o i))
  exact bound_congr read.eqSymm (by dsimp only [rowNumerator]; ipra_ring)
    (by dsimp only [rowDenominator]; ipra_ring) scaled

/-- Sum the mixed scalar errors using the actual coefficients and original
cutoff. Only the fixed per-row error is multiplied by the number of rows. -/
theorem prime_power_perron_average_mixed_error (p s y h q o S H U Z A D E F : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hh : Γ ⊢[PRAAx] le one h) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (hX : Γ ⊢[PRAAx] le (y+h) (dyadic (shell s)))
    (rows : Γ ⊢[PRAAx] scalarMixedRowErrors p s y h S H U Z A D E F) :
    let X := dyadic (shell s)
    let B := num 65*binaryLength X
    Γ ⊢[PRAAx] distanceBounded (primePowerPerronFold p s y h q o S H U)
      (qmul (qnegative Z) (sampledAverage s y h q o))
      ((B*A)*(num 64*F)+(B*E)*pred X*(num 64*D)) ((num 64*D)*(num 64*F)) := by
  let X := dyadic (shell s)
  let L := pred X
  let B := num 65*binaryLength X
  let D' := num 64*D
  let F' := num 64*F
  let f := RetainedRightPerronSeparation.coefficientBody
  let P := perronData p s y h q o S H U
  let Q := targetData Z s y h q o
  let t := differenceBody f targetBody
  let x := pairT P Q
  have Xeq : Γ ⊢[PRAAx] X ≐ succ L := Common.pos_of_one_le (unit_positive (two*shell s))
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have hD' : Γ ⊢[PRAAx] le one D' := positive_product _ _ h64 hD
  have hF' : Γ ⊢[PRAAx] le one F' := positive_product _ _ h64 hF
  have range : Γ ⊢[PRAAx] rowsBounded (shiftBody t) one L (B*A) D' (B*E) F' x := by
    refine .allI (.impI ?_)
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let N := succ (succ i)
    let Δ := lt i (sh L) :: Γ.map Fm.shift
    have len : Δ ⊢[PRAAx] dyadic (shell (sh s)) ≐ succ (sh L) := by
      simpa only [Δ,sh,X,Fm.shift,Syn.shift,Fm.subst_eq,subst_dyadic,subst_shell,PTm.subst_succ]
        using Xeq.shift.wk
    have hi : Δ ⊢[PRAAx] lt (succ i) (dyadic (shell (sh s))) :=
      lt_congr (.eqRefl _) len.eqSymm (Order.succ_le_succ Prf.hyp0)
    have ho' : Δ ⊢[PRAAx] lt (sh o) (count (sh q)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,subst_count] using ho.shift.wk
    have rows' : Δ ⊢[PRAAx] scalarMixedRowErrors (sh p) (sh s) (sh y) (sh h) (sh S) (sh H) (sh U)
        (sh Z) (sh A) (sh D) (sh E) (sh F) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_scalarMixedRowErrors] using rows.shift.wk
    have err := prime_power_successor_error
      (sh p) (sh s) (sh y) (sh h) (sh q) (sh o) (sh S) (sh H) (sh U) (sh Z)
      (sh A) (sh D) (sh E) (sh F) (succ i) (Order.shift_one_le hq).wk ho'
      (Order.shift_one_le hD).wk (Order.shift_one_le hF).wk hi rows'
    have idx : Δ ⊢[PRAAx] N ≐ succ (one+i) := by dsimp only [N]; ipra_ring
    have final := bound_congr (.eqRefl _)
      (congrAdd (.eqRefl _) (congrMul (.eqRefl _)
        (congrMul (.eqRefl _) (congrMul idx idx))))
      (congrMul (congrMul (.eqRefl _) (congrMul idx idx)) (.eqRefl _)) err
    simpa only [Δ,i,sh,B,D',F',X,x,P,Q,t,f,rowNumerator,rowDenominator,Syn.shift,inst2_shiftBody,subst_pairT,
      subst_perronData,subst_targetData,subst_dyadic,subst_shell,GaussianRootSchedule.subst_binaryLength,
      PTm.subst_mul,PTm.subst_num,one,PTm.subst_succ,PTm.subst_zero] using final
  have zeroCoeff : Γ ⊢[PRAAx] qnegative (coefficient q o (charClock s) (clock s) one) ≐ qzero :=
    (negative_congr (coefficient_at_one q o (charClock s) (clock s))).eqTrans
      ((negative_as_minusOne qzero).eqTrans (qmul_zero_right _))
  have zeroRow : Γ ⊢[PRAAx] inst2 t zero x ≐ qzero :=
    (difference_body_at f targetBody zero P Q).eqTrans
      ((qsub_congr
        ((perron_summand_at p s y h q o S H U zero).eqTrans
          ((qmul_congr zeroCoeff (.eqRefl _)).eqTrans (qmul_zero_left _)))
        ((target_at Z s y h q o zero).eqTrans
          ((qmul_congr zeroCoeff (.eqRefl _)).eqTrans (qmul_zero_left _)))).eqTrans
      (GaussianCoefficientNormOrder.qsub_self _))
  have drop := (sum_index_congr t Xeq (.eqRefl x)).eqTrans ((sum_shift_first t L x).eqTrans
    ((qadd_congr zeroRow (.eqRefl _)).eqTrans (qzero_add _ (sum_canonical _ _ _))))
  have target := (finite_sum_difference f targetBody X P Q).eqTrans
    (qsub_congr (.eqRefl _) (normalized_average_eq Z s y h q o hh hX))
  exact bound_congr (drop.eqSymm.eqTrans target)
    (by dsimp only [B,L,D',F',X]; ipra_ring)
    (by dsimp only [D',F']; ipra_ring)
    (mixed_tail_bound (shiftBody t) one L (B*A) D' (B*E) F' x
      (le_refl one) hD' hF' range)

/-- Spend half the requested tolerance on each of the two aggregated
errors. The payment terms use the literal coefficient cutoff. -/
theorem prime_power_perron_average_mixed_paid (p s y h q o S H U Z A D E F v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hh : Γ ⊢[PRAAx] le one h) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (hX : Γ ⊢[PRAAx] le (y+h) (dyadic (shell s)))
    (square : let B := num 65*binaryLength (dyadic (shell s))
      Γ ⊢[PRAAx] le ((B*A)*unit (succ v)) (num 64*D))
    (fixed : let X := dyadic (shell s)
      let B := num 65*binaryLength X
      Γ ⊢[PRAAx] le ((B*E)*pred X*unit (succ v)) (num 64*F))
    (rows : Γ ⊢[PRAAx] scalarMixedRowErrors p s y h S H U Z A D E F) :
    Γ ⊢[PRAAx] distanceBounded (primePowerPerronFold p s y h q o S H U)
      (qmul (qnegative Z) (sampledAverage s y h q o)) one (unit v) := by
  let X := dyadic (shell s)
  let B := num 65*binaryLength X
  let D' := num 64*D
  let F' := num 64*F
  let C := B*A
  let L := B*E*pred X
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have hD' := positive_product _ _ h64 hD
  have hF' := positive_product _ _ h64 hF
  have doubled := Common.add_le_add (mul_le_mul_right F' square) (mul_le_mul_right D' fixed)
  have u : Γ ⊢[PRAAx] unit (succ v) ≐ unit v*two := pw_succ two v
  have factor : Γ ⊢[PRAAx] C*unit (succ v)*F'+L*unit (succ v)*D' ≐
      two*((C*F'+L*D')*unit v) :=
    (congrAdd (congrMul (congrMul (.eqRefl C) u) (.eqRefl F'))
      (congrMul (congrMul (.eqRefl L) u) (.eqRefl D'))).eqTrans (by ipra_ring)
  have paid : Γ ⊢[PRAAx] le ((C*F'+L*D')*unit v) (one*(D'*F')) :=
    mul_le_cancel (le_congr factor (by dsimp only [D',F']; ipra_ring) doubled)
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hD' hF') (unit_positive v) paid
    (prime_power_perron_average_mixed_error p s y h q o S H U Z A D E F hq ho hh hD hF hX rows)

/-- Sum the original inverse-square scalar comparison as the zero
fixed-error case. -/
theorem prime_power_perron_average_error (p s y h q o S H U Z A D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hh : Γ ⊢[PRAAx] le one h) (hD : Γ ⊢[PRAAx] le one D)
    (hX : Γ ⊢[PRAAx] le (y+h) (dyadic (shell s)))
    (rows : Γ ⊢[PRAAx] scalarRowErrors p s y h S H U Z A D) :
    Γ ⊢[PRAAx] distanceBounded (primePowerPerronFold p s y h q o S H U)
      (qmul (qnegative Z) (sampledAverage s y h q o))
      ((num 65*binaryLength (dyadic (shell s)))*A) (num 64*D) := by
  have mixed : Γ ⊢[PRAAx] scalarMixedRowErrors p s y h S H U Z A D zero one := by
    refine .allI (.impI ?_)
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (dyadic (shell (sh s))) :: Γ.map Fm.shift
    have shifted : Δ ⊢[PRAAx] scalarRowErrors (sh p) (sh s) (sh y) (sh h) (sh S) (sh H)
        (sh U) (sh Z) (sh A) (sh D) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_scalarRowErrors] using rows.shift.wk
    have c := scalar_row_error_at (sh p) (sh s) (sh y) (sh h) (sh S) (sh H) (sh U)
      (sh Z) (sh A) (sh D) i shifted Prf.hyp0
    exact distance_congr (.eqRefl _) (.eqRefl _)
      (by simp only [rowNumerator,sh,Syn.shift,one,PTm.subst_succ,PTm.subst_zero]; ipra_ring)
      (by simp only [rowDenominator,sh,i,Syn.shift,one,PTm.subst_succ,PTm.subst_zero]; ipra_ring) c
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have den := positive_product _ _ h64 hD
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ den (positive_product _ _ h64 (le_refl one)))
    den (le_of_eq_add (d := zero) (by ipra_ring))
    (prime_power_perron_average_mixed_error p s y h q o S H U Z A D zero one hq ho hh hD (le_refl one) hX mixed)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightPerronSmoothedAverage
