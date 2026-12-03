import IPRADerivations.AnalyticNumberTheory.GRH.PrincipalTaylorPoleLinear
import IPRADerivations.AnalyticNumberTheory.GRH.PrincipalWeightedExponentialTail
import IPRADerivations.Analysis.RationalArithmetic.Spans.Pivoting.GaussianRationalRowSpanPivotTransfer

/-! The actual harmonic Taylor pole correction has a telescoping
adjacent error bound at the original fractional report radius. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPoleDefect

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_multiply radius_congr)
open GaussianRationalHorner (canonical positive_product qadd qmul qmul_canonical qzero)
open GaussianRationalMetric (bounded qsub qnegative)
open GaussianRationalReciprocal (bound_congr bounded_sum bounded_product)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qadd_commutative qmul_associative qmul_one_right)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qmul_zero_right)
open GaussianRationalSumAlgebra (qadd_associative qadd_swap_tail)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalRowElimination (distribute_right)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianScalarExponentialDiagonal (coefficient coefficient_canonical)
open PrincipalTaylorHarmonicIncrement (input jump signPoint literal_increment_split weighted_quadratic_drop)
open PrincipalTaylorIncrementDiagonal (highPart)
open PrincipalTaylorPoleLinear (weightedCoefficient coefficient_gain gain_paid_by_drop harmonic_linear_error)
open PrincipalTaylorBoundaryWeight (bareBoundary boundary_weight_error)
open NonprincipalOuterLogIncrement (increment)
open NonprincipalOuterGainDrop (numerator denominator denominator_positive dropNumerator dropDenominator drop_den_positive)
open NonprincipalTaylorWideWeight (radiusNumerator)
open GammaEulerConstantName (mesh mesh_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def boundary (p A z N j : PTm n) : PTm n := qmul (bareBoundary A N) (coefficient (input p z N) j)

def slope (p a z N j : PTm n) : PTm n :=
  let A := succ (succ a)
  qadd (qmul (radiusPoint (succ a) one) (weightedCoefficient p A z N (succ j)))
    (qmul z (weightedCoefficient p A z N j))

def defect (p a z N j : PTm n) : PTm n :=
  let A := succ (succ a)
  qsub (qadd (boundary p A z (succ N) (succ j)) (slope p a z N j))
    (boundary p A z N (succ j))

private theorem coefficient_raw (p a z N j : PTm n) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumerator a) (num 128))
    (hN : Γ ⊢[PRAAx] le one N) :
    let Q := mesh p
    Γ ⊢[PRAAx] bounded (coefficient (input p z N) j)
      (pw N (succ a)*numerator Q N) (denominator Q N) := by
  let Q := mesh p
  let D := denominator Q N
  let E := pw N (succ a)
  let x := coefficient (input p z N) j
  let t := radiusPoint E one
  let f := radiusPoint one E
  have he : Γ ⊢[PRAAx] le one E := pw_one_le hN _
  have hd : Γ ⊢[PRAAx] le one D := denominator_positive Q N
  have inv := GaussianRationalTravelScaling.inverse_radius E one he (le_refl _)
  have back : Γ ⊢[PRAAx] qmul t (weightedCoefficient p (succ a) z N j) ≐ x :=
    (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr ((qmul_commutative _ _).eqTrans inv) (.eqRefl _)).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right _ (coefficient_canonical _ _))))
  exact bound_congr back (.eqRefl _) (one_mul D)
    (bounded_product _ _ _ _ _ _ (le_refl one) hd (radius_bounded E one (le_refl one))
      (coefficient_gain p a z N j hc hz hN))

private theorem one_drop (p a z N j X C : PTm n)
    (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumerator a) (num 128))
    (hN : Γ ⊢[PRAAx] le one N)
    (hX : Γ ⊢[PRAAx] bounded X C (succ N*pw N (succ a))) :
    let Q := mesh p
    Γ ⊢[PRAAx] bounded (qmul X (coefficient (input p z N) j))
      (num 257*C*dropNumerator Q N) (dropDenominator Q N) := by
  let Q := mesh p
  let E := pw N (succ a)
  let D := denominator Q N
  let G := numerator Q N
  let Y := succ N
  let R := qmul X (coefficient (input p z N) j)
  have hY : Γ ⊢[PRAAx] le one Y := Common.one_le_succ N
  have hE : Γ ⊢[PRAAx] le one E := pw_one_le hN _
  have hD : Γ ⊢[PRAAx] le one D := denominator_positive Q N
  have old := positive_product (Y*E) D (positive_product _ _ hY hE) hD
  have wider := bounded_product _ _ _ _ _ _ (positive_product _ _ hY hE) hD hX
    (coefficient_raw p a z N j hc hz hN)
  have close : Γ ⊢[PRAAx] bounded R (C*G) (Y*D) :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ old (positive_product _ _ hY hD)
      (le_congr (by ipra_ring : Γ ⊢[PRAAx] (C*G)*(Y*E*D) ≐ (C*(E*G))*(Y*D))
        (.eqRefl _) (le_refl ((C*G)*(Y*E*D)))) wider
  exact gain_paid_by_drop Q N C R (mesh_positive p) hN close

private theorem bare_slope (N a : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] qmul (radiusPoint a one) (radiusPoint one (pw N (succ a))) ≐
      radiusPoint a (pw N (succ a)) :=
  (radius_multiply a one one (pw N (succ a)) (le_refl _) (pw_one_le hN _)).eqTrans
    (radius_congr (Common.mul_one_right _) (one_mul _))

private theorem rearrange_tail (a b c d e : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd (qadd a b) c) (qadd d e) ≐ qadd (qadd (qadd a d) (qadd b e)) c :=
  (qadd_associative _ _ _).eqTrans ((qadd_congr (.eqRefl _) (qadd_commutative _ _)).eqTrans
    ((qadd_associative _ _ _).eqSymm.eqTrans (qadd_congr (GaussianRationalFiniteSum.add_shuffle a b d e) (.eqRefl _))))

private theorem exact_defect (p a z N j : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let A := succ (succ a)
    let Y := succ N
    let m := succ a
    let C := coefficient (input p z N) (succ j)
    let D := coefficient (input p z N) j
    let F := radiusPoint one (pw N A)
    let L := qmul (bareBoundary A Y) (increment N (mesh p))
    let R := qsub (qadd (bareBoundary A Y) (radiusPoint m (pw N A))) (bareBoundary A N)
    let H := highPart (jump p z N) (input p z N) j
    Γ ⊢[PRAAx] defect p a z N j ≐ qadd (qadd (qmul R C) (qmul (qsub F L) (qmul z D)))
      (qmul (bareBoundary A Y) H) := by
  let A := succ (succ a)
  let m := succ a
  let Y := succ N
  let b := bareBoundary A Y
  let f := radiusPoint one (pw N A)
  let v := bareBoundary A N
  let l := increment N (mesh p)
  let h := jump p z N
  let C := coefficient (input p z N) (succ j)
  let D := coefficient (input p z N) j
  let T := qmul z D
  let F := radiusPoint m (pw N A)
  let L := qmul b l
  let H := highPart h (input p z N) j
  let w := qmul b H
  have sign : Γ ⊢[PRAAx] signPoint ≐ (GaussianRationalMatrixFiniteSums.minusOne : PTm n) :=
    (PrincipalWeightedExponentialTail.minus_one_code (Γ := Γ)).eqSymm
  have jumpRead : Γ ⊢[PRAAx] h ≐ qmul (qnegative z) l :=
    (qmul_congr (qmul_congr sign (.eqRefl _)) (.eqRefl _)).eqTrans
      ((qmul_associative _ _ _).eqTrans ((qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans
        ((qmul_associative _ _ _).eqSymm.eqTrans
          (qmul_congr (GaussianRationalMatrixFiniteSums.negative_as_minusOne z).eqSymm (.eqRefl _)))))
  have term : Γ ⊢[PRAAx] qmul b (qmul h D) ≐ qmul (qnegative T) L := by
    have e : Γ ⊢[PRAAx] qmul b (qmul (qmul (qnegative z) l) D) ≐ qmul (qmul (qnegative z) D) (qmul b l) :=
      (qmul_commutative _ _).eqTrans ((qmul_associative _ _ _).eqTrans
        ((GaussianRationalPowerAlgebra.qmul_shuffle (qnegative z) l D b).eqTrans
          (qmul_congr (.eqRefl _) (qmul_commutative _ _))))
    exact (qmul_congr (.eqRefl _) (qmul_congr jumpRead (.eqRefl _))).eqTrans
      (e.eqTrans (qmul_congr (GaussianInverseBinomialRows.negative_product z D).eqSymm (.eqRefl _)))
  have expand : Γ ⊢[PRAAx] boundary p A z Y (succ j) ≐
      qadd (qadd (qmul b C) (qmul (qnegative T) L)) w :=
    (qmul_congr (.eqRefl _) (literal_increment_split p z N j hN)).eqTrans
      ((qmul_add _ _ _).eqTrans (qadd_congr ((qmul_add _ _ _).eqTrans (qadd_congr (.eqRefl _) term)) (.eqRefl _)))
  have linear : Γ ⊢[PRAAx] slope p a z N j ≐ qadd (qmul F C) (qmul f T) :=
    qadd_congr ((qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr (bare_slope N m hN) (.eqRefl _)))
      ((qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans
        (qmul_associative _ _ _)))
  let a₀ := qmul b C
  let a₁ := qmul F C
  let a₂ := qmul (qnegative T) L
  let a₃ := qmul f T
  have gather : Γ ⊢[PRAAx] qadd (qadd a₀ a₁) (qadd a₂ a₃) ≐
      qadd (qmul (qadd b F) C) (qmul (qsub f L) T) :=
    (qadd_associative _ _ _).eqSymm.eqTrans
      ((GaussianRationalRowSpanPivotTransfer.collect_correction (qadd a₀ a₁) f L T).eqTrans
        (qadd_congr (distribute_right b F C).eqSymm (.eqRefl _)))
  have combine : Γ ⊢[PRAAx] qadd (boundary p A z Y (succ j)) (slope p a z N j) ≐
      qadd (qadd (qmul (qadd b F) C) (qmul (qsub f L) T)) w :=
    (qadd_congr expand linear).eqTrans ((rearrange_tail _ _ _ _ _).eqTrans (qadd_congr gather (.eqRefl _)))
  let G := qmul (qadd b F) C
  let E := qmul (qsub f L) T
  let V := qmul v C
  have front : Γ ⊢[PRAAx] qsub G V ≐ qmul (qsub (qadd b F) v) C :=
    (qsub_congr (qmul_commutative _ _) (qmul_commutative _ _)).eqTrans
      ((multiplication_difference C (qadd b F) v).eqTrans (qmul_commutative _ _))
  have reorder : Γ ⊢[PRAAx] qsub (qadd (qadd G E) w) V ≐ qadd (qadd (qsub G V) E) w :=
    (qadd_swap_tail (qadd G E) w (qnegative V)).eqTrans
      (qadd_congr (qadd_swap_tail G E (qnegative V)) (.eqRefl _))
  exact (qsub_congr combine (.eqRefl _)).eqTrans
    (reorder.eqTrans (qadd_congr (qadd_congr front (.eqRefl _)) (.eqRefl _)))

private theorem high_part_congr (x y : PTm n) {i j : PTm n} (e : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] highPart x y i ≐ highPart x y j := by
  have h : Γ ⊢[PRAAx] succ i ≐ succ j := by
    ipra_congr (succ (var 0) : PTm 1) with [e]
  exact GaussianRationalFiniteSum.sum_index_congr (offB GaussianScalarExponentialDiagonal.termBody) e
    (congrPairT (.eqRefl two) (congrPairT (.eqRefl x) (congrPairT (.eqRefl y) h)))

private theorem quadratic_any (p a z N j : PTm n)
    (hN : Γ ⊢[PRAAx] le one N)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumerator a) (num 128)) :
    let Q := mesh p
    let V := succ a
    Γ ⊢[PRAAx] bounded (qmul (bareBoundary V (succ N)) (highPart (jump p z N) (input p z N) j))
      (num 514*V*V*dropNumerator Q N) (dropDenominator Q N) := by
  let Q := mesh p
  let V := succ a
  let h := jump p z N
  let x := input p z N
  let b := bareBoundary V (succ N)
  refine (zero_or_succ j).orE ?_ ?_
  · let Δ := (j ≐ zero) :: Γ
    have e : Δ ⊢[PRAAx] highPart h x j ≐ highPart h x zero :=
      high_part_congr h x Prf.hyp0
    have zeroValue : Δ ⊢[PRAAx] highPart h x zero ≐ qzero :=
      GaussianRationalFiniteSum.sum_zero _ _
    have read := (qmul_congr (.eqRefl b) (e.eqTrans zeroValue)).eqTrans (qmul_zero_right b)
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianMonicResidualRadius.zero_bounded _ _ (drop_den_positive Q N))
  · let Δ := (j ≐ succ (pred j)) :: Γ
    have e : Δ ⊢[PRAAx] highPart h x j ≐ highPart h x (succ (pred j)) :=
      high_part_congr h x Prf.hyp0
    exact bound_congr (qmul_congr (.eqRefl b) e.eqSymm) (.eqRefl _) (.eqRefl _)
      (weighted_quadratic_drop p z N a (pred j) hN.wk hz.wk)

/-- Every genuine positive-degree pole-correction row has a uniform
finite bound by a single positive drop from the same harmonic mesh. -/
theorem defect_drop (p a z N j : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumerator (succ a)) (num 128)) :
    let Q := mesh p
    let A := succ (succ a)
    Γ ⊢[PRAAx] bounded (defect p a z N j)
      (num 1028*A*A*dropNumerator Q N) (dropDenominator Q N) := by
  let Q := mesh p
  let A := succ (succ a)
  let m := succ a
  let Y := succ N
  let b := bareBoundary A Y
  let f := radiusPoint one (pw N A)
  let F := radiusPoint m (pw N A)
  let L := qmul b (increment N Q)
  let R := qsub (qadd b F) (bareBoundary A N)
  let C := coefficient (input p z N) (succ j)
  let D := coefficient (input p z N) j
  let H := highPart (jump p z N) (input p z N) j
  let G := dropNumerator Q N
  let K := dropDenominator Q N
  have hK : Γ ⊢[PRAAx] le one K := drop_den_positive Q N
  have hY : Γ ⊢[PRAAx] le one Y := Common.one_le_succ N
  have hF := positive_product Y (pw N A) hY (pw_one_le hN A)
  have h128 : Γ ⊢[PRAAx] le one (num 128 : PTm n) := Common.one_le_succ (num 127)
  have narrow : Γ ⊢[PRAAx] le (radiusNumerator m*one) (A*num 128) :=
    le_of_eq_add (d := one) (by unfold radiusNumerator A m; ipra_ring)
  have hzA : Γ ⊢[PRAAx] bounded z A one :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ h128 (le_refl _) narrow hz
  have e₁ : Γ ⊢[PRAAx] bounded (qmul R C) (num 257*(m*m)*G) K :=
    one_drop p m z N (succ j) R (m*m) hc hz hN (boundary_weight_error N a hN)
  have h₂ : Γ ⊢[PRAAx] bounded (qmul (qsub f L) z) (A*A) (Y*pw N A) :=
    bound_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right _)
      (bounded_product _ _ _ _ _ _ hF (le_refl one) (harmonic_linear_error N Q a hN (mesh_positive p)) hzA)
  have e₂ : Γ ⊢[PRAAx] bounded (qmul (qsub f L) (qmul z D)) (num 257*(A*A)*G) K :=
    bound_congr (qmul_associative _ _ _) (.eqRefl _) (.eqRefl _)
      (one_drop p m z N j (qmul (qsub f L) z) (A*A) hc hz hN h₂)
  have e₃ : Γ ⊢[PRAAx] bounded (qmul b H) (num 514*A*A*G) K :=
    quadratic_any p m z N j hN hz
  have raw := GaussianRationalPowerDifference.bounded_sum_same _ _ _ _ _ hK
    (GaussianRationalPowerDifference.bounded_sum_same _ _ _ _ _ hK e₁ e₂) e₃
  have aBound : Γ ⊢[PRAAx] le (m*m) (A*A) := sq_le_sq (le_succ_self m)
  have enlargement : Γ ⊢[PRAAx] le (num 257*(m*m)*G+num 257*(A*A)*G+num 514*A*A*G)
      (num 1028*A*A*G) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add_right (num 514*A*A*G)
        (add_le_add_right (num 257*(A*A)*G) (mul_le_mul_right G (mul_le_mul_left (num 257) aBound))))
  exact bound_congr (exact_defect p a z N j hN).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianCoefficientNameBounds.bounded_radius_mono_same hK enlargement raw)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPoleDefect
