import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedRightPerronRamp
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourGeometry
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianScaledReciprocalSquareInterval
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFiniteSumReversal
import IPRADerivations.Analysis.Beta.EulerProducts.GaussianEulerBetaProductValue

/-! Reciprocal-square decay of the original scalar Perron mesh away
from ordinate zero, with a finite tail bound on its positive side. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightPerronTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal bounded_product bounded_product_one bound_congr)
open GaussianRationalLowerBounds (lower lower_congr product_lower inverse_bound)
open GaussianRationalNaturalScale (naturalPoint natScale natScale_as_product)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr termsEqual)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianScaledReciprocalSquareInterval (rows tail_bound)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn scaled_tail_bound_on)
open GaussianRationalFiniteSumReversal (reverseBody reverse_body_at sum_reverse)
open RetainedRightContourRootSum (rightPoint mesh_point_succ kernelDenominator)
open RetainedRightContourKernelError (contour_step_bound)
open RetainedHorizontalContourGeometry (point_im_lower)
open RetainedRightPerronRamp (cutoffCell cutoffBody cutoffData subst_cutoffData cutoff_body_at cutoffWindow)
open ComplexQuarticVariation (weightedPhase weighted_phase_bound)
open RetainedPrimePowerEulerName (clock)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At large ordinate, the literal right kernel denominator has the
inverse-square lower bound even though the mesh denominator is unchanged. -/
theorem right_denominator_height_lower (h S H j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    let a := ad j (S*H)
    Γ ⊢[PRAAx] lower (kernelDenominator h S H j) (h*(a*a)) (S*S) := by
  let a := ad j (S*H)
  let z := rightPoint S H j
  let w := qadd z (naturalPoint one)
  have hz : Γ ⊢[PRAAx] lower z a S := point_im_lower (two*S) S j (S*H) hS
  have hw : Γ ⊢[PRAAx] lower w a S :=
    lower_congr (mesh_point_succ two S H j hS).eqSymm (.eqRefl _) (.eqRefl _)
      (point_im_lower ((succ two)*S) S j (S*H) hS)
  have x := product_lower _ z _ one _ S (le_refl one) hS
    (GaussianEulerBetaProductValue.natural_point_lower h) hz
  have y := product_lower _ w _ (one*S) _ S (positive_product _ _ (le_refl one) hS) hS x hw
  exact lower_congr (.eqRefl _) (by dsimp only [a]; ipra_ring) (congrMul (one_mul S) (.eqRefl S)) y

private theorem negative_power_bound (s S H j N : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (weightedPhase (clock s) (clock s) two one j (S*H) S N) (num 3) (pw N two) := by
  have hw := RawCharacterRightStripTail.square_weight (clock s) two one N (le_refl one)
    (le_congr (Common.mul_one_right two).eqSymm (.eqRefl _) (le_refl two)) hN
  exact bounded_radius_mono _ _ _ _ _ (unit_positive _) (pw_one_le hN _)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 3) hw))
    (weighted_phase_bound (clock s) (clock s) two one j (S*H) S N (.andI hN hS))

/-- The exact cell of a single-cutoff scalar observation decays with
both the Euler index and the original absolute ordinate. -/
theorem cutoff_cell_height_bound (p s B h S H j N : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] le one (ad j (S*H))) :
    let a := ad j (S*H)
    Γ ⊢[PRAAx] bounded (cutoffCell p s B h S H j N)
      (num 9*pw B (num 3)*S) ((h*pw N two)*(a*a)) := by
  let a := ad j (S*H)
  let D := h*(a*a)
  let P := pw N two
  let G := pw B (num 3)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hh (positive_product _ _ ha ha)
  have hSS := positive_product _ _ hS hS
  have hP : Γ ⊢[PRAAx] le one P := pw_one_le hN _
  have numer := bound_congr (natScale_as_product G _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one (natural_point_bound G)
      (ComplexPhaseMagnitude.sample_bound_three p B (S*H) j S (.andI hB hS)))
  have inv := inverse_bound _ _ _ hD hSS (right_denominator_height_lower h S H j hS)
  have wd : Γ ⊢[PRAAx] le one (S*(one*D)) := positive_product _ _ hS (positive_product _ _ (le_refl one) hD)
  have ker := bounded_product _ _ _ _ _ _ (le_refl one) hD numer inv
  have w := bounded_product _ _ _ _ _ _ hS (positive_product _ _ (le_refl one) hD) (contour_step_bound S hS) ker
  have both := bounded_product _ _ _ _ _ _ wd hP w (negative_power_bound s S H j N hS hN)
  have hTarget : Γ ⊢[PRAAx] le one ((h*P)*(a*a)) :=
    positive_product _ _ (positive_product _ _ hh hP) (positive_product _ _ ha ha)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ wd hP) hTarget
    (le_of_eq_add (d := zero) (by dsimp only [D,G,P,a]; ipra_ring)) both

/-- Sum the actual single-cutoff cells from the first row strictly above
height `T/S` on the positive ordinate axis. -/
def positiveTail (p s B h S H T N r : PTm n) : PTm n :=
  sum cutoffBody r (cutoffData p s B h S H (S*H+succ T) N)

private theorem positive_offset (S H T i : PTm n) :
    Γ ⊢[PRAAx] ad ((S*H+succ T)+i) (S*H) ≐ succ (T+i) := by
  let d := succ (T+i)
  have e : Γ ⊢[PRAAx] (S*H+succ T)+i ≐ d+S*H := by dsimp only [d]; ipra_ring
  have left := (congrMonus e (.eqRefl (S*H))).eqTrans (add_monus d (S*H))
  have right : Γ ⊢[PRAAx] monus (S*H) ((S*H+succ T)+i) ≐ zero :=
    (le_trans (le_add_right (S*H) (succ T)) (le_add_right _ _)).eqTrans (.eqRefl zero)
  exact (congrAdd left right).eqTrans (add_zero d)

/-- A literal upper-tail bound, already summed in iPRA on the original
mesh. At `T = S*height`, the numerator's S cancels the mesh scale. -/
theorem positive_tail_bound (p s B h S H T N r : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] bounded (positiveTail p s B h S H T N r)
      (num 9*pw B (num 3)*S) ((h*pw N two)*T) := by
  let C := num 9*pw B (num 3)*S
  let D := h*pw N two
  let x := cutoffData p s B h S H (S*H+succ T) N
  refine tail_bound cutoffBody T r C D x hT (positive_product _ _ hh (pw_one_le hN _)) (.allI ?_)
  let sh (z : PTm n) := Syn.shift z
  let Δ := Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let j := (sh S*sh H+succ (sh T))+i
  let a := ad j (sh S*sh H)
  let k := succ (sh T+i)
  have e : Δ ⊢[PRAAx] a ≐ k := positive_offset (sh S) (sh H) (sh T) i
  have ha : Δ ⊢[PRAAx] le one a := le_congr (.eqRefl _) e.eqSymm (Common.one_le_succ (sh T+i))
  have row := cutoff_cell_height_bound (sh p) (sh s) (sh B) (sh h) (sh S) (sh H) j (sh N)
    (Order.shift_one_le hB) (Order.shift_one_le hh) (Order.shift_one_le hS) (Order.shift_one_le hN) ha
  have read := cutoff_body_at (Γ := Δ) (sh p) (sh s) (sh B) (sh h) (sh S) (sh H)
    (sh S*sh H+succ (sh T)) (sh N) i
  simpa only [rows,C,D,x,sh,Syn.shift,Δ,i,k,j,a,subst_cutoffData,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,
    PTm.subst_num,pw,subst_ap2,two,one,PTm.subst_zero] using
    bound_congr read.eqSymm (.eqRefl _) (congrMul (.eqRefl _) (congrMul e e)) row

/-- The upper tail past the integer height T is bounded independently of the mesh. -/
theorem positive_tail_at_height (p s B h S H T N r : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] bounded (positiveTail p s B h S H (S*T) N r)
      (num 9*pw B (num 3)) ((h*pw N two)*T) := by
  have base := positive_product _ _ hh (pw_one_le hN two)
  have st := positive_product _ _ hS hT
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ base st) (positive_product _ _ base hT)
    (le_of_eq_add (d := zero) (by ipra_ring)) (positive_tail_bound p s B h S H (S*T) N r hB hh hS hN st)

/-- The original increasing indices of cells below ordinate `-T/S`. -/
def negativeTail (p s B h S H T N r : PTm n) : PTm n :=
  sum cutoffBody r (cutoffData p s B h S H (monus (S*H) (T+r)) N)

private theorem negative_offset (S H T r i : PTm n)
    (hfit : Γ ⊢[PRAAx] le (T+r) (S*H)) (hi : Γ ⊢[PRAAx] lt i r) :
    let j := monus (S*H) (T+r)+monus r (succ i)
    Γ ⊢[PRAAx] ad j (S*H) ≐ succ (T+i) := by
  let a := monus (S*H) (T+r)
  let b := monus r (succ i)
  let d := succ (T+i)
  let j := a+b
  have e : Γ ⊢[PRAAx] S*H ≐ d+j := by
    have start := natEq (eq_add_of_le hfit)
    have index := natEq (eq_add_of_le hi)
    dsimp only [d,j,a,b]
    ipra_lc start + index
  have hle : Γ ⊢[PRAAx] le j (S*H) := le_congr (.eqRefl _) e.eqSymm (le_add_left j d)
  have left : Γ ⊢[PRAAx] monus j (S*H) ≐ zero := hle.eqTrans (.eqRefl zero)
  have right := (congrMonus e (.eqRefl j)).eqTrans (add_monus d j)
  exact (congrAdd left right).eqTrans (zero_add d)

/-- The matching lower finite tail, with reversal only inside the proof. -/
theorem negative_tail_bound (p s B h S H T N r : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N) (hT : Γ ⊢[PRAAx] le one T)
    (hfit : Γ ⊢[PRAAx] le (T+r) (S*H)) :
    Γ ⊢[PRAAx] bounded (negativeTail p s B h S H T N r)
      (num 9*pw B (num 3)*S) ((h*pw N two)*T) := by
  let C := num 9*pw B (num 3)*S
  let D := h*pw N two
  let x := cutoffData p s B h S H (monus (S*H) (T+r)) N
  let X := GaussianRationalFiniteSumReversal.data r x
  refine bound_congr (sum_reverse cutoffBody r x) (.eqRefl _) (.eqRefl _)
    (scaled_tail_bound_on (reverseBody cutoffBody) T r C D X hT
      (positive_product _ _ hh (pw_one_le hN _)) (.allI (.impI ?_)))
  let sh (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh r) :: Γ.map Fm.shift
  let start := monus (sh S*sh H) (sh T+sh r)
  let offset := monus (sh r) (succ i)
  let j := start+offset
  let a := ad j (sh S*sh H)
  let k := succ (sh T+i)
  have hfit' : Δ ⊢[PRAAx] le (sh T+sh r) (sh S*sh H) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_add,PTm.subst_mul] using hfit.shift.wk
  have e : Δ ⊢[PRAAx] a ≐ k := negative_offset (sh S) (sh H) (sh T) (sh r) i hfit' Prf.hyp0
  have ha : Δ ⊢[PRAAx] le one a := le_congr (.eqRefl _) e.eqSymm (Common.one_le_succ (sh T+i))
  have row := cutoff_cell_height_bound (sh p) (sh s) (sh B) (sh h) (sh S) (sh H) j (sh N)
    (Order.shift_one_le hB).wk (Order.shift_one_le hh).wk (Order.shift_one_le hS).wk (Order.shift_one_le hN).wk ha
  let x' := cutoffData (sh p) (sh s) (sh B) (sh h) (sh S) (sh H) start (sh N)
  have read := (reverse_body_at (Γ := Δ) cutoffBody i (sh r) x').eqTrans
    (cutoff_body_at (sh p) (sh s) (sh B) (sh h) (sh S) (sh H) start (sh N) offset)
  simpa only [scaledRowsBoundedOn,C,D,X,x,sh,Syn.shift,Δ,i,k,j,a,start,offset,x',
    GaussianRationalFiniteSumReversal.subst_data,subst_cutoffData,PTm.subst_mul,PTm.subst_add,PTm.subst_monus,
    PTm.subst_succ,PTm.subst_num,pw,subst_ap2,two,one,PTm.subst_zero] using
    bound_congr read.eqSymm (.eqRefl _) (congrMul (.eqRefl _) (congrMul e e)) row

private def cutoffRange (p s B h S H a N r : PTm n) : PTm n :=
  sum cutoffBody r (cutoffData p s B h S H a N)

private theorem cutoff_range_congr (p s B h S H N : PTm n) {a b r t : PTm n}
    (ea : Γ ⊢[PRAAx] a ≐ b) (er : Γ ⊢[PRAAx] r ≐ t) :
    Γ ⊢[PRAAx] cutoffRange p s B h S H a N r ≐ cutoffRange p s B h S H b N t := by
  apply sum_index_congr cutoffBody er
  ipra_congr (cutoffData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [.eqRefl p,.eqRefl s,.eqRefl B,.eqRefl h,.eqRefl S,.eqRefl H,ea,.eqRefl N]

private theorem cutoff_range_split (p s B h S H a N r t : PTm n) :
    Γ ⊢[PRAAx] cutoffRange p s B h S H a N (r+t) ≐
      qadd (cutoffRange p s B h S H a N r) (cutoffRange p s B h S H (a+r) N t) := by
  let X := cutoffData p s B h S H a N
  let Y := cutoffData p s B h S H (a+r) N
  refine (GaussianRationalMatrixFiniteSums.sum_split cutoffBody r t X).eqTrans (qadd_congr (.eqRefl _) ?_)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ t (pairT r X) Y (.allI (.impI ?_))
  let sh (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh t) :: Γ.map Fm.shift
  let X' := cutoffData (sh p) (sh s) (sh B) (sh h) (sh S) (sh H) (sh a) (sh N)
  have e := (GaussianRationalFiniteProduct.offset_at (Γ := Δ) cutoffBody (sh r) i X').eqTrans
    (cutoff_body_at (sh p) (sh s) (sh B) (sh h) (sh S) (sh H) (sh a) (sh N) (sh r+i))
  have f := cutoff_body_at (Γ := Δ) (sh p) (sh s) (sh B) (sh h) (sh S) (sh H) (sh a+sh r) (sh N) i
  have addr : Δ ⊢[PRAAx] cutoffCell (sh p) (sh s) (sh B) (sh h) (sh S) (sh H) (sh a+(sh r+i)) (sh N) ≐
      cutoffCell (sh p) (sh s) (sh B) (sh h) (sh S) (sh H) ((sh a+sh r)+i) (sh N) := by
    ipra_congr (cutoffCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, (add_assoc _ _ _).eqSymm, .eqRefl _]
  simpa only [termsEqual,X,Y,Δ,sh,i,Syn.shift,X',subst_pairT,subst_cutoffData,PTm.subst_add] using
    e.eqTrans (addr.eqTrans f.eqSymm)

/-- Enlarging the selected window on a fixed mesh adds exactly its two
outer blocks of original left-endpoint cells. -/
theorem cutoff_window_tail_split (p s B h S H U V N : PTm n)
    (hUV : Γ ⊢[PRAAx] le U V) (hV : Γ ⊢[PRAAx] le V (S*H)) (hU : Γ ⊢[PRAAx] le one U) :
    let r := monus V U
    Γ ⊢[PRAAx] qsub (cutoffWindow p s B h S H V N) (cutoffWindow p s B h S H U N) ≐
      qadd (negativeTail p s B h S H U N r) (positiveTail p s B h S H (pred U) N r) := by
  let a := monus (S*H) V
  let b := monus (S*H) U
  let r := monus V U
  let L := negativeTail p s B h S H U N r
  let M := cutoffWindow p s B h S H U N
  let R := positiveTail p s B h S H (pred U) N r
  have eV : Γ ⊢[PRAAx] V ≐ U+r := eq_add_of_le hUV
  have eA : Γ ⊢[PRAAx] a+r ≐ b := by
    have ea := natEq (eq_add_of_le hV)
    have eb := natEq (eq_add_of_le (le_trans hUV hV))
    have ev := natEq eV
    dsimp only [a,b,r]
    ipra_lc eb - ea - ev
  have endA : Γ ⊢[PRAAx] (a+r)+two*U ≐ S*H+succ (pred U) := by
    refine (congrAdd eA (.eqRefl _)).eqTrans ?_
    have eb := natEq (eq_add_of_le (le_trans hUV hV))
    have ep := natEq (Common.pos_of_one_le hU)
    dsimp only [b]
    ipra_lc -eb + ep
  have count : Γ ⊢[PRAAx] two*V ≐ r+(two*U+r) := by ipra_lc 2*natEq eV
  have el : Γ ⊢[PRAAx] a ≐ monus (S*H) (U+r) := congrMonus (.eqRefl _) eV
  have split : Γ ⊢[PRAAx] cutoffWindow p s B h S H V N ≐ qadd L (qadd M R) :=
    (cutoff_range_congr p s B h S H N (.eqRefl a) count).eqTrans
      ((cutoff_range_split p s B h S H a N r (two*U+r)).eqTrans
        (qadd_congr (cutoff_range_congr p s B h S H N el (.eqRefl r))
          ((cutoff_range_split p s B h S H (a+r) N (two*U) r).eqTrans
            (qadd_congr (cutoff_range_congr p s B h S H N eA (.eqRefl _))
              (cutoff_range_congr p s B h S H N endA (.eqRefl _))))))
  have order : Γ ⊢[PRAAx] qadd L (qadd M R) ≐ qadd (qadd L R) M :=
    (qadd_congr (.eqRefl _) (GaussianReciprocalHorner.qadd_commutative M R)).eqTrans
      (qadd_associative L R M).eqSymm
  exact (qsub_congr (split.eqTrans order) (.eqRefl M)).eqTrans
    (GaussianReciprocalHorner.qsub_add_cancel (qadd L R) M (GaussianRationalHorner.qadd_canonical _ _))

/-- Uniform quantitative truncation of the literal two-sided scalar
Perron window on its original mesh, including the boundary row. -/
theorem cutoff_window_truncation (p s B h S H U V N : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le two U)
    (hUV : Γ ⊢[PRAAx] le U V) (hV : Γ ⊢[PRAAx] le V (S*H)) :
    Γ ⊢[PRAAx] distanceBounded (cutoffWindow p s B h S H V N) (cutoffWindow p s B h S H U N)
      (num 27*pw B (num 3)*S) ((h*pw N two)*U) := by
  let r := monus V U
  let C := num 9*pw B (num 3)*S
  let D := h*pw N two
  let L := negativeTail p s B h S H U N r
  let R := positiveTail p s B h S H (pred U) N r
  have h₁ := le_trans Common.one_le_two hU
  have eU := Common.pos_of_one_le h₁
  have hp : Γ ⊢[PRAAx] le one (pred U) := Order.le_of_lt_succ (le_congr (.eqRefl two) eU hU)
  have ep : Γ ⊢[PRAAx] pred U+one ≐ U := (succ_eq_add_one (pred U)).eqSymm.eqTrans eU.eqSymm
  have hi : Γ ⊢[PRAAx] le U (two*pred U) :=
    le_congr ep (by ipra_ring) (add_le_add_left (pred U) hp)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hh (pw_one_le hN _)
  have hDU := positive_product _ _ hD h₁
  have l := negative_tail_bound p s B h S H U N r hB hh hS hN h₁ (le_congr (eq_add_of_le hUV) (.eqRefl _) hV)
  have high : Γ ⊢[PRAAx] bounded R (two*C) (D*U) :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD hp) hDU
      (le_congr (by dsimp only [C,D]; ipra_ring) (by dsimp only [C,D]; ipra_ring) (mul_le_mul_left (C*D) hi))
      (positive_tail_bound p s B h S H (pred U) N r hB hh hS hN hp)
  exact bound_congr (cutoff_window_tail_split p s B h S H U V N hUV hV h₁).eqSymm
    (by dsimp only [C]; ipra_ring) (.eqRefl _) (bounded_sum_same L R C (two*C) (D*U) hDU l high)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightPerronTail
