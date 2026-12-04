import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowSignedFiber
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowWeightedMinor
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantTranspose

/-!
# Weighted squared minors in the actual Gram determinant expansion

Each original signed fiber of the weighted Gram expansion is the natural
row weight product times the conjugated row determinant multiplied by
that same determinant.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedFiber

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantTranspose (scalar_det_transpose)
open LeanProofs.IPRA.Analysis.GaussianRationalConjugation (point point_congr point_represents)
open LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale (naturalPoint natural_point_represents natural_product_value)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (native native_conjugate_product)
open LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (conjugate)
open LeanProofs.IPRA.Analysis.GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open LeanProofs.IPRA.Analysis.GaussianRootAlgebra (equal equal_of_values re_scale im_scale equal_refl equal_trans)
open LeanProofs.IPRA.Analysis.ComplexLogarithmRemainder (normSq scale eval_re_code eval_im_code)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul represents represents_congr qmul_represents positive_product)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qmul_associative)
open TerminalRowOrdering (rowProduct)
open TerminalRowMultiplicity (digitRows)
open TerminalRowMinor (rowMinor)
open TerminalRowSignedFiber (orderedFiberSum ordered_fiber_sum_eq)
open TerminalRowWeightedGram (weightedAdjoint)
open TerminalRowWeightedMinor (weighted_selected_minor weight_fold)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The signed ordered terms of a Gram fiber sum to the natural weight times the squared modulus. -/
theorem weighted_fiber_sum_eq (w : PTm 2) (A b N u x : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] orderedFiberSum (weightedAdjoint w A b N x) A b N u ≐
      qmul (naturalPoint (rowProduct w (digitRows b N u) N x))
        (qmul (point (scalarDet (rowMinor A (digitRows b N u) N) N))
          (scalarDet (rowMinor A (digitRows b N u) N) N)) := by
  let P := digitRows b N u
  let D := scalarDet (rowMinor A P N) N
  have weight := weight_fold (Γ := Γ) w P N x
  have conjugate := point_congr (scalar_det_transpose (Γ := Γ) (rowMinor A P N) N)
  exact (ordered_fiber_sum_eq (weightedAdjoint w A b N x) A b N u hb).eqTrans
    ((qmul_congr ((weighted_selected_minor w A b N u x hb).eqTrans (qmul_congr weight conjugate)) (.eqRefl D)).eqTrans
      (qmul_associative _ _ _))

/-- A supplied numerator reads the weighted squared modulus on its squared denominator. -/
theorem weighted_norm_represents (c q g E : PTm n) (e : Γ ⊢[PRAAx] le one E)
    (rep : Γ ⊢[PRAAx] represents q g E) :
    Γ ⊢[PRAAx] represents (qmul (naturalPoint c) (qmul (point q) q))
      (native (ZT.ofNat (c*normSq g))) (E*E) := by
  let k := normSq g
  let r := native (ZT.ofNat k)
  have squared := qmul_represents q (point q) g (conjugate g) E E e e
    rep (point_represents q g E e rep)
  have h : Γ ⊢[PRAAx] represents (qmul (point q) q) r (E*E) :=
    represents_congr
      (LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra.qmul_commutative q (point q))
      (native_conjugate_product g) (.eqRefl _) squared
  have p := qmul_represents _ _ _ _ _ _ (le_refl one)
    (positive_product _ _ e e) (natural_point_represents c) h
  have numEq : Γ ⊢[PRAAx] equal (scale c r) (native (ZT.ofNat (c*k))) := by
    apply equal_of_values <;>
      simp only [r, native, re_scale, im_scale, eval_re_code, eval_im_code, ZT.toZ_ofNat]
    all_goals try ipra_simps
    all_goals ring
  exact represents_congr (.eqRefl _) (equal_trans (natural_product_value c r) numEq) (one_mul _) p

/-- The Gram fiber is a nonnegative real fraction with an explicit squared denominator. -/
theorem weighted_fiber_represents (w : PTm 2) (A b N u x : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    let d := scalarDet (rowMinor A (digitRows b N u) N) N
    Γ ⊢[PRAAx] represents (orderedFiberSum (weightedAdjoint w A b N x) A b N u)
      (native (ZT.ofNat (rowProduct w (digitRows b N u) N x * normSq (rawGaussian d)))) (rawDen d * rawDen d) :=
  let d := scalarDet (rowMinor A (digitRows b N u) N) N
  represents_congr (weighted_fiber_sum_eq w A b N u x hb).eqSymm
    (equal_refl _) (.eqRefl _) (weighted_norm_represents _ d (rawGaussian d) (rawDen d) (raw_den_positive d) (raw_represents d))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowWeightedFiber
