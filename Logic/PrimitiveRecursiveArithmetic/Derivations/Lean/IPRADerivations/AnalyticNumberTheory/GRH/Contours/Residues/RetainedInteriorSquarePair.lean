import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorSquareCells
import IPRADerivations.Analysis.Trigonometry.Arctangent.Cayley.FiniteTelescopes.GaussianArctangentCayleyStep

/-! # The opposite square edges give identical signed arctangent increments -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorSquarePair

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (code scale normSq oneCode eval_re_code eval_im_code)
open GaussianRootAlgebra (equal equal_of_values re_mul im_mul re_sub im_sub re_scale im_scale)
open GaussianRationalHorner (qmul qmul_canonical qmul_represents canonical_unique ofGaussian ofGaussian_canonical
  ofGaussian_represents represents_congr)
open GaussianRationalMetric (qsub qsub_canonical qsub_represents)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical qone conjugate re_conjugate im_conjugate
  scaled_conjugate_product qone_represents_scaled)
open GaussianRationalLowerBounds (lower_from_representation reciprocal_identity_of_lower)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianArctangentCayleyValues (denominator denominator_positive imaginaryCode)
open GaussianArctangentCayleyStep (increment incrementCode)
open RetainedInteriorSquareCells (offsetCode offset_norm end_span)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def positiveCode (K j : PTm n) : PTm n := code (⟨j,K⟩ : ZT n) (ZT.ofNat K)
private def negativeCode (K j : PTm n) : PTm n := code (⟨j,K⟩ : ZT n) (⟨zero,K⟩ : ZT n)

def positiveRow (K j : PTm n) : PTm n := ofGaussian (positiveCode K j) (denominator K (ad j K))
def negativeRow (K j : PTm n) : PTm n := ofGaussian (negativeCode K j) (denominator K (ad j K))

def cell (δ K i j c : PTm n) : PTm n :=
  qmul (qmul (ofGaussian δ one) c) (reciprocal (ofGaussian (offsetCode K i j) one))

private theorem reciprocal_integer (G D : PTm n) (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] normSq G ≐ D) :
    Γ ⊢[PRAAx] reciprocal (ofGaussian G one) ≐ ofGaussian (conjugate G) D := by
  let z := ofGaussian G one
  let c := ofGaussian (conjugate G) D
  have hc := ofGaussian_canonical (conjugate G) D hD
  have hz := ofGaussian_represents (Γ := Γ) G one (le_refl one)
  have hnorm : Γ ⊢[PRAAx] le one (normSq G) := le_congr (.eqRefl _) h.eqSymm hD
  have lo := lower_from_representation z G one one one (le_refl one) (le_refl one) hz
    (le_congr (by ipra_ring) (by ipra_ring) hnorm)
  have inv := reciprocal_identity_of_lower z one one (le_refl one) (le_refl one) lo
  have mul := qmul_represents z c G (conjugate G) one D (le_refl one) hD hz
    (ofGaussian_represents (conjugate G) D hD)
  have e : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.mul G (conjugate G)) (scale D oneCode) := by
    apply equal_of_values
    · rw [re_mul,re_conjugate,im_conjugate,re_scale,GaussianRootAlgebra.re_one]
      have hg := natEq h
      rw [ComplexLogarithmRemainder.normSq_eval] at hg
      linear_combination hg
    · rw [im_mul,re_conjugate,im_conjugate,im_scale,GaussianRootAlgebra.im_one]
      ring
  have inv' := canonical_unique _ _ _ D (qmul_canonical _ _) GaussianRationalSyntheticDivision.qone_canonical hD
    (represents_congr (.eqRefl _) e (one_mul D) mul) (qone_represents_scaled D)
  let r := reciprocal z
  have first : Γ ⊢[PRAAx] qmul r (qmul z c) ≐ c :=
    (qmul_associative r z c).eqSymm.eqTrans
      ((qmul_congr ((qmul_commutative r z).eqTrans inv) (.eqRefl _)).eqTrans
        ((qmul_commutative qone c).eqTrans (qmul_one_right c hc)))
  exact ((qmul_congr (.eqRefl r) inv').eqTrans (qmul_one_right _ (reciprocal_canonical _))).eqSymm.eqTrans first

private theorem oriented_inverse (G δ C D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] normSq G ≐ D)
    (he : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.mul δ (conjugate G)) C) :
    Γ ⊢[PRAAx] qmul (ofGaussian δ one) (reciprocal (ofGaussian G one)) ≐ ofGaussian C D := by
  have e := qmul_congr (Γ := Γ) (.eqRefl (ofGaussian δ one)) (reciprocal_integer G D hD h)
  have p := qmul_represents (ofGaussian δ one) (ofGaussian (conjugate G) D) δ (conjugate G) one D
    (le_refl one) hD (ofGaussian_represents _ _ (le_refl one)) (ofGaussian_represents _ _ hD)
  exact e.eqTrans (canonical_unique _ _ _ D (qmul_canonical _ _) (ofGaussian_canonical _ _ hD) hD
    (represents_congr (.eqRefl _) he (one_mul D) p) (ofGaussian_represents _ _ hD))

private theorem horizontal_norm (K j b : PTm n) (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ two*K)) :
    Γ ⊢[PRAAx] normSq (offsetCode K j b) ≐ denominator K (ad j K) := by
  have e := end_span K b hb
  exact (offset_norm K j b).eqTrans
    ((congrAdd (.eqRefl _) (congrMul e e)).eqTrans (add_comm _ _))

private theorem vertical_norm (K j b : PTm n) (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ two*K)) :
    Γ ⊢[PRAAx] normSq (offsetCode K b j) ≐ denominator K (ad j K) := by
  have e := end_span K b hb
  exact (offset_norm K b j).eqTrans (congrAdd (congrMul e e) (.eqRefl _))

private theorem cell_normalize (δ K i j c w : PTm n)
    (h : Γ ⊢[PRAAx] qmul (ofGaussian δ one) (reciprocal (ofGaussian (offsetCode K i j) one)) ≐ w) :
    Γ ⊢[PRAAx] cell δ K i j c ≐ qmul c w :=
  (qmul_congr (qmul_commutative (ofGaussian δ one) c) (.eqRefl _)).eqTrans
    ((qmul_associative c _ _).eqTrans (qmul_congr (.eqRefl c) h))

theorem bottom_cell (K j c : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] cell oneCode K j zero c ≐ qmul c (positiveRow K j) := by
  apply cell_normalize
  apply oriented_inverse _ _ _ _ (denominator_positive _ _ hK)
    (horizontal_norm K j zero (.orI₁ (.eqRefl _)))
  apply equal_of_values <;>
    simp only [re_mul,im_mul,GaussianRootAlgebra.re_one,GaussianRootAlgebra.im_one,re_conjugate,im_conjugate] <;>
    simp only [offsetCode,positiveCode,eval_re_code,eval_im_code] <;>
    simp only [ZT.toZ,ZT.ofNat] <;> (try ipra_simps; ring)

theorem top_cell (K j c : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] cell oneCode K j (two*K) c ≐ qmul c (negativeRow K j) := by
  apply cell_normalize
  apply oriented_inverse _ _ _ _ (denominator_positive _ _ hK)
    (horizontal_norm K j (two*K) (.orI₂ (.eqRefl _)))
  apply equal_of_values <;>
    simp only [re_mul,im_mul,GaussianRootAlgebra.re_one,GaussianRootAlgebra.im_one,re_conjugate,im_conjugate] <;>
    simp only [offsetCode,negativeCode,eval_re_code,eval_im_code] <;>
    simp only [ZT.toZ,ZT.ofNat] <;> (try ipra_simps; ring)

theorem right_cell (K j c : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] cell imaginaryCode K (two*K) j c ≐ qmul c (positiveRow K j) := by
  apply cell_normalize
  apply oriented_inverse _ _ _ _ (denominator_positive _ _ hK)
    (vertical_norm K j (two*K) (.orI₂ (.eqRefl _)))
  apply equal_of_values <;>
    simp only [re_mul,im_mul,re_conjugate,im_conjugate] <;>
    simp only [offsetCode,positiveCode,imaginaryCode,eval_re_code,eval_im_code] <;>
    simp only [ZT.toZ,ZT.ofNat] <;> (try ipra_simps; ring)

theorem left_cell (K j c : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] cell imaginaryCode K zero j c ≐ qmul c (negativeRow K j) := by
  apply cell_normalize
  apply oriented_inverse _ _ _ _ (denominator_positive _ _ hK)
    (vertical_norm K j zero (.orI₁ (.eqRefl _)))
  apply equal_of_values <;>
    simp only [re_mul,im_mul,re_conjugate,im_conjugate] <;>
    simp only [offsetCode,negativeCode,imaginaryCode,eval_re_code,eval_im_code] <;>
    simp only [ZT.toZ,ZT.ofNat] <;> (try ipra_simps; ring)

/-- The original positive and negative side cells differ by the native
arctangent increment at the absolute ordinate. -/
theorem row_difference (K j c : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] qsub (qmul c (positiveRow K j)) (qmul c (negativeRow K j)) ≐
      qmul c (increment K (ad j K)) := by
  let d := denominator K (ad j K)
  let G := incrementCode K
  have hd := denominator_positive K (ad j K) hK
  have p := qsub_represents (positiveRow K j) (negativeRow K j) (positiveCode K j) (negativeCode K j)
    d hd (ofGaussian_represents _ _ hd) (ofGaussian_represents _ _ hd)
  have e : Γ ⊢[PRAAx] equal (GaussianRootAlgebra.sub (positiveCode K j) (negativeCode K j)) G := by
    apply equal_of_values <;>
      simp only [re_sub,im_sub,positiveCode,negativeCode,G,incrementCode,eval_re_code,eval_im_code] <;>
      simp only [ZT.toZ,ZT.ofNat] <;> (try ipra_simps; ring)
  exact (multiplication_difference c _ _).eqTrans (qmul_congr (.eqRefl c)
    (canonical_unique _ _ G d (qsub_canonical _ _) (ofGaussian_canonical _ _ hd) hd
      (represents_congr (.eqRefl _) e (.eqRefl _) p) (ofGaussian_represents _ _ hd)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorSquarePair
