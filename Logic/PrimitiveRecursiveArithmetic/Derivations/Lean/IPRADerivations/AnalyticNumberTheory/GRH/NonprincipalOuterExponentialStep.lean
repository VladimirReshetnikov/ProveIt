import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalScaledHarmonicExponential
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialRealPartMajorant

/-!
# The fractional outer radius at each actual harmonic step

For a positive integer (r), the finite exponential at
((a+127/128)/(r+1)) is bounded by
(((r+1)/r)^a (128(r+1))/(128r+1)). At the report anchor, (a)
is one less than the anchor. The denominator (128r+1) keeps the
strict gain over the corresponding integral-anchor factor.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterExponentialStep

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveExponentialProduct (positive_scalar_sum scalar_sum_submultiplicative)
open GaussianPositiveRealArithmetic (positive positive_congr positive_embed positive_multiply positive_natural sign)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalMetric (bounded bounded_of_same_denominator)
open GaussianRationalNaturalScale (natScale natScale_as_product)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalCubeMidpoint (fraction fraction_negative_zero fraction_represents)
open RationalGaussianEmbedding (embed embed_add embed_canonical embed_congr embed_from_representation
  embed_multiply native)
open RationalArithmetic (add multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact reciprocal term in the factorial-cleared harmonic step. -/
def harmonicIncrement (r : PTm n) : PTm n := embed (fraction one (succ r))

/-- The factor (a+127/128). Put (a=operatorname{pred}(	ext{anchor}))
for the report's outer radius. -/
def outerScale (a : PTm n) : PTm n := embed (fraction (num 128*a+num 127) (num 128))

private def fractionalIncrement (r : PTm n) : PTm n :=
  embed (fraction (num 127) (num 128*succ r))

private theorem fraction_sign (A B : PTm n) : Γ ⊢[PRAAx] sign (fraction A B) :=
  le_congr (fraction_negative_zero A B).eqSymm (.eqRefl _) (zero_le _)

private theorem fraction_bound (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] bounded (embed (fraction A B)) A B := by
  have rep := embed_from_representation _ _ _ (fraction_represents A B hB)
  have norm : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq (native (ZT.ofNat A)) ≐ A*A := by
    apply deriveNat
    simp only [native,ComplexLogarithmRemainder.normSq_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  exact bounded_of_same_denominator hB rep (le_congr norm.eqSymm (.eqRefl _) (le_refl _))

private theorem finite_scalar_order (z A B j : PTm n) (hz : Γ ⊢[PRAAx] positive z)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] bounded (scalarSum z j) A B) :
    Γ ⊢[PRAAx] rationalLE (fstT (scalarSum z j)) (fraction A B) :=
  (GaussianPositiveAxisBound.bounded_iff_scalar_le _ _ _
    (GaussianRationalFiniteSum.sum_canonical scalarBody (succ j) z)
    (positive_scalar_sum z j hz) hB).iffMp h

private theorem scalar_congr {u v : PTm n} (j : PTm n) (h : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] fstT (scalarSum u j) ≐ fstT (scalarSum v j) :=
  congrFst (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl (succ j)) h)

private theorem num128_pos : Γ ⊢[PRAAx] le one (num 128 : PTm n) := Common.one_le_succ (num 127)

private theorem add_fractions_at_increment (a r : PTm n) : Γ ⊢[PRAAx]
    add (fraction a (succ r)) (fraction (num 127) (num 128*succ r)) ≐
      fraction (num 128*a+num 127) (num 128*succ r) := by
  let R := succ r
  let D := num 128*R
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_succ _
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ num128_pos hR
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.add_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ hD)
    (RationalRepresentations.represents_add _ _ _ _ _ _
      (fraction_represents a R hR) (fraction_represents (num 127) D hD))
    (fraction_represents _ _ hD) (positive_product _ _ hR hD) hD
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_add,ZT.toZ_ofNat,D]
  ipra_simps
  ring

theorem scaled_increment_exact (a r : PTm n) : Γ ⊢[PRAAx]
    qmul (outerScale a) (harmonicIncrement r) ≐ qadd (natScale a (harmonicIncrement r)) (fractionalIncrement r) := by
  let R := succ r
  let N := num 128*a+num 127
  let D := num 128*R
  let u := harmonicIncrement r
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_succ _
  have whole : Γ ⊢[PRAAx] qmul (outerScale a) u ≐ embed (fraction N D) :=
    (embed_multiply (fraction N (num 128)) (fraction one R)).eqSymm.eqTrans
      (embed_congr ((RationalNonnegativePowers.fraction_multiply _ _ _ _ num128_pos hR).eqTrans
        (RationalNonnegativePowers.fraction_congr (Common.mul_one_right N) (.eqRefl D))))
  have first : Γ ⊢[PRAAx] natScale a u ≐ embed (fraction a R) :=
    (natScale_as_product a u).eqTrans
      ((qmul_congr (GaussianExponentialRealPartMajorant.embed_natural a).eqSymm (.eqRefl u)).eqTrans
        ((embed_multiply (fraction a one) (fraction one R)).eqSymm.eqTrans
          (embed_congr (RationalNonnegativePowers.nat_mul_fraction hR (Common.mul_one_right a)))))
  have sum := (qadd_congr first (.eqRefl (fractionalIncrement r))).eqTrans
    ((embed_add (fraction a R) (fraction (num 127) D)).eqSymm.eqTrans
      (embed_congr (add_fractions_at_increment a r)))
  exact whole.eqTrans sum.eqSymm

/-- The fractional harmonic increment retains the strict denominator
`128r+1` when bounded by its finite geometric majorant. -/
theorem fractional_increment_order (r j : PTm n) :
    Γ ⊢[PRAAx] rationalLE (fstT (scalarSum (fractionalIncrement r) j))
      (fraction (num 128*succ r) (num 128*r+one)) := by
  let D := num 128*succ r
  let B := num 128*r+one
  let z := fractionalIncrement r
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ num128_pos (Common.one_le_succ r)
  have hB : Γ ⊢[PRAAx] le one B := le_add_left one _
  have e : Γ ⊢[PRAAx] num 127+B ≐ D := by dsimp only [B,D]; ipra_ring
  have hz := bound_congr (.eqRefl _) (.eqRefl _) e.eqSymm (fraction_bound (num 127) D hD)
  have h := NonprincipalReciprocalExponentialBound.geometric_scalar_sum_bounded z (num 127) B j hB hz
  exact finite_scalar_order z D B j (positive_embed _ (fraction_sign _ _)) hB
    (bound_congr (.eqRefl _) e (.eqRefl _) h)

/-- At each exact harmonic step the outer-scaled finite exponential is
bounded by its integral factor times the strict fractional factor. -/
theorem scaled_increment_order (a r j : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] rationalLE
      (fstT (scalarSum (qmul (outerScale a) (harmonicIncrement r)) j))
      (fraction (pw (succ r) a*(num 128*succ r)) (pw r a*(num 128*r+one))) := by
  let u := harmonicIncrement r
  let v := fractionalIncrement r
  have hu : Γ ⊢[PRAAx] positive u := positive_embed _ (fraction_sign _ _)
  have hv : Γ ⊢[PRAAx] positive v := positive_embed _ (fraction_sign _ _)
  have hu' : Γ ⊢[PRAAx] positive (natScale a u) :=
    positive_congr (natScale_as_product a u).eqSymm (positive_multiply _ _ (positive_natural a) hu)
  have h₁ := finite_scalar_order u (succ r) r j hu hr
    (NonprincipalReciprocalExponentialBound.reciprocal_scalar_sum_bounded u r j hr
      (fraction_bound one (succ r) (Common.one_le_succ r)))
  have h₂ := NonprincipalScaledHarmonicExponential.scaled_scalar_sum_order u (succ r) r j a hu
    (embed_canonical _) hr h₁
  have first := rationalLE_congr (scalar_congr j (scaled_increment_exact a r)).eqSymm (.eqRefl _)
    (scalar_sum_submultiplicative (natScale a u) v j hu' hv)
  have second := RationalAlgebra.multiply_monotone₂ _ _ _ _ (positive_scalar_sum v j hv).andE₂
    (fraction_sign (pw (succ r) a) (pw r a)) h₂ (fractional_increment_order r j)
  have budget := RationalNonnegativePowers.fraction_multiply (pw (succ r) a) (pw r a) (num 128*succ r)
    (num 128*r+one) (GaussianFactorBudget.power_positive r a hr) (le_add_left one _)
  exact transitive first (rationalLE_congr (.eqRefl _) budget second)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterExponentialStep
