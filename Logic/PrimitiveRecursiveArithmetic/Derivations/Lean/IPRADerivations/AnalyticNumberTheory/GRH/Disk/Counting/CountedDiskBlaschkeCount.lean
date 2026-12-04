import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskRationalBlaschkeProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskRationalBlaschkeBoundary
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskRootCountArithmetic
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteUpperProduct

/-! # The count from the center of the finite Blaschke factorization -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskBlaschkeCount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CountedDiskRationalBlaschkeProduct (factorBody rootProduct factor_at)
open CountedDiskRationalBlaschkeBoundary (factor_center factor_boundary)
open GaussianRationalHorner (canonical qmul qzero)
open GaussianRationalMetric
  (bounded qnormSq squaredTolerance comparison_to_cleared squared_tolerance_represents)
open GaussianRationalLowerBounds (lower lower_congr cancel_bounded_product)
open GaussianRationalFiniteUpperProduct (factorsBounded uniform_product_bound)
open GaussianRationalFiniteLowerProduct (factorsLower uniform_product_lower)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left bounded_negative)
open GaussianEuclideanDistanceName (fraction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rootRadii (R N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    canonical (entry (Syn.shift R) (var 0)) ⋏ bounded (entry (Syn.shift R) (var 0)) (num 14) (num 15))

ipra_subst rootRadii [subst_entry, LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift', Syn.up_zero]

private theorem center_bound (R N : PTm n) (h : Γ ⊢[PRAAx] rootRadii R N) :
    Γ ⊢[PRAAx] bounded (rootProduct R N qzero) (pw (num 14) N) (pw (num 15) N) := by
  have each : Γ ⊢[PRAAx] factorsBounded factorBody N (pairT R qzero) (num 14) (num 15) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let a := entry (Syn.shift R) (var 0)
    have hroot : Δ ⊢[PRAAx] canonical a ⋏ bounded a (num 14) (num 15) := h.allOpen.wk.impE Prf.hyp0
    have eq := (factor_at (Γ := Δ) (Syn.shift R) qzero (var 0)).eqTrans (factor_center a hroot.andE₂)
    have cap := bounded_negative a (num 14) (num 15) (Common.one_le_succ (num 14)) hroot.andE₂
    change Δ ⊢[PRAAx] bounded (inst2 factorBody (var 0) (Syn.shift (pairT R qzero)))
      (Syn.shift (num 14)) (Syn.shift (num 15))
    simp only [Syn.shift, subst_pairT, GaussianRationalHorner.subst_qzero, PTm.subst_num]
    exact bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) cap
  exact uniform_product_bound _ _ _ _ _ (Common.one_le_succ (num 14)) each

/-- An exact normalized circular sample of the original factor fold
has a unit lower bound, with every occurrence included. -/
theorem boundary_lower (R N z : PTm n) (hz : Γ ⊢[PRAAx] canonical z)
    (hs : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) (h : Γ ⊢[PRAAx] rootRadii R N) :
    Γ ⊢[PRAAx] lower (rootProduct R N z) one one := by
  have each : Γ ⊢[PRAAx] factorsLower factorBody N (pairT R z) one := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let a := entry (Syn.shift R) (var 0)
    have hroot : Δ ⊢[PRAAx] canonical a ⋏ bounded a (num 14) (num 15) := h.allOpen.wk.impE Prf.hyp0
    have hc : Δ ⊢[PRAAx] canonical (Syn.shift z) := by
      simpa only [Fm.shift, Syn.shift, GaussianRationalHorner.subst_canonical] using hz.shift.wk
    have he : Δ ⊢[PRAAx] qnormSq (Syn.shift z) ≐ fraction one one := by
      simpa only [Fm.shift, Syn.shift, Fm.subst_eq, GaussianRationalMetric.subst_qnormSq,
        GaussianEuclideanDistanceName.subst_fraction, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hs.shift.wk
    have exactNorm := factor_boundary a (Syn.shift z) hroot.andE₁ hc hroot.andE₂ he
    have h1 : Δ ⊢[PRAAx] lower (CountedDiskRationalBlaschke.factor a (Syn.shift z)) one one :=
      RationalArgmin.rationalLE_congr
        (RationalNonnegativePowers.fraction_congr (one_mul one) (one_mul one)).eqSymm exactNorm.eqSymm
        (RationalArgmin.reflexive (fraction one one))
    change Δ ⊢[PRAAx] lower (inst2 factorBody (var 0) (Syn.shift (pairT R z))) one (Syn.shift one)
    simp only [Syn.shift, subst_pairT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact lower_congr (factor_at (Γ := Δ) (Syn.shift R) (Syn.shift z) (var 0)).eqSymm (.eqRefl _) (.eqRefl _) h1
  exact lower_congr (.eqRefl _) (.eqRefl _) (pw_base_one N)
    (uniform_product_lower _ _ _ _ (le_refl one) each)

/-- On the chart center the selected Blaschke factors each have norm at
most one, so the reflected remainder retains the original center lower bound. -/
theorem remainder_center_lower (R N f g D : PTm n)
    (hroot : Γ ⊢[PRAAx] rootRadii R N)
    (he : Γ ⊢[PRAAx] f ≐ qmul g (rootProduct R N qzero))
    (hf : Γ ⊢[PRAAx] lower f one D) : Γ ⊢[PRAAx] lower g one D := by
  let r := rootProduct R N qzero
  let E := GaussianRationalL1.rawDen g
  let W := qnormSq g
  have hE : Γ ⊢[PRAAx] le one E := GaussianRationalL1.raw_den_positive g
  have hD : Γ ⊢[PRAAx] le one (pw (num 15) N) := pw_one_le (Common.one_le_succ (num 14)) N
  have cap : Γ ⊢[PRAAx] bounded r one one :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hD (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm
        (pw_le_pw N (le_succ_self (num 14)))) (center_bound R N hroot)
  have atOne : Γ ⊢[PRAAx] RationalArgmin.rationalLE (qnormSq r) (fraction one one) :=
    RationalArgmin.rationalLE_congr (.eqRefl _)
      (RationalNonnegativePowers.fraction_congr (one_mul one) (one_mul one)) cap
  have positive : Γ ⊢[PRAAx] GaussianPositiveRealArithmetic.sign W :=
    GaussianRationalL1.nonnegative_of_representation W _ (E*E)
      (GaussianRationalHorner.positive_product _ _ hE hE)
      (GaussianRationalMetric.qnormSq_represents _ _ E hE (GaussianRationalL1.raw_represents g))
  have hnorm : Γ ⊢[PRAAx] qnormSq f ≐ RationalArithmetic.multiply W (qnormSq r) := by
    have eq : Γ ⊢[PRAAx] qnormSq f ≐ qnormSq (qmul g r) := by
      ipra_congr (qnormSq (var 0) : PTm 1) with [he]
    exact eq.eqTrans (GaussianRationalProductWitness.norm_multiply g r)
  have leNorm : Γ ⊢[PRAAx] RationalArgmin.rationalLE (qnormSq f) (qnormSq g) :=
    RationalArgmin.rationalLE_congr hnorm.eqSymm
      (RationalSumConstants.multiply_one_right W (GaussianRationalMetric.qnormSq_canonical g))
      (RationalArithmetic.multiply_monotone W _ _ positive atOne)
  exact RationalArgmin.transitive hf leNorm

/-- A bound on the original value at a normalized circular sample
is also a bound on the factorized remainder there. -/
theorem remainder_boundary_bound (R N z f g M : PTm n)
    (hz : Γ ⊢[PRAAx] canonical z) (hs : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one)
    (hroot : Γ ⊢[PRAAx] rootRadii R N)
    (hg : Γ ⊢[PRAAx] canonical g)
    (he : Γ ⊢[PRAAx] f ≐ qmul g (rootProduct R N z)) (hb : Γ ⊢[PRAAx] bounded f M one) :
    Γ ⊢[PRAAx] bounded g M one :=
  bound_congr (.eqRefl _) (Common.mul_one_right M) (.eqRefl _)
    (cancel_bounded_product _ _ M one one hg (le_refl one) (le_refl one)
      (boundary_lower R N z hz hs hroot) (bound_congr he (.eqRefl _) (.eqRefl _) hb))

private theorem lower_upper_compare (x A B K : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hK : Γ ⊢[PRAAx] le one K)
    (hlo : Γ ⊢[PRAAx] lower x one K) (hhi : Γ ⊢[PRAAx] bounded x A B) :
    Γ ⊢[PRAAx] le B (K*A) := by
  have clear := comparison_to_cleared _ _ _ _ _ _
    (squared_tolerance_represents one K hK) (squared_tolerance_represents A B hB)
    (RationalArgmin.transitive hlo hhi)
  have sq : Γ ⊢[PRAAx] le (B*B) ((K*A)*(K*A)) :=
    le_congr (by ipra_ring) (by ipra_ring) clear
  exact AnalyticNumberTheory.PowerCleared.pw_le_cancel (k := one)
    (le_congr (Common.pw_two B).eqSymm (Common.pw_two (K*A)).eqSymm sq)

/-- The center values of the exact factorization imply the original
Jensen budget with the report's constant eleven. -/
theorem count_of_center (R N f g M β : PTm n)
    (hroot : Γ ⊢[PRAAx] rootRadii R N)
    (he : Γ ⊢[PRAAx] f ≐ qmul g (rootProduct R N qzero))
    (hf : Γ ⊢[PRAAx] lower f one two) (hg : Γ ⊢[PRAAx] bounded g M one)
    (hM : Γ ⊢[PRAAx] le (two*M) (pw two β)) :
    Γ ⊢[PRAAx] le N (num 11*β) := by
  let B := pw (num 15) N
  let A := pw (num 14) N
  have hb : Γ ⊢[PRAAx] le one B := pw_one_le (Common.one_le_succ (num 14)) N
  have cap : Γ ⊢[PRAAx] bounded f (M*A) B :=
    bound_congr he.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_product_one_left hb hg (center_bound R N hroot))
  have center := lower_upper_compare f (M*A) B two hb Common.one_le_two hf cap
  exact CountedDiskRootCountArithmetic.count_of_cleared_center N β
    (le_trans (le_congr (.eqRefl _) (by ipra_ring) center) (mul_le_mul_right A hM))

/-- The original count also follows from a one-sixteenth center
margin, using the reserve in the eleven-root arithmetic. -/
theorem count_of_center_with_reserve (R N f g M β : PTm n)
    (hroot : Γ ⊢[PRAAx] rootRadii R N)
    (he : Γ ⊢[PRAAx] f ≐ qmul g (rootProduct R N qzero))
    (hf : Γ ⊢[PRAAx] lower f one (num 16)) (hg : Γ ⊢[PRAAx] bounded g M one)
    (hM : Γ ⊢[PRAAx] le (two*M) (pw two β)) (hβ : Γ ⊢[PRAAx] le (num 36) β) :
    Γ ⊢[PRAAx] le N (num 11*β) := by
  let B := pw (num 15) N
  let A := pw (num 14) N
  have hb : Γ ⊢[PRAAx] le one B := pw_one_le (Common.one_le_succ (num 14)) N
  have cap : Γ ⊢[PRAAx] bounded f (M*A) B :=
    bound_congr he.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_product_one_left hb hg (center_bound R N hroot))
  have center := lower_upper_compare f (M*A) B (num 16) hb (Common.one_le_succ (num 15)) hf cap
  have reserve : Γ ⊢[PRAAx] le (num 16*(M*A)) (num 8*(pw two β*A)) :=
    le_congr (by ipra_ring) (.eqRefl _)
      (mul_le_mul_left (num 8) (mul_le_mul_right A hM))
  exact CountedDiskRootCountArithmetic.count_of_cleared_center_with_reserve N β hβ
    (le_trans center reserve)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskBlaschkeCount
