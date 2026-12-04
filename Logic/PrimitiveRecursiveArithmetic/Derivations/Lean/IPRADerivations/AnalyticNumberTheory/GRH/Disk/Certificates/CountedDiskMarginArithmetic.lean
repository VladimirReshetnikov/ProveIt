import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Counting.CountedDiskBlaschkeRemainderPolynomial
import IPRADerivations.Analysis.Names.Arithmetic.GaussianBoundedInverseApartness

/-! # The exact report exponent from the counted roots and remainder -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMarginArithmetic

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianBoundedInverseApartness (weaken_denominator)
open CountedDiskRationalBlaschkeProduct (rootGuard rootProduct product_lower)
open CountedDiskBlaschkeFactorization (linearProduct)
open CountedDiskBlaschkeCount (rootRadii)
open CountedDiskBlaschkeRemainderPolynomial (remainderBuffer remainder_factorization)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The report loses one factor of two when converting root distance
to a factor margin. The positive exponent of the factor margin is
therefore the successor of the root distance exponent. -/
theorem original_exponent (R N z f g β δ : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z (num 4) (num 5))
    (hroot : Γ ⊢[PRAAx] rootGuard R N z (pw two δ))
    (hcount : Γ ⊢[PRAAx] le N (num 11*β))
    (hrem : Γ ⊢[PRAAx] lower g one (pw two (num 13*β)))
    (he : Γ ⊢[PRAAx] f ≐ qmul g (rootProduct R N z)) :
    Γ ⊢[PRAAx] lower f one (pw two (β*(num 13+num 11*succ δ))) := by
  let A := pw two (num 13*β)
  let B := pw (two*pw two δ) N
  have hP : Γ ⊢[PRAAx] le one (pw two δ) := pw_one_le Common.one_le_two _
  have hA : Γ ⊢[PRAAx] le one A := pw_one_le Common.one_le_two _
  have hB : Γ ⊢[PRAAx] le one B := pw_one_le (Common.one_le_mul _ _ Common.one_le_two hP) _
  have factor : Γ ⊢[PRAAx] lower (rootProduct R N z) one B :=
    CountedDiskRationalBlaschkeProduct.product_lower R N z (pw two δ) hz hP hroot
  have full : Γ ⊢[PRAAx] lower f one (A*B) :=
    lower_congr he.eqSymm (one_mul one) (.eqRefl _)
      (GaussianRationalLowerBounds.product_lower _ _ one A one B hA hB hrem factor)
  have powerRead : Γ ⊢[PRAAx] B ≐ pw two (succ δ*N) :=
    (congrAp2 powF (.eqRefl N) ((pw_succ two δ).eqTrans (mul_comm _ _)).eqSymm).eqTrans
      (pw_pow two (succ δ) N)
  have exponent : Γ ⊢[PRAAx] le (num 13*β+succ δ*N) (β*(num 13+num 11*succ δ)) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (Common.add_le_add (le_refl (num 13*β)) (mul_le_mul_left (succ δ) hcount))
  have read : Γ ⊢[PRAAx] A*B ≐ pw two (num 13*β+succ δ*N) :=
    (congrMul (.eqRefl A) powerRead).eqTrans (pw_add two (num 13*β) (succ δ*N)).eqSymm
  have den : Γ ⊢[PRAAx] le (A*B) (pw two (β*(num 13+num 11*succ δ))) :=
    le_congr read.eqSymm (.eqRefl _) (pw_le_pw_exp Common.one_le_two exponent)
  exact weaken_denominator f one _ _ (Common.one_le_mul _ _ hA hB) den full

/-- The same exponent applies to the actual computed polynomial from
the exact selected-factor readback and the remainder lower bound. -/
theorem original_polynomial_margin (P C R d N z β δ : PTm n)
    (hc : Γ ⊢[PRAAx] length C ≐ succ d)
    (hz : Γ ⊢[PRAAx] bounded z (num 4) (num 5))
    (hroot : Γ ⊢[PRAAx] rootRadii R N)
    (hclear : Γ ⊢[PRAAx] rootGuard R N z (pw two δ))
    (hcount : Γ ⊢[PRAAx] le N (num 11*β))
    (hrem : Γ ⊢[PRAAx] lower (evaluate (remainderBuffer C R d N) z) one (pw two (num 13*β)))
    (hsource : Γ ⊢[PRAAx] evaluate P z ≐ qmul (evaluate C z) (linearProduct R N z)) :
    Γ ⊢[PRAAx] lower (evaluate P z) one (pw two (β*(num 13+num 11*succ δ))) := by
  have unit : Γ ⊢[PRAAx] bounded z one one :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (Common.one_le_succ (num 4)) (le_refl one)
      (le_of_eq_add (d := one) (by ipra_ring)) hz
  exact original_exponent R N z _ _ β δ hz hclear hcount hrem
    (remainder_factorization C R d N _ z hc unit hroot hsource)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMarginArithmetic
