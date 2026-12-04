import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CoprimeModulus
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonHead

/-! The literal coprimality weights of the principal Dirichlet prefix are multiplicative. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUnitArithmetic

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelPrimeFactor (rowClock)
open ComplexQuarticVariation (weightedPhase)
open GaussianCoefficientNameBounds (bounded_radius_mono_one unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radius_congr radius_multiply)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open RawCharacterNamedBaseProduct (raw_product)
open GaussianRationalHorner (qmul)
open PrincipalTaylorCommonHead (unitSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_sample_multiplicative (q a b : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] qmul (unitSample q a) (unitSample q b) ≐ unitSample q (a*b) :=
  (radius_multiply (eqb (gcd a q) one) one (eqb (gcd b q) one) one (le_refl one) (le_refl one)).eqTrans
    (radius_congr (CoprimeModulus.cop_mul_bit (Common.pos_of_one_le hq)).eqSymm (one_mul one))

/-- The coefficient in the original raw principal prefix before its pole correction. -/
def unitDirichletRow (q K p d a b tpos tneg den : PTm n) : PTm n :=
  qmul (unitSample q d) (weightedPhase K p a b tpos tneg den d)

ipra_subst unitDirichletRow [PrincipalTaylorCommonHead.subst_unitSample,ComplexQuarticVariation.subst_weightedPhase]

/-- Multiplying the two literal principal rows costs only the common weighted phase error. -/
theorem unit_dirichlet_row_product (q K p d M a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one d) (hM : Γ ⊢[PRAAx] le one M)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (rowClock p d M a b tpos tneg den) K) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (unitDirichletRow q K p d a b tpos tneg den) (unitDirichletRow q K p M a b tpos tneg den))
      (unitDirichletRow q K p (d*M) a b tpos tneg den) (num 316) (unit p) := by
  let U := unitSample q (d*M)
  let W (x : PTm n) := weightedPhase K p a b tpos tneg den x
  have hU : Γ ⊢[PRAAx] bounded U one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  have product := (qmul_shuffle (unitSample q d) (W d) (unitSample q M) (W M)).eqTrans
    (qmul_congr (unit_sample_multiplicative q d M hq) (.eqRefl _))
  have hp := unit_positive (Γ := Γ) p
  have near := distance_symmetric _ _ _ _ hp (raw_product p K d M a b tpos tneg den hd hM hb hden hK)
  exact distance_congr product.eqSymm (.eqRefl _) (one_mul _) (.eqRefl _)
    (distance_mul_left_one hp hU near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightUnitArithmetic
