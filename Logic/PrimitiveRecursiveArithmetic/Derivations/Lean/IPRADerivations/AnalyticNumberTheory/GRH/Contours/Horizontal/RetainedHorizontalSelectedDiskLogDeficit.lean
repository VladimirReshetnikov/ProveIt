import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskLogTable
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorDeficit

/-! The finite logarithm deficit for the literal selected horizontal roots. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskLogDeficit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalMetric (bounded qsub)
open RationalGaussianEmbedding (embed)
open RationalArgmin (rationalLE)
open GaussianPositiveRealArithmetic (sign)
open GaussianEuclideanDistanceName (fraction)
open RetainedHorizontalSelectedDiskLogTable
  (slopes commonDenominator common_denominator_two slopes_bounded affineProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def logBuffer (J R B : PTm n) (top : Bool) : PTm n :=
  CountedDiskMercatorDeficit.logBuffer (slopes J R top) (length R) (commonDenominator J R top) B

def degree (J R B : PTm n) (top : Bool) : PTm n :=
  CountedDiskMercatorDeficit.degree (length R) (commonDenominator J R top) B

def charge (J R B : PTm n) (top : Bool) : PTm n :=
  CountedDiskMercatorDeficit.charge (length R) (commonDenominator J R top) B

def deficit (J R B : PTm n) (top : Bool) : PTm n :=
  CountedDiskMercatorDeficit.deficit (slopes J R top) (length R) (commonDenominator J R top) B

theorem deficit_length (J R B : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] length (deficit J R B top) ≐ succ (degree J R B top) :=
  CountedDiskMercatorDeficit.deficit_length _ _ _ _

theorem deficit_evaluation (J R B ξ : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] evaluate (deficit J R B top) ξ ≐
      qsub (embed (charge J R B top)) (evaluate (logBuffer J R B top) ξ) :=
  CountedDiskMercatorDeficit.deficit_evaluation _ _ _ _ ξ

theorem deficit_center (J R B : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] evaluate (deficit J R B top) qzero ≐ embed (charge J R B top) :=
  CountedDiskMercatorDeficit.deficit_center _ _ _ _

theorem deficit_nonnegative (J R B ξ : PTm n) (top : Bool)
    (hξ : Γ ⊢[PRAAx] bounded ξ one one)
    (hcap : Γ ⊢[PRAAx] bounded (affineProduct J R ξ top) (pw two B) one) :
    Γ ⊢[PRAAx] sign (fstT (evaluate (deficit J R B top) ξ)) :=
  CountedDiskMercatorDeficit.deficit_nonnegative _ _ _ _ ξ
    (common_denominator_two J R top) (slopes_bounded J R top) hξ hcap

theorem charge_upper (J R B : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] rationalLE (charge J R B top) (fraction (succ B) one) :=
  CountedDiskMercatorDeficit.charge_upper _ _ _

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskLogDeficit
