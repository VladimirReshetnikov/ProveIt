import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskRemainderNormMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPrescribedBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScaleTerms

/-! # The original principal report pays the counted remainder exponent -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalNormBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binary_length_correct)
open OneSidedReportScaleTerms (reportHT reportJT)
open PrincipalTaylorPrescribedBudget (majorantBits)
open CountedGridResolutionTerm (majorantT)
open CountedDiskAffineNormMargin (normExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem report_height_reserve (q y : PTm n) (hy : Γ ⊢[PRAAx] le (num 100) y) :
    Γ ⊢[PRAAx] le (unit (num 46)) (reportJT q y) := by
  let H := reportHT y
  let a : PTm n := pw (num 10) (num 6)
  let b := pw (q+num 20) two
  let c := pw (y+H+one) (num 3)
  have aLower : Γ ⊢[PRAAx] le (unit (num 19)) a :=
    le_congr (pw_numeral 2 19).eqSymm (pw_numeral 10 6).eqSymm
      (le_of_eq_add (d := num 475712) (by ipra_ring))
  have bLower : Γ ⊢[PRAAx] le (unit (num 8)) b :=
    le_trans (le_congr (pw_numeral 2 8).eqSymm (pw_numeral 20 2).eqSymm
      (le_of_eq_add (d := num 144) (by ipra_ring))) (pw_le_pw two (le_add_left _ _))
  have cLower : Γ ⊢[PRAAx] le (unit (num 19)) c :=
    le_trans (le_congr (pw_numeral 2 19).eqSymm (pw_numeral 100 3).eqSymm
      (le_of_eq_add (d := num 475712) (by ipra_ring)))
      (pw_le_pw (num 3) (le_trans hy (le_trans (le_add_right y H) (le_add_right (y+H) one))))
  have exponent : Γ ⊢[PRAAx] unit (num 46) ≐ unit (num 19)*unit (num 8)*unit (num 19) :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] num 46 ≐ (num 19+num 8)+num 19) (.eqRefl two)).eqTrans
      ((pw_add two (num 19+num 8) (num 19)).eqTrans
        (congrMul (pw_add two (num 19) (num 8)) (.eqRefl _)))
  exact le_trans (le_congr exponent.eqSymm (.eqRefl _) (le_mul_mono (le_mul_mono aLower bLower) cLower))
    (le_add_left (a*b*c) (H+num 10))

/-- Above the original cutoff 100, the actual binary report magnitude has at least 102 bits
of exponent reserve at positive modulus. -/
theorem majorant_reserve (q y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hy : Γ ⊢[PRAAx] le (num 100) y) : Γ ⊢[PRAAx] le (num 102) (majorantBits q (reportJT q y)) := by
  let J := reportJT q y
  let H := J+num 8
  let V := H+num 8
  let M := two*majorantT q H
  have hV : Γ ⊢[PRAAx] le (unit (num 46)) V :=
    le_trans (report_height_reserve q y hy) (le_trans (le_add_right J (num 8)) (le_add_right H (num 8)))
  have hq' : Γ ⊢[PRAAx] le two (succ q) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left one hq)
  have eq : Γ ⊢[PRAAx] num 512*two ≐ num 1024 := by ipra_ring
  have mag : Γ ⊢[PRAAx] le (unit (num 10)) (num 512*succ q) :=
    le_congr (eq.eqTrans (pw_numeral 2 10).eqSymm) (.eqRefl _) (mul_le_mul_left (num 512) hq')
  have exp : Γ ⊢[PRAAx] unit (num 102) ≐ unit (num 10)*pw (unit (num 46)) two :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] num 102 ≐ num 10+num 46*two) (.eqRefl two)).eqTrans
      ((pw_add two (num 10) (num 46*two)).eqTrans (congrMul (.eqRefl _) (pw_pow two (num 46) two).eqSymm))
  have prod : Γ ⊢[PRAAx] le (unit (num 102)) M :=
    le_congr exp.eqSymm (by unfold M majorantT V; ipra_ring) (le_mul_mono mag (pw_le_pw two hV))
  exact Geometry.HypercubeSplit.exp_le_of_pw_le (le_trans prod (binary_length_correct M).andE₁)

/-- The center lower bound and a factor of sixteen for the inward circle fit
the same report exponent. -/
theorem scaled_circle_budget (M β : PTm n) (hM : Γ ⊢[PRAAx] le (two*M) (unit β)) :
    Γ ⊢[PRAAx] le ((num 16*M)*unit (num 4)) (unit (β+num 7)) := by
  have raw := mul_le_mul_left (num 128) hM
  have left : Γ ⊢[PRAAx] num 128*(two*M) ≐ (num 16*M)*unit (num 4) :=
    (by ipra_ring : Γ ⊢[PRAAx] num 128*(two*M) ≐ (num 16*M)*num 16).eqTrans
      (congrMul (.eqRefl _) (pw_numeral 2 4).eqSymm)
  have right : Γ ⊢[PRAAx] num 128*unit β ≐ unit (β+num 7) :=
    ((congrMul (pw_numeral 2 7).eqSymm (.eqRefl _)).eqTrans (pw_add two (num 7) β).eqSymm).eqTrans
      (congrAp2 powF (add_comm (num 7) β) (.eqRefl _))
  exact le_congr left right raw

/-- The resulting remainder threshold is at least the original 2^(-13β) allowance. -/
theorem report_exponent (β : PTm n) (hβ : Γ ⊢[PRAAx] le (num 89) β) :
    Γ ⊢[PRAAx] le (num 4+normExponent (β+num 7)) (num 13*β) :=
  le_congr (by unfold normExponent; ipra_ring) (by ipra_ring)
    (add_le_add_left (num 12*β) hβ)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalNormBudget
