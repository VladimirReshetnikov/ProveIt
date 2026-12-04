import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds

/-! Simultaneously choose a real refinement and a principal Euler cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 375000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightFiniteEulerScale

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Choose the multiplier before obtaining any later source report. -/
def refinementMultiplier (S b : PTm n) : PTm n :=
  unit (num 4*(b+binaryLength S+num 7))

/-- On the refined contour mesh T, use X=T² and hyperbola cutoff T.
The binary length of X and its square fit an arbitrary dyadic reserve. -/
theorem refined_cutoff_fits (S b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    let m := refinementMultiplier S b
    let T := S*m
    let X := T*T
    let B := binaryLength X
    Γ ⊢[PRAAx] le one m ⋏ le one T ⋏ le B T ⋏ le ((succ B*succ B)*unit b) T := by
  intro m T X B
  let k := b+binaryLength S+num 7
  let W := unit k
  let C := succ B
  have hm : Γ ⊢[PRAAx] le one m := unit_positive (num 4*k)
  have hT := positive_product S m hS hm
  have hk : Γ ⊢[PRAAx] le one k := le_trans (Common.one_le_succ (num 6)) (le_add_left _ _)
  have bits : Γ ⊢[PRAAx] le (binaryLength S) k := le_trans (le_add_left _ _) (le_add_right _ _)
  have hSW : Γ ⊢[PRAAx] le S W := le_trans (binary_length_correct S).andE₁ (pw_le_pw_exp Common.one_le_two bits)
  have meshTop : Γ ⊢[PRAAx] W*m ≐ unit (num 5*k) :=
    (pw_add two k (num 4*k)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two))
  have hTop : Γ ⊢[PRAAx] le T (unit (num 5*k)) :=
    le_congr (.eqRefl _) meshTop (mul_le_mul_right m hSW)
  have squareTop : Γ ⊢[PRAAx] unit (num 5*k)*unit (num 5*k) ≐ unit (num 10*k) :=
    (pw_add two (num 5*k) (num 5*k)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two))
  have cap : Γ ⊢[PRAAx] le X (unit (num 10*k)) :=
    le_congr (.eqRefl _) squareTop (Common.mul_le_mul hTop hTop)
  have hB : Γ ⊢[PRAAx] le B (num 10*k) :=
    .orE (lt_or_le (num 10*k) B) (.botE _ (.impE (binary_length_minimal X _ Prf.hyp0) cap.wk)) Prf.hyp0
  have hC : Γ ⊢[PRAAx] le C (num 11*W) := by
    have next : Γ ⊢[PRAAx] le C (num 11*k) :=
      le_trans (Order.succ_le_succ hB)
        (le_congr (succ_eq_add_one (num 10*k)).eqSymm (by ipra_ring) (add_le_add_left (num 10*k) hk))
    exact le_trans next (mul_le_mul_left (num 11) (le_trans (le_succ_self k) (RationalClosure.succ_le_two_pow k)))
  have h121 : Γ ⊢[PRAAx] le (num 121) (unit (num 7)) :=
    le_congr (.eqRefl _) (pw_numeral 2 7).eqSymm (le_of_eq_add (d := num 7) (by ipra_ring))
  have payCoeff : Γ ⊢[PRAAx] le ((num 11*W)*(num 11*W)*unit b) ((W*W)*(unit b*unit (num 7))) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left ((W*W)*unit b) h121)
  have read : Γ ⊢[PRAAx] (W*W)*(unit b*unit (num 7)) ≐ unit ((k+k)+(b+num 7)) :=
    (congrMul (pw_add two k k).eqSymm (pw_add two b (num 7)).eqSymm).eqTrans
      (pw_add two (k+k) (b+num 7)).eqSymm
  have payExp : Γ ⊢[PRAAx] le ((k+k)+(b+num 7)) (num 4*k) :=
    le_trans (add_le_add_left (k+k) (add_le_add_right (num 7) (le_add_right b (binaryLength S))))
      (le_of_eq_add (d := k) (by dsimp only [k]; ipra_ring))
  have fine : Γ ⊢[PRAAx] le m T :=
    le_congr (one_mul m) (.eqRefl _) (mul_le_mul_right m hS)
  have power := le_congr read.eqSymm (.eqRefl _) (pw_le_pw_exp Common.one_le_two payExp)
  have result := le_trans (mul_le_mul_right (unit b) (Common.mul_le_mul hC hC))
    (le_trans payCoeff (le_trans power fine))
  have includeB : Γ ⊢[PRAAx] le B ((C*C)*unit b) :=
    le_trans (le_succ_self B)
      (le_congr (Common.mul_one_right C) (mul_assoc C C (unit b)).eqSymm
        (mul_le_mul_left C (positive_product _ _ (Common.one_le_succ B) (unit_positive b))))
  exact .andI hm (.andI hT (.andI (le_trans includeB result) result))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightFiniteEulerScale
