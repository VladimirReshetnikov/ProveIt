import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreeDyadicBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawInitialCap

/-! A comparison only of the unrestricted pole-corrected head
suffices to pay the original principal raw boundary magnitude. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawBoundaryBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_congr norm_from_distance_same)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open PrincipalMeanFreeDyadicBound (aligned_tail_unit)
open PrincipalMeanFreePrefix (baseRegularized regularizingFactor regularized_split)
open PrincipalRawInitialCap (prefix_cap)
open PrincipalTaylorCommonClock (add_distances)
open PrincipalTaylorPoleCorrection (mean_bounded)
open PrincipalTaylorSharedObservation (rawCorrected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Combine the exact centered and pole tails at a complete initial block. -/
theorem regularized_cap_of_centered (M V q K p a b tpos tneg den A z C D E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] le one V)
    (hp0 : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one den)
    (hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one)
    (hTail : Γ ⊢[PRAAx] distanceBounded
      (PrincipalMeanFreePrefix.centeredHead (q*M) q K p a b tpos tneg den)
      (PrincipalMeanFreePrefix.centeredHead (q*V) q K p a b tpos tneg den) D one)
    (hBase : Γ ⊢[PRAAx] distanceBounded (baseRegularized (q*M) K p a b tpos tneg den A z)
      (baseRegularized (q*V) K p a b tpos tneg den A z) E one) :
    Γ ⊢[PRAAx] bounded (rawCorrected (q*M) q K p a b tpos tneg den A z)
      (C*D+E+two*(q*V)*(C+one)) one := by
  have hq' := Common.pos_of_one_le hq
  have hdist : Γ ⊢[PRAAx] distanceBounded (rawCorrected (q*M) q K p a b tpos tneg den A z)
      (rawCorrected (q*V) q K p a b tpos tneg den A z) (C*D+E) one :=
    distance_congr (regularized_split q (q*M) K p a b tpos tneg den A z hq').eqSymm
    (regularized_split q (q*V) K p a b tpos tneg den A z hq').eqSymm
    (by ipra_ring) (.eqRefl _) (add_distances (le_refl one)
      (distance_mul_left_one (le_refl one) hC hTail)
      (distance_mul_left_one (le_refl one) (mean_bounded q hq) hBase))
  exact norm_from_distance_same (le_refl one) hdist
    (prefix_cap (q*V) q K p a b tpos tneg den A z C hq (Common.one_le_mul _ _ hq hV) hp0 hd hC)

theorem regularized_cap_unit (M V q K p a b tpos tneg den A z C R d E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] le one V) (hVM : Γ ⊢[PRAAx] le V M)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hd' : Γ ⊢[PRAAx] le one d) (hp0 : Γ ⊢[PRAAx] le one p)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*V)) (hp : Γ ⊢[PRAAx] le (q*M) (unit p))
    (hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one)
    (hBase : Γ ⊢[PRAAx] distanceBounded (baseRegularized (q*M) K p a b tpos tneg den A z)
        (baseRegularized (q*V) K p a b tpos tneg den A z) E one) :
    Γ ⊢[PRAAx] bounded (rawCorrected (q*M) q K p a b tpos tneg den A z)
      (C*(d*(q*(num 3*R+num 5)))+E+two*(q*V)*(C+one)) one := by
  exact regularized_cap_of_centered M V q K p a b tpos tneg den A z C _ E hq hV hp0 hd hC
    (aligned_tail_unit M V q K p a b tpos tneg den R d hq hV hVM hb hab hd hd' hR hRs hp) hBase

theorem regularized_cap (M V q K p a b tpos tneg den A z C R d E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] le one V) (hVM : Γ ⊢[PRAAx] le V M)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hd' : Γ ⊢[PRAAx] le one d) (hp0 : Γ ⊢[PRAAx] le one p)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*V)) (hp : Γ ⊢[PRAAx] le (q*M) (unit p))
    (hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one)
    (hBase : Γ ⊢[PRAAx] distanceBounded (baseRegularized (q*M) K p a b tpos tneg den A z)
        (baseRegularized (q*V) K p a b tpos tneg den A z) E one) :
    Γ ⊢[PRAAx] bounded (rawCorrected (q*M) q K p a b tpos tneg den A z)
      (C*(d*(q*(num 9*R+num 5)))+E+two*(q*V)*(C+one)) one := by
  exact bounded_radius_mono_one (le_of_eq_add (d := C*(num 6*d*q*R)) (by ipra_ring))
    (regularized_cap_unit M V q K p a b tpos tneg den A z C R d E hq hV hVM hb hab hd hd' hp0 hR hRs hp hC hBase)


theorem report_budget (B q V C R E : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le (q*V) (num 11*B))
    (hC : Γ ⊢[PRAAx] le C B) (hR : Γ ⊢[PRAAx] le R B)
    (hE : Γ ⊢[PRAAx] le E (num 64*(B*B))) :
    Γ ⊢[PRAAx] le (C*(num 16*(q*(num 9*R+num 5)))+E+two*(q*V)*(C+one)+two)
      (num 256*succ q*(B*B)) := by
  have hR1 : Γ ⊢[PRAAx] le (num 9*R+num 5) (num 14*B) := by ipra_le 9*sl hR + 5*sl hB
  have hC1 : Γ ⊢[PRAAx] le (C+one) (two*B) := by ipra_le sl hC + sl hB
  have first := Common.mul_le_mul hC (mul_le_mul_left (num 16) (mul_le_mul_left q hR1))
  have last := Common.mul_le_mul (mul_le_mul_left two hV) hC1
  have oneSq : Γ ⊢[PRAAx] le one (B*B) :=
    le_congr (one_mul _) (.eqRefl _) (Common.mul_le_mul hB hB)
  ipra_le sl first + sl hE + sl last + 2*sl oneSq + 146*sl (zero_le (B*B)) + 32*sl (zero_le (q*(B*B)))

theorem from_pole_bound (M V q K p a b tpos tneg den A z C R B E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] le one V) (hVM : Γ ⊢[PRAAx] le V M)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (num 16*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hp0 : Γ ⊢[PRAAx] le one p) (hp : Γ ⊢[PRAAx] le (q*M) (unit p))
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*V))
    (hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one)
    (hB : Γ ⊢[PRAAx] le one B) (hVB : Γ ⊢[PRAAx] le (q*V) (num 11*B))
    (hCB : Γ ⊢[PRAAx] le C B) (hRB : Γ ⊢[PRAAx] le R B) (hEB : Γ ⊢[PRAAx] le E (num 64*(B*B)))
    (hBase : Γ ⊢[PRAAx] distanceBounded (baseRegularized (q*M) K p a b tpos tneg den A z)
        (baseRegularized (q*V) K p a b tpos tneg den A z) E one) :
    Γ ⊢[PRAAx] bounded (rawCorrected (q*M) q K p a b tpos tneg den A z)
      (monus (num 256*succ q*(B*B)) two) one := by
  let cap := C*(num 16*(q*(num 9*R+num 5)))+E+two*(q*V)*(C+one)
  let M0 := num 256*succ q*(B*B)
  have hPaid : Γ ⊢[PRAAx] le (cap+two) M0 := report_budget B q V C R E hB hVB hCB hRB hEB
  have ht : Γ ⊢[PRAAx] le two M0 := le_trans (le_add_left two cap) hPaid
  have fit : Γ ⊢[PRAAx] le cap (monus M0 two) :=
    le_of_add_le_add_right
      (le_congr (.eqRefl _) ((eq_add_of_le ht).eqTrans (add_comm _ _)) hPaid)
  exact bounded_radius_mono_one fit
    (regularized_cap M V q K p a b tpos tneg den A z C R (num 16) E hq hV hVM hb hab hd
      (Common.one_le_succ (num 15)) hp0 hR hRs hp hC hBase)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawBoundaryBudget
