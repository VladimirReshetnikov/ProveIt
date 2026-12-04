import IPRADerivations.Analysis.Exponential.Names.Evaluators.GaussianRadiusExponentialName
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterPiObservationCoherence
import IPRADerivations.Analysis.Exponential.Estimates.Lipschitz.GaussianRationalUniformExponentialLipschitz
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootPhaseArithmetic
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterPiRadius
import IPRADerivations.Analysis.Exponential.PositiveAxis.GaussianPositiveExponentialMajorant

/-!
# Transfer from the rectangular product to the literal root cutoff

For a fixed phase observation, both the literal degree and the product
rectangle lie beyond the dyadic radius-sixteen cutoff at the indicated
precision. The resulting comparison uses only finite Gaussian sums.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootPhaseCutoffs

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterPiObservation (piSample)
open CharacterRootObservation (phaseInput rootSample)
open CharacterRootPhaseArithmetic (phaseInput_bounded phaseInput_bounded_mul phaseInput_rectangular_product)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric distance_radius_mono)
open GaussianRationalPolynomialExponential (scalarSum scalarBody)
open GaussianRationalExponentialTail (cutoff scalarPrefix prefix_distance precisionDenominator)
open GaussianScalarExponentialProductTail (rectangleCutoff)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianFactorBudget (power_positive power_monotone_length)
open GaussianNameArithmetic (product_distance)
open GaussianPositiveExponentialMajorant (disk_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal degree 21+p includes the radius-sixteen cutoff at
precision t whenever p is at least t+526. -/
def phasePrecisionFloor (t : PTm n) : PTm n := t+num 526

ipra_subst phasePrecisionFloor

private theorem literal_cutoff_budget (p t : PTm n) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] le (cutoff (num 16) t) (succ (num 21+p)) := by
  refine le_congr ?_ ?_ (add_le_add_right (num 22) hp)
  · unfold cutoff ExponentialTail.Nt phasePrecisionFloor
    ipra_ring
  · ipra_ring

private theorem rectangle_cutoff_budget (t : PTm n) :
    Γ ⊢[PRAAx] le (cutoff (num 16) t) (succ (rectangleCutoff (num 8) t)) := by
  refine le_of_eq_add (d := num 2397+num 15*t) ?_
  unfold cutoff ExponentialTail.Nt rectangleCutoff GaussianScalarExponentialProductTail.reserve
    GaussianScalarExponentialProductTail.growthExponent
  ipra_ring

private theorem scalar_cutoff_to_base (z R t j : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z R one) (hj : Γ ⊢[PRAAx] le (cutoff R t) (succ j)) :
    Γ ⊢[PRAAx] distanceBounded (scalarSum z j) (scalarPrefix z (cutoff R t)) one (precisionDenominator t) := by
  let k := monus (succ j) (cutoff R t)
  have he : Γ ⊢[PRAAx] scalarPrefix z (cutoff R t+k) ≐ scalarSum z j :=
    sum_index_congr scalarBody (eq_add_of_le hj).eqSymm (.eqRefl z)
  exact distance_congr he (.eqRefl _) (.eqRefl _) (.eqRefl _) (prefix_distance z R t k hz)

private theorem scalar_cutoffs_bound (z R t j k : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (hj : Γ ⊢[PRAAx] le (cutoff R t) (succ j)) (hk : Γ ⊢[PRAAx] le (cutoff R t) (succ k)) :
    Γ ⊢[PRAAx] distanceBounded (scalarSum z j) (scalarSum z k) one (pw two t) := by
  let D := pw two t
  let E := precisionDenominator t
  let w := scalarPrefix z (cutoff R t)
  have hD : Γ ⊢[PRAAx] le one D := power_positive two _ (le_succ_self one)
  have hE : Γ ⊢[PRAAx] le one E := power_positive two _ (le_succ_self one)
  have h₁ := scalar_cutoff_to_base z R t j hz hj
  have h₂ := distance_symmetric (scalarSum z k) w one E hE (scalar_cutoff_to_base z R t k hz hk)
  have hSum := distance_triangle_same _ _ _ one one E hE h₁ h₂
  have hLen : Γ ⊢[PRAAx] le (succ t) (t+num 3) := le_of_eq_add (d := two) (by ipra_ring)
  have hPow := power_monotone_length two (succ t) (t+num 3) (le_succ_self one) hLen
  have he : Γ ⊢[PRAAx] pw two (succ t) ≐ (one+one)*D :=
    (pw_succ two t).eqTrans (by dsimp only [D]; ipra_ring)
  have hRad : Γ ⊢[PRAAx] le ((one+one)*D) (one*E) := le_congr he (one_mul E).eqSymm hPow
  exact distance_radius_mono _ _ _ E one D hE hD hRad hSum

/-- Comparison at the same phase observation between the actual root
sample and the product rectangle cutoff. -/
theorem rootSample_rectangle_close (p h r t : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r (two*h))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hPi : Γ ⊢[PRAAx] bounded (piSample (p+num 3)) (num 4) one) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p h r)
      (scalarSum (phaseInput p h r) (rectangleCutoff (num 8) t)) one (pw two t) :=
  scalar_cutoffs_bound (phaseInput p h r) (num 16) t (num 21+p) (rectangleCutoff (num 8) t)
    (bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (phaseInput_bounded_mul p h r two hh hr hPi))
    (literal_cutoff_budget p t hp) (rectangle_cutoff_budget t)

/-- A fixed numerator for the observed nonwrapped product error. -/
def productBudget : PTm n := two*pw (num 3) (num 8)+two

/-- Approximate multiplication of the literal finite roots at common precision.
The output uses the ordinary exponent sum. -/
theorem rootSample_product_nonwrapped (p h r s t : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h) (hs : Γ ⊢[PRAAx] le s h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hPi : Γ ⊢[PRAAx] bounded (piSample (p+num 3)) (num 4) one) :
    Γ ⊢[PRAAx] distanceBounded (qmul (rootSample p h r) (rootSample p h s))
      (rootSample p h (r+s)) productBudget (pw two t) := by
  let K := rectangleCutoff (num 8) t
  let D := pw two t
  let M : PTm n := pw (num 3) (num 8)
  let u := scalarSum (phaseInput p h r) K
  let v := scalarSum (phaseInput p h s) K
  let w := scalarSum (phaseInput p h (r+s)) K
  have hD : Γ ⊢[PRAAx] le one D := power_positive two _ (le_succ_self one)
  have hH : Γ ⊢[PRAAx] le h (two*h) := le_of_eq_add (d := h) (by ipra_ring)
  have hS : Γ ⊢[PRAAx] le (r+s) (two*h) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ hr hs)
  have hU := rootSample_rectangle_close p h r t hh (le_trans hr hH) hp hPi
  have hV := rootSample_rectangle_close p h s t hh (le_trans hs hH) hp hPi
  have hW := rootSample_rectangle_close p h (r+s) t hh hS hp hPi
  have hBM : Γ ⊢[PRAAx] bounded u M one :=
    disk_bound (phaseInput p h r) (num 8) K (phaseInput_bounded p h r hh hr hPi)
  have hSM : Γ ⊢[PRAAx] bounded (rootSample p h s) M one :=
    disk_bound (phaseInput p h s) (num 8) (num 21+p) (phaseInput_bounded p h s hh hs hPi)
  have hP := product_distance (rootSample p h r) u (rootSample p h s) v one one D M M hD hU hV hSM hBM
  have hRect := phaseInput_rectangular_product p h r s t hh hr hs hPi
  have hHop := distance_triangle_same _ _ w _ one D hD hP hRect
  have hFull := distance_triangle_same _ w _ _ one D hD hHop
    (distance_symmetric _ _ one D hD hW)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold productBudget; dsimp only [M]; ipra_ring) (.eqRefl _) hFull

/-- The finite literal product estimate with the Machin radius supplied
by the actual arithmetic program. -/
theorem rootSample_product_nonwrapped_of_order (p h r s t : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h) (hs : Γ ⊢[PRAAx] le s h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (rootSample p h r) (rootSample p h s))
      (rootSample p h (r+s)) productBudget (pw two t) :=
  rootSample_product_nonwrapped p h r s t hh hr hs hp (CharacterPiRadius.piSample_bounded (p+num 3))


/-- Compare two original finite root observations at different precisions.
Both Taylor sums are first compared at a common cutoff, and the Machin
coherence controls the change of phase at that cutoff. -/
theorem rootSample_precision_distance (p q h r t : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hpq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] distanceBounded (rootSample q h r) (rootSample p h r) productBudget (pw two t) := by
  let D := pw two t
  let K := rectangleCutoff (num 8) t
  let first := scalarSum (phaseInput q h r) K
  let second := scalarSum (phaseInput p h r) K
  have hD : Γ ⊢[PRAAx] le one D := power_positive two t (le_succ_self one)
  have later := CharacterPiObservationCoherence.pi_sample_dyadic (p+num 3) (q+num 3)
    (add_le_add_right (num 3) hpq)
  have hlow : Γ ⊢[PRAAx] le t (p+num 3) :=
    le_trans (le_trans (le_add_right t (num 526)) hp) (le_add_right p (num 3))
  have hpi := GaussianRationalDistanceOrder.distance_radius_mono_den hD
    (pw_le_pw_exp (le_succ_self one) hlow) later
  have phase := CharacterRootPhaseArithmetic.phaseInput_distance p q h r one D hh hr hD hpi
  have bq := CharacterPiRadius.piSample_bounded (Γ := Γ) (q+num 3)
  have bp := CharacterPiRadius.piSample_bounded (Γ := Γ) (p+num 3)
  have mid : Γ ⊢[PRAAx] distanceBounded first second (pw (num 3) (num 8)*(two*one)) D :=
    GaussianRationalUniformExponentialLipschitz.scalar_sum_lipschitz _ _ _ _ _ _ hD
      (phaseInput_bounded q h r hh hr bq) (phaseInput_bounded p h r hh hr bp) phase
  have twice : Γ ⊢[PRAAx] le r (two*h) :=
    le_trans hr (le_congr (one_mul h) (.eqRefl _) (mul_le_mul_right h (le_succ_self one)))
  have left := rootSample_rectangle_close q h r t hh twice (le_trans hp hpq) bq
  have right := distance_symmetric _ _ _ _ hD (rootSample_rectangle_close p h r t hh twice hp bp)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold productBudget; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ second _ _ _ D hD
      (distance_triangle_same _ first _ _ _ D hD left mid) right)


open GaussianRadiusExponentialName (input query sample sample_at query_bound)

/-- A dyadic phase comparison gives an explicit comparison of the
literal Taylor observation with the actual radius-eight name sample. -/
theorem rootSample_reference_distance (f : PR 2) (x p h r t A : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hf : Γ ⊢[PRAAx] input f (num 8) x)
    (hd : Γ ⊢[PRAAx] distanceBounded (phaseInput p h r) (query f (num 8) t x) A (pw two t)) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p h r) (sample f (num 8) t x)
      (one+pw (num 3) (num 8)*A) (pw two t) := by
  let K := GaussianRadiusExponentialName.index (num 8) t
  let z := phaseInput p h r
  let w := query f (num 8) t x
  let D := pw two t
  have hD : Γ ⊢[PRAAx] le one D := power_positive two t (le_succ_self one)
  have hz := phaseInput_bounded p h r hh hr (CharacterPiRadius.piSample_bounded (p+num 3))
  have hlit : Γ ⊢[PRAAx] le (cutoff (num 8) t) (succ (num 21+p)) :=
    le_trans (le_of_eq_add (d := num 400) (by unfold cutoff ExponentialTail.Nt; ipra_ring))
      (literal_cutoff_budget p t hp)
  have href : Γ ⊢[PRAAx] le (cutoff (num 8) t) (succ K) :=
    le_congr (.eqRefl _) (GaussianRationalExponentialTail.last_successor (num 8) (t+num 4)).eqSymm
      (le_of_eq_add (d := num 4) (by unfold cutoff ExponentialTail.Nt; ipra_ring))
  have ht := scalar_cutoffs_bound z (num 8) t (num 21+p) K hz hlit href
  have hs := GaussianRationalUniformExponentialLipschitz.scalar_sum_lipschitz z w (num 8)
    A D K hD hz (query_bound f (num 8) x t hf) hd
  exact distance_congr (.eqRefl _) (sample_at f (num 8) t x).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_triangle_same _ (scalarSum z K) (scalarSum w K) _ _ D hD ht hs)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootPhaseCutoffs
