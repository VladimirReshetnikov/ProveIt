import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightShortCutoffAlignment
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.RationalClosure

/-! Mesh and cutoff guards for a shared dyadic schedule on the
original retained right edge. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightStridedSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open GaussianRationalHorner (positive_product)
open GaussianExponentialReference (unit_monotone)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RawCharacterPrunedSampling (shortCutoff inputPrecision)
open RetainedRightShortCutoffAlignment
  (shortSide original_short_cutoff_power short_cutoff_binary_length_bound short_cutoff_height)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def refinement (L : PTm n) : PTm n := unit (num 4*L)

def mesh (S L : PTm n) : PTm n := S*refinement L

def stage (L : PTm n) : PTm n := num 8*L

def precision (L : PTm n) : PTm n := num 1024*L

def characterPrecision (L : PTm n) : PTm n := precision L+num 552

def cutoff (q L : PTm n) : PTm n := shortCutoff q (num 16*stage L)

/-- The scheduled cutoff keeps the original modulus factor and uses
the exact original strided length. -/
theorem cutoff_power (q L : PTm n) :
    Γ ⊢[PRAAx] cutoff q L ≐ q*unit (num 256*L) :=
  (original_short_cutoff_power q (stage L)).eqTrans
    (congrMul (.eqRefl _) (congrAp2 powF (by unfold stage; ipra_ring) (.eqRefl _)))

theorem short_side_power (L : PTm n) :
    Γ ⊢[PRAAx] shortSide (stage L) ≐ unit (num 128*L) :=
  congrAp2 powF (by unfold stage; ipra_ring) (.eqRefl _)

theorem cutoff_binary_length (q L : PTm n) (hqL : Γ ⊢[PRAAx] le (binaryLength q) L) :
    Γ ⊢[PRAAx] le (binaryLength (cutoff q L)) (num 257*L) :=
  le_trans (short_cutoff_binary_length_bound q (stage L))
    (le_congr (.eqRefl _) (by unfold stage; ipra_ring) (add_le_add_right (num 32*stage L) hqL))

theorem cutoff_upper (q L : PTm n) (hqL : Γ ⊢[PRAAx] le (binaryLength q) L) :
    Γ ⊢[PRAAx] le (cutoff q L) (unit (num 257*L)) :=
  le_trans (binary_length_correct (cutoff q L)).andE₁ (unit_monotone (cutoff_binary_length q L hqL))

theorem cutoff_positive (q L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (cutoff q L) :=
  le_congr (.eqRefl _) (cutoff_power q L).eqSymm
    (positive_product q (unit (num 256*L)) hq (unit_positive _))

/-- A power-of-two upper bound convenient for paying the squared
binary length in the mesh error. -/
theorem cutoff_binary_length_dyadic (q L : PTm n) (hqL : Γ ⊢[PRAAx] le (binaryLength q) L) :
    Γ ⊢[PRAAx] le (binaryLength (cutoff q L)) (unit (L+num 9)) := by
  have self : Γ ⊢[PRAAx] le L (unit L) := le_trans (le_succ_self L) (RationalClosure.succ_le_two_pow L)
  have constant : Γ ⊢[PRAAx] le (num 257) (unit (num 9)) :=
    le_congr (.eqRefl _) (pw_numeral 2 9).eqSymm (le_of_eq_add (d := num 255) (by ipra_ring))
  have product := le_trans (mul_le_mul_left (num 257) self) (mul_le_mul_right (unit L) constant)
  exact le_trans (cutoff_binary_length q L hqL)
    (le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_add two L (num 9)).eqSymm) product)

theorem mesh_lower (S L : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le (unit (num 4*L)) (mesh S L) :=
  le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (refinement L) hS)

theorem mesh_upper (S L : PTm n) (hSL : Γ ⊢[PRAAx] le (binaryLength S) L) :
    Γ ⊢[PRAAx] le (mesh S L) (unit (num 5*L)) := by
  have hS := le_trans (binary_length_correct S).andE₁ (unit_monotone hSL)
  have exponents : Γ ⊢[PRAAx] unit (num 5*L) ≐ unit L*refinement L :=
    (congrAp2 powF (by ipra_ring) (.eqRefl _)).eqTrans (pw_add two L (num 4*L))
  exact le_congr (.eqRefl _) exponents.eqSymm (mul_le_mul_right (refinement L) hS)

theorem mesh_positive (S L : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le one (mesh S L) :=
  le_trans (unit_positive (num 4*L)) (mesh_lower S L hS)

/-- Finite derivative guard at the original strided cutoff. -/
theorem mesh_guard (q S L : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hqL : Γ ⊢[PRAAx] le (binaryLength q) L) (hL : Γ ⊢[PRAAx] le (num 3) L) :
    Γ ⊢[PRAAx] le (binaryLength (cutoff q L)) (mesh S L) := by
  have exp : Γ ⊢[PRAAx] le (L+num 9) (num 4*L) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left L (mul_le_mul_left (num 3) hL))
  exact le_trans (le_trans (cutoff_binary_length_dyadic q L hqL)
    (unit_monotone exp)) (mesh_lower S L hS)

/-- The initial tail height is within the original short cutoff. -/
theorem height_guard (q H L : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hHL : Γ ⊢[PRAAx] le (binaryLength H) L) :
    Γ ⊢[PRAAx] le H (cutoff q L) :=
  short_cutoff_height q H (stage L) hq
    (le_trans hHL (le_of_eq_add (d := num 255*L) (by unfold stage; ipra_ring)))

/-- The common phase clock accepts the exact input precision of the
strided name comparison at the scheduled cutoff. -/
theorem phase_guard (q L : PTm n) (hqL : Γ ⊢[PRAAx] le (binaryLength q) L) :
    Γ ⊢[PRAAx] le (inputPrecision (stage L) (cutoff q L)) (precision L) := by
  have cap : Γ ⊢[PRAAx] le (stage L+num 257*L) (precision L) :=
    le_of_eq_add (d := num 759*L) (by unfold stage precision; ipra_ring)
  exact le_trans (add_le_add_left (stage L) (cutoff_binary_length q L hqL)) cap

theorem character_guard (L : PTm n) :
    Γ ⊢[PRAAx] le (phasePrecisionFloor (precision L)) (characterPrecision L) :=
  add_le_add_left (precision L) (le_of_eq_add (d := num 26) (by ipra_ring))

theorem source_guards (q ordinal S L : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q ordinal (characterPrecision L) (precision L) (mesh S L) := by
  have p : Γ ⊢[PRAAx] le (num 7) (precision L) :=
    le_trans (le_of_eq_add (d := num 1017) (by ipra_ring))
      (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 1024) hL))
  exact .andI hq (.andI hi (.andI (le_add_left _ _) (.andI p (mesh_positive S L hS))))

/-- Refining an original vertex inside the right edge preserves room
for one forward grid step on the refined mesh. -/
theorem vertex_guard (S H j L : PTm n) (hj : Γ ⊢[PRAAx] lt j (two*(S*H))) :
    Γ ⊢[PRAAx] lt (j*refinement L) (two*(mesh S L*H)) := by
  let m := refinement L
  have hm : Γ ⊢[PRAAx] le one m := unit_positive _
  have step : Γ ⊢[PRAAx] le (succ (j*m)) (succ j*m) :=
    le_congr (by ipra_ring) (by ipra_ring) (Common.add_le_add (le_refl (j*m)) hm)
  exact le_trans step
    (le_congr (.eqRefl _) (by unfold mesh m; ipra_ring) (mul_le_mul_right m hj))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightStridedSchedule
