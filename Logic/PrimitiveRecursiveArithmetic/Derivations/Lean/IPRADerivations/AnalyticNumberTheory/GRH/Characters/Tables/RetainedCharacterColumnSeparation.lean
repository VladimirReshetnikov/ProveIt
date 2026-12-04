import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterSeparator
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootSeparation

/-! The original retained column contains an observation uniformly
separated from one at every nonidentity unit. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterColumnSeparation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open ChangedLevelCharacterSamples (sample)
open CharacterRootObservation (rootSample rootSample_canonical subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision separationDenominator root_sample_lower)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalReciprocal (qone)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GeneratedExponentTables (block block_entry count)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open RawExponentTableProgram (totientT)
open RawCharacterVerifier (nonzeroT)
open RetainedCharacterCycle (packet_support packet_exponent_lt)
open RetainedCharacterSeparator (ordinal ordinal_separates)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem sample_unit_root (q o p u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (count q)) :
    let e := monus (entry (sndT (entry (block q) o)) (rem u q)) one
    Γ ⊢[PRAAx] sample q o p u ≐ rootSample p (totientT q) e := by
  let T := entry (block q) o
  let r := rem u q
  let d := entry (sndT T) r
  let h := fstT T
  let e := monus d one
  let root := rootSample p h e
  have support : Γ ⊢[PRAAx] nonzeroT d ≐ one :=
    (packet_support q o r ho (rem_lt' (Common.pos_of_two_le hq) u)).eqTrans (eqb_of_eq (Euler.cop_rem hq hu))
  have mask : Γ ⊢[PRAAx] naturalPoint (nonzeroT d) ≐ qone := by
    change Γ ⊢[PRAAx] naturalPoint (nonzeroT d) ≐ naturalPoint one
    ipra_congr (naturalPoint (var 0) : PTm 1) with [support] using [subst_naturalPoint]
  have sampleRoot : Γ ⊢[PRAAx] sample q o p u ≐ root :=
    (qmul_congr mask (.eqRefl root)).eqTrans ((qmul_commutative qone root).eqTrans
      (qmul_one_right root (rootSample_canonical _ _ _)))
  have order : Γ ⊢[PRAAx] h ≐ totientT q :=
    (congrFst (block_entry q o ho)).eqTrans (fst_pair _ _)
  have same : Γ ⊢[PRAAx] rootSample p h e ≐ rootSample p (totientT q) e := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,order,.eqRefl e] using [subst_rootSample]
  exact sampleRoot.eqTrans same

/-- The computed retained ordinal has a separated sample in the actual
column. The sole precision requirement is the existing root clock. -/
theorem separated_column_sample (q p u t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hne : Γ ⊢[PRAAx] neg (rem u q ≐ rem one q))
    (ht : Γ ⊢[PRAAx] le (separationPrecision (totientT q)) t)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    let o := ordinal q u
    Γ ⊢[PRAAx] lt o (count q) ⋏ lower (qsub (sample q o p u) qone) one (separationDenominator (totientT q)) := by
  let o := ordinal q u
  let T := entry (block q) o
  let d := entry (sndT T) (rem u q)
  let e := monus d one
  let pos := Common.pos_of_two_le hq
  have found := ordinal_separates q u hq hu hne
  have he : Γ ⊢[PRAAx] le one e := Common.one_le_monus_of_lt one d found.andE₂
  have order : Γ ⊢[PRAAx] fstT T ≐ totientT q :=
    (congrFst (block_entry q o found.andE₁)).eqTrans (fst_pair _ _)
  have live : Γ ⊢[PRAAx] lt e (totientT q) := lt_congr (.eqRefl e) order
    (packet_exponent_lt q o (rem u q) pos found.andE₁ (rem_lt' pos u))
  have hh := le_trans he (le_of_lt live)
  have sep := root_sample_lower p (totientT q) e t hh he live ht hp
  exact .andI found.andE₁ (lower_congr (qsub_congr (sample_unit_root q o p u hq hu found.andE₁).eqSymm
    (.eqRefl qone)) (.eqRefl _) (.eqRefl _) sep)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterColumnSeparation
