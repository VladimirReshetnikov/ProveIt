import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelExponentPacketValidity
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.GeneratedVertexNormSamples

/-!
# Scheduled sample at the computed changed-level packet

The target packet rank determines the actual Gaussian slot read by
the generated character product. Its norm sample uses the same rank.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelVertexPacket

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GeneratedExponentTables (count retention)
open ChangedLevelExponentPacket (changedRaw changedIndex)
open ChangedLevelExponentPacketBounds (changedIndex_lookup_of_dvd)
open ChangedLevelExponentPacketValidity (changedRaw_retained)
open RawExponentTableProgram (totientT rawTable)
open GeneratedVertexNormSamples (values values_succ values_length samples
  samples_length samples_qnormSq nonprincipalValue subst_nonprincipalValue)
open GaussianRationalMetric (qnormSq)
open GaussianRationalProductWitness (qnormSq_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The lifted rank is live in the actual inflated value array and its
entry is the scheduled Horner value of the exact computed exponent table. -/
theorem changed_values_at (q Q i J k w : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt i (count q))
    (keep : Γ ⊢[PRAAx] neg (retention Q (changedRaw q Q i) ≐ zero)) :
    Γ ⊢[PRAAx] lt (succ (changedIndex q Q i)) (length (values Q J k w)) ⋏
      entry (values Q J k w) (succ (changedIndex q Q i)) ≐
        nonprincipalValue (rawTable (changedRaw q Q i) Q (totientT Q)) Q (totientT Q) J k w := by
  have target := changedIndex_lookup_of_dvd q Q i hq hQ hdiv hi keep
  have live : Γ ⊢[PRAAx] lt (succ (changedIndex q Q i)) (succ (count Q)) :=
    (succ_monus_succ _ _).eqTrans target.andE₁
  have packet := target.andE₂
  refine .andI (lt_congr (.eqRefl _) (values_length Q J k w).eqSymm live)
    ((values_succ Q J k w _ target.andE₁).eqTrans ?_)
  ipra_congr (nonprincipalValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [(congrSnd packet).eqTrans (snd_pair _ _), .eqRefl Q,
      (congrFst packet).eqTrans (fst_pair _ _), .eqRefl J, .eqRefl k, .eqRefl w]
    using [subst_nonprincipalValue]

/-- The same lifted position is live in the stored norm array and gives
the norm of that very scheduled Horner value. -/
theorem changed_norm_sample_at (q Q i J k w : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt i (count q))
    (keep : Γ ⊢[PRAAx] neg (retention Q (changedRaw q Q i) ≐ zero)) :
    Γ ⊢[PRAAx] lt (succ (changedIndex q Q i)) (length (samples Q J k w)) ⋏
      entry (samples Q J k w) (succ (changedIndex q Q i)) ≐
        qnormSq (nonprincipalValue (rawTable (changedRaw q Q i) Q (totientT Q)) Q (totientT Q) J k w) := by
  have target := changed_values_at q Q i J k w hq hQ hdiv hi keep
  have length_eq := (values_length (Γ := Γ) Q J k w).eqTrans (samples_length Q J k w).eqSymm
  exact .andI (lt_congr (.eqRefl _) length_eq target.andE₁)
    ((samples_qnormSq Q J k w _ target.andE₁).eqSymm.eqTrans (qnormSq_congr target.andE₂))

/-- The genuine inflated value is available from a live source packet at any positive divisible levels. -/
theorem changed_values_at_of_dvd (q Q i J k w : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] lt (succ (changedIndex q Q i)) (length (values Q J k w)) ⋏
      entry (values Q J k w) (succ (changedIndex q Q i)) ≐
        nonprincipalValue (rawTable (changedRaw q Q i) Q (totientT Q)) Q (totientT Q) J k w :=
  changed_values_at q Q i J k w hq hQ hdiv hi (changedRaw_retained hq hQ hdiv hi)

/-- The matching stored squared norm follows from the same arithmetic input. -/
theorem changed_norm_sample_at_of_dvd (q Q i J k w : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] lt (succ (changedIndex q Q i)) (length (samples Q J k w)) ⋏
      entry (samples Q J k w) (succ (changedIndex q Q i)) ≐
        qnormSq (nonprincipalValue (rawTable (changedRaw q Q i) Q (totientT Q)) Q (totientT Q) J k w) :=
  changed_norm_sample_at q Q i J k w hq hQ hdiv hi (changedRaw_retained hq hQ hdiv hi)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelVertexPacket
