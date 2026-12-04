import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterVerifier
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CharacterRawExponentVectors

/-!
# Exact coverage of the finite nonprincipal character producer

Every retained vector gives a nonprincipal character and a matching
packed exponent table. Every nonprincipal character at a positive
modulus supplies an index in the actual bounded scan.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterCoverage

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open DirichletCharacter
open NonprincipalExponentCoefficient (TableMatches)
open RawExponentTableProgram (rawTable read_rawTable_digit totientT read_totientT rawBound read_rawBound)
open RawCharacterVerifier (digits digits_le validityBit read_validityBit)
open CharacterExponentValidity (digitValue Valid character character_apply_digit character_ne_one valid_of_reading)
open CharacterRawExponentVectors (exists_raw_character_exponents)
open StandardGaussianFiniteFolds (eval_numeral)

variable {n : ℕ}

/-- A packed table matches exactly when each original radix digit has the right value. -/
theorem matches_iff_digit_value (raw q h : PTm n) (e : Fin n → ℕ)
    (χ : DirichletCharacter ℂ (termValue q e)) :
    TableMatches (rawTable raw q h) q h e χ ↔
      ∀ i < termValue q e, χ (i : ℕ) = digitValue (termValue h e)
        (digits (termValue raw e) (termValue h e) i) := by
  let d := digits (termValue raw e) (termValue h e)
  constructor
  · intro ht i hi
    have hs := ht i hi
    change (termValue (entry (rawTable raw q h) (num i)) e = 0 ∧ _) ∨ _ at hs
    rw [read_rawTable_digit raw q h e i hi] at hs
    change (d i = 0 ∧ _) ∨ _ at hs
    rcases hs with ⟨hz,hχ⟩ | ⟨hp,_,hχ⟩
    · change χ (i : ℕ) = digitValue (termValue h e) (d i)
      rw [digitValue,if_pos hz]
      exact hχ
    · change 0 < d i at hp
      change χ (i : ℕ) = digitValue (termValue h e) (d i)
      rw [digitValue,if_neg hp.ne']
      exact hχ
  · intro ht i hi
    have hs : χ (i : ℕ) = digitValue (termValue h e) (d i) := ht i hi
    change (termValue (entry (rawTable raw q h) (num i)) e = 0 ∧ _) ∨ _
    rw [read_rawTable_digit raw q h e i hi]
    change (d i = 0 ∧ _) ∨ _
    by_cases hd : d i = 0
    · rw [digitValue,if_pos hd] at hs
      exact Or.inl ⟨hd,hs⟩
    · have hp := Nat.pos_of_ne_zero hd
      rw [digitValue,if_neg hd] at hs
      exact Or.inr ⟨hp,digits_le _ _ _,hs⟩

/-- Recognition accepts precisely the tables matching a nonprincipal
character, with no assumption about how the code was supplied. -/
theorem validityBit_iff_exists_matching (raw q h : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (hh : 0 < termValue h e) :
    termValue (validityBit raw q h) e = 1 ↔
      ∃ χ : DirichletCharacter ℂ (termValue q e), χ ≠ 1 ∧
        TableMatches (rawTable raw q h) q h e χ := by
  have hq := NeZero.pos (termValue q e)
  rw [read_validityBit raw q h e hq hh]
  let d := digits (termValue raw e) (termValue h e)
  have hr (i : ℕ) (_ : i < termValue q e) : d i ≤ termValue h e := digits_le _ _ _
  constructor
  · intro hd
    exact ⟨character d hh hd,character_ne_one d hh hd hr,
      (matches_iff_digit_value raw q h e _).2 (fun _ hi => character_apply_digit d hh hd hi)⟩
  · rintro ⟨χ,hχ,ht⟩
    exact valid_of_reading d hh χ hχ hr ((matches_iff_digit_value raw q h e χ).1 ht)

/-- The actual enumeration bound and table program cover every nonprincipal
character at the modulus read by the input term. -/
theorem exists_accepted_rawTable (q : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1) :
    let h := totientT q
    ∃ raw < termValue (rawBound q h) e,
      termValue (validityBit (num raw) q h) e = 1 ∧
        TableMatches (rawTable (num raw) q h) q h e χ := by
  let h := totientT q
  have hh : termValue h e = (termValue q e).totient := read_totientT q e (NeZero.pos _)
  have hh₀ : 0 < termValue h e := hh ▸ Nat.totient_pos.2 (NeZero.pos _)
  obtain ⟨raw,hr,hχr⟩ := exists_raw_character_exponents χ
  refine ⟨raw,by rwa [read_rawBound,hh],?_⟩
  have ht : TableMatches (rawTable (num raw) q h) q h e χ := by
    intro i hi
    change (termValue (entry (rawTable (num raw) q h) (num i)) e = 0 ∧ _) ∨ _
    rw [read_rawTable_digit _ _ _ _ _ hi,eval_numeral,hh]
    exact hχr i hi
  exact ⟨(validityBit_iff_exists_matching (num raw) q h e hh₀).2 ⟨χ,hχ,ht⟩,ht⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterCoverage
