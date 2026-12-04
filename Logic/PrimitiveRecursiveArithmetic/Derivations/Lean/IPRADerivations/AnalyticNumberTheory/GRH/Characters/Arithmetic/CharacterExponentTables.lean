import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentCoefficient
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReduction
import IPRADerivations.Foundations.NumeralPrimes

/-!
# Exact exponent tables represent every character

The finite cyclic root parametrization supplies a bounded exponent for
each unit value. The existing literal buffer construction packs those
exponents and the zero sentinels in residue order.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterExponentTables

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open DirichletCharacter
open StandardArithmetic (eval_eq)
open StandardGaussianFiniteFolds (eval_numeral)
open CharacterRootObservation (rootValue exists_root_exponent)
open NonprincipalExponentCoefficient (TableMatches)
open LeanProofs.IPRA.Analysis.GaussianRationalMonicReduction (singleton singleton_length singleton_lookup)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append append_length append_left append_right entry_congr)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)

variable {k : ℕ}

private def buffer : List (PTm k) → PTm k
  | [] => pairT zero zero
  | a::as => append (singleton a) (buffer as)

private theorem buffer_length {Γ : List (Fm PTm k)} (xs : List (PTm k)) :
    Γ ⊢[PRAAx] length (buffer xs) ≐ num xs.length := by
  induction xs with
  | nil => exact fst_pair _ _
  | cons a as ih =>
    refine (append_length _ _).eqTrans ((congrAdd (singleton_length a) ih).eqTrans ?_)
    apply deriveNat
    ipra_simps
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

private theorem buffer_lookup {Γ : List (Fm PTm k)} (xs : List (PTm k)) (j : ℕ) (hj : j < xs.length) :
    Γ ⊢[PRAAx] entry (buffer xs) (num j) ≐ xs[j] := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero => exact (append_left (Order.zero_lt_of_eq_succ (singleton_length a))).eqTrans (singleton_lookup a)
    | succ j =>
      have hs : j < as.length := by simpa using hj
      have hb : Γ ⊢[PRAAx] lt (num j) (length (buffer as)) :=
        lt_congr (.eqRefl _) (buffer_length as).eqSymm (num_le hs)
      have hp : Γ ⊢[PRAAx] length (singleton a)+num j ≐ num (j+1) := by
        refine (congrAdd (singleton_length a) (.eqRefl _)).eqTrans ?_
        apply deriveNat
        ipra_simps
        simp only [Nat.cast_add,Nat.cast_one]
        ring
      exact (entry_congr (.eqRefl _) hp.eqSymm).eqTrans ((append_right hb).eqTrans (ih j hs))

/-- For any specific character, a finite exact exponent code exists at
its own modulus with order `φ(q)`. -/
theorem exists_exponentTable (q h : PTm k) (e : Fin k → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e))
    (hh : termValue h e = (termValue q e).totient) : ∃ C : PTm k, TableMatches C q h e χ := by
  classical
  let Q := termValue q e
  let row (i : Fin Q) : ℕ := if hu : IsUnit (i.val : ZMod Q) then
    (Classical.choose (exists_root_exponent χ hu))+1 else 0
  let cells : List (PTm k) := List.ofFn (fun i : Fin Q => num (row i))
  refine ⟨buffer cells,?_⟩
  intro i hi
  have hc : i < cells.length := by simpa only [cells,List.length_ofFn] using hi
  have hr := StandardArithmetic.eval_eq e (buffer_lookup (Γ := []) cells i hc)
  have hr' : termValue (entry (buffer cells) (num i)) e = row ⟨i,hi⟩ := by
    simpa only [cells,List.getElem_ofFn,eval_numeral] using hr
  change (termValue (entry (buffer cells) (num i)) e = 0 ∧ _ ) ∨ _
  rw [hr']
  by_cases hu : IsUnit (i : ZMod Q)
  · let j := Classical.choose (exists_root_exponent χ hu)
    have hj := Classical.choose_spec (exists_root_exponent χ hu)
    refine Or.inr ⟨?_,?_,?_⟩
    · simpa only [row,dif_pos hu] using Nat.succ_pos j
    · simpa only [row,dif_pos hu,hh] using Nat.succ_le_of_lt hj.1
    · simpa only [row,dif_pos hu,hh,Nat.add_sub_cancel] using hj.2
  · refine Or.inl ⟨?_,MulChar.map_nonunit χ hu⟩
    simp only [row,dif_neg hu]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterExponentTables
