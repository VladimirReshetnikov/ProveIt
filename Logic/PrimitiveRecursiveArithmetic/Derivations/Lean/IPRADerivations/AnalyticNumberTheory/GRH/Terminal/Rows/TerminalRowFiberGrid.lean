import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowFiberBijection
import IPRADerivations.Foundations.RuntimeWordAppend

/-!
# The Cartesian grid of subsets and retained permutations

An increasing word and a retained permutation occupy one numerical
position. The partial inverse in either direction returns the endpoint
sentinel on an inadmissible word.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowFiberGrid

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (count subst_count distinct distinctFrom subst_distinct words_nonempty)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_spec divide_unique)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection bit_cases bit_zero_iff)
open TerminalRowIncreasing (increasingWordBit subst_increasingWordBit increasing_rows_bit_cases
  increasing_word_bit_reflection ranked_word_increasing_bit)
open TerminalRowMultiplicity (digitRows subst_digitRows rankedWord subst_rankedWord ranked_word_bound)
open TerminalRowFiberWords (permutedWord subst_permutedWord orderingOrdinal subst_orderingOrdinal
  ordering_ordinal_bound permuted_word_bound permuted_word_of_ordering)
open TerminalRowFiberBijection (permuted_word_fiber)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def distinctSyntax : BFm 2 := .all (var 1)
  (.all (var 0) (.not (.eq (entry (var 2) (var 1)) (entry (var 2) (var 0)))))

private theorem distinct_formula : formula distinctSyntax = distinct (var 0) (var 1) := by
  simp [distinctSyntax, formula, distinct, distinctFrom, neg, Syn.shift]

/-- The bounded distinctness test of the chosen row indices. -/
def distinctWordBit (b N u : PTm n) : PTm n := bit distinctSyntax ![digitRows b N u, N]

@[simp] theorem subst_distinctWordBit {m : ℕ} (σ : Fin n → PTm m) (b N u : PTm n) :
    Syn.subst σ (distinctWordBit b N u) =
      distinctWordBit (Syn.subst σ b) (Syn.subst σ N) (Syn.subst σ u) := by
  simp only [distinctWordBit, bit_subst]
  congr 1
  funext i
  fin_cases i <;> simp [subst_digitRows]

theorem distinct_word_cases (b N u : PTm n) :
    Γ ⊢[PRAAx] (distinctWordBit b N u ≐ zero) ⋎ (distinctWordBit b N u ≐ one) :=
  bit_cases distinctSyntax ![digitRows b N u, N]

theorem distinct_word_one (b N u : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (distinctWordBit b N u ≐ one) (distinct (digitRows b N u) N) := by
  simpa only [distinctWordBit, distinct_formula, subst_distinct, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one] using bounded_reflection (Γ := Γ) distinctSyntax ![digitRows b N u, N]

theorem distinct_word_zero (b N u : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (distinctWordBit b N u ≐ zero) (neg (distinct (digitRows b N u) N)) := by
  simpa only [distinctWordBit, distinct_formula, neg, Fm.subst_imp, Fm.subst_bot, subst_distinct,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
      bit_zero_iff (Γ := Γ) distinctSyntax ![digitRows b N u, N]

def gridBound (b N : PTm n) : PTm n := count N * pw b N
def gridIndex (N s t : PTm n) : PTm n := count N * s + t
def gridSubset (N v : PTm n) : PTm n := quo v (count N)
def gridOrdinal (N v : PTm n) : PTm n := rem v (count N)

ipra_subst gridBound [subst_count, pw, subst_ap2]
ipra_subst gridIndex [subst_count]
ipra_subst gridSubset [subst_count, quo, subst_ap2]
ipra_subst gridOrdinal [subst_count, rem, subst_ap2]

theorem grid_decompose (N v : PTm n) :
    Γ ⊢[PRAAx] gridIndex N (gridSubset N v) (gridOrdinal N v) ≐ v :=
  (divide_spec (count N) v (words_nonempty N)).andE₁.eqSymm

theorem grid_ordinal_bound (N v : PTm n) : Γ ⊢[PRAAx] lt (gridOrdinal N v) (count N) :=
  (divide_spec (count N) v (words_nonempty N)).andE₂

theorem grid_subset_bound (b N v : PTm n) (h : Γ ⊢[PRAAx] lt v (gridBound b N)) :
    Γ ⊢[PRAAx] lt (gridSubset N v) (pw b N) :=
  Division.quo_lt_of_lt_mul (Common.pos_of_one_le (words_nonempty N)) h

theorem grid_index_decode (N s t : PTm n) (h : Γ ⊢[PRAAx] lt t (count N)) :
    Γ ⊢[PRAAx] (gridSubset N (gridIndex N s t) ≐ s) ⋏ (gridOrdinal N (gridIndex N s t) ≐ t) :=
  divide_unique (count N) (gridIndex N s t) s t (words_nonempty N) (.eqRefl _) h

theorem grid_index_bound (b N s t : PTm n) (hs : Γ ⊢[PRAAx] lt s (pw b N))
    (ht : Γ ⊢[PRAAx] lt t (count N)) : Γ ⊢[PRAAx] lt (gridIndex N s t) (gridBound b N) :=
  Division.lt_mul_of_quo_lt (Common.pos_of_one_le (words_nonempty N))
    (lt_congr (grid_index_decode N s t ht).andE₁.eqSymm (.eqRefl _) hs)

/-- Read a distinct ordered word at a grid position with increasing subset digits. -/
def gridChoice (b N v : PTm n) : PTm n :=
  sel (increasingWordBit b N (gridSubset N v))
    (permutedWord b N (gridSubset N v) (wordCode N (gridOrdinal N v))) (pw b N)

/-- Read the grid position of an ordered word with distinct digits. -/
def gridOwner (b N u : PTm n) : PTm n :=
  sel (distinctWordBit b N u) (gridIndex N (rankedWord b N u) (orderingOrdinal b N u)) (gridBound b N)

ipra_subst gridChoice [subst_increasingWordBit, subst_gridSubset, subst_gridOrdinal, subst_permutedWord,
  subst_wordCode, pw, subst_ap2]
ipra_subst gridOwner [subst_distinctWordBit, subst_gridIndex, subst_rankedWord, subst_orderingOrdinal, subst_gridBound]

theorem grid_choice_kept (b N v : PTm n) (h : Γ ⊢[PRAAx] increasingWordBit b N (gridSubset N v) ≐ one) :
    Γ ⊢[PRAAx] gridChoice b N v ≐ permutedWord b N (gridSubset N v) (wordCode N (gridOrdinal N v)) :=
  sel_one h

theorem grid_choice_skipped (b N v : PTm n) (h : Γ ⊢[PRAAx] increasingWordBit b N (gridSubset N v) ≐ zero) :
    Γ ⊢[PRAAx] gridChoice b N v ≐ pw b N :=
  sel_zero h

theorem grid_owner_kept (b N u : PTm n) (h : Γ ⊢[PRAAx] distinct (digitRows b N u) N) :
    Γ ⊢[PRAAx] gridOwner b N u ≐ gridIndex N (rankedWord b N u) (orderingOrdinal b N u) :=
  sel_one ((distinct_word_one b N u).iffMpr h)

theorem grid_owner_skipped (b N u : PTm n) (h : Γ ⊢[PRAAx] distinctWordBit b N u ≐ zero) :
    Γ ⊢[PRAAx] gridOwner b N u ≐ gridBound b N :=
  sel_zero h

theorem grid_owner_bound (b N u : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] distinct (digitRows b N u) N) : Γ ⊢[PRAAx] lt (gridOwner b N u) (gridBound b N) :=
  lt_congr (grid_owner_kept b N u hd).eqSymm (.eqRefl _)
    (grid_index_bound b N _ _ (ranked_word_bound N u hb) (ordering_ordinal_bound b N u hd))

private theorem owner_of_choice (b N v : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hv : Γ ⊢[PRAAx] lt v (gridBound b N))
    (inc : Γ ⊢[PRAAx] increasingWordBit b N (gridSubset N v) ≐ one) :
    Γ ⊢[PRAAx] gridOwner b N (gridChoice b N v) ≐ v := by
  let s := gridSubset N v
  let t := gridOrdinal N v
  let u := permutedWord b N s (wordCode N t)
  have recover := permuted_word_fiber b N s t hb (grid_subset_bound b N v hv)
    ((increasing_word_bit_reflection b N s).iffMp inc) (grid_ordinal_bound N v)
  have read : Γ ⊢[PRAAx] gridOwner b N (gridChoice b N v) ≐ gridOwner b N u := by
    ipra_congr (gridOwner (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl b, .eqRefl N, grid_choice_kept b N v inc] using [subst_gridOwner]
  exact read.eqTrans ((grid_owner_kept b N u recover.andE₁).eqTrans
    ((congrAdd (congrMul (.eqRefl _) recover.andE₂.andE₁) recover.andE₂.andE₂).eqTrans (grid_decompose N v)))

private theorem choice_of_owner (b N u : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hu : Γ ⊢[PRAAx] lt u (pw b N)) (hd : Γ ⊢[PRAAx] distinct (digitRows b N u) N) :
    Γ ⊢[PRAAx] gridChoice b N (gridOwner b N u) ≐ u := by
  let s := rankedWord b N u
  let t := orderingOrdinal b N u
  let v := gridIndex N s t
  have decode := grid_index_decode N s t (ordering_ordinal_bound b N u hd)
  have inc : Γ ⊢[PRAAx] increasingWordBit b N (gridSubset N v) ≐ increasingWordBit b N s := by
    ipra_congr (increasingWordBit (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl b, .eqRefl N, decode.andE₁] using [subst_increasingWordBit]
  have digitEq : Γ ⊢[PRAAx] wordCode N (gridOrdinal N v) ≐ wordCode N t := by
    ipra_congr (wordCode (var 0) (var 1) : PTm 2)
      with [.eqRefl N, decode.andE₂] using [subst_wordCode]
  have composed : Γ ⊢[PRAAx] permutedWord b N (gridSubset N v) (wordCode N (gridOrdinal N v)) ≐
      permutedWord b N s (wordCode N t) := by
    ipra_congr (permutedWord (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl b, .eqRefl N, decode.andE₁, digitEq] using [subst_permutedWord]
  have read : Γ ⊢[PRAAx] gridChoice b N (gridOwner b N u) ≐ gridChoice b N v := by
    ipra_congr (gridChoice (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl b, .eqRefl N, grid_owner_kept b N u hd] using [subst_gridChoice]
  exact read.eqTrans ((grid_choice_kept b N v (inc.eqTrans (ranked_word_increasing_bit hb hd))).eqTrans
    (composed.eqTrans (permuted_word_of_ordering b N u hb hu hd)))

/-- A bounded grid position selects a bounded original word exactly when that word names the position. -/
theorem grid_cross_at (b N v u : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hv : Γ ⊢[PRAAx] lt v (gridBound b N)) (hu : Γ ⊢[PRAAx] lt u (pw b N)) :
    Γ ⊢[PRAAx] Fm.iff (gridChoice b N v ≐ u) (gridOwner b N u ≐ v) := by
  refine .andI (.impI ?_) (.impI ?_)
  · let Δ := (gridChoice b N v ≐ u) :: Γ
    have e : Δ ⊢[PRAAx] gridChoice b N v ≐ u := Prf.hyp0
    refine .orE (increasing_rows_bit_cases (Γ := Δ) (digitRows b N (gridSubset N v)) N) ?_ ?_
    · exact .botE _ (lt_irrefl _ _ (lt_congr (e.wk.eqSymm.eqTrans (grid_choice_skipped b N v Prf.hyp0))
        (.eqRefl _) hu.wk.wk))
    · have read : (increasingWordBit b N (gridSubset N v) ≐ one) :: Δ ⊢[PRAAx] gridOwner b N u ≐ gridOwner b N (gridChoice b N v) := by
        ipra_congr (gridOwner (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl b, .eqRefl N, e.wk.eqSymm] using [subst_gridOwner]
      exact read.eqTrans (owner_of_choice b N v hb.wk.wk hv.wk.wk Prf.hyp0)
  · let Δ := (gridOwner b N u ≐ v) :: Γ
    have e : Δ ⊢[PRAAx] gridOwner b N u ≐ v := Prf.hyp0
    refine .orE (distinct_word_cases (Γ := Δ) b N u) ?_ ?_
    · exact .botE _ (lt_irrefl _ _ (lt_congr (e.wk.eqSymm.eqTrans (grid_owner_skipped b N u Prf.hyp0))
        (.eqRefl _) hv.wk.wk))
    · have read : (distinctWordBit b N u ≐ one) :: Δ ⊢[PRAAx] gridChoice b N v ≐ gridChoice b N (gridOwner b N u) := by
        ipra_congr (gridChoice (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl b, .eqRefl N, e.wk.eqSymm] using [subst_gridChoice]
      exact read.eqTrans (choice_of_owner b N u hb.wk.wk hu.wk.wk
        ((distinct_word_one b N u).iffMp Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowFiberGrid
