import IPRADerivations.Foundations.LeastBoundedWitness
import IPRADerivations.Foundations.SequenceComposition

/-!
# Recover the block of a flattened sequence entry

Find the first prefix strictly above the output index. Its
predecessor is the index of the containing block, and subtraction
of the preceding prefix gives the index in that block.
-/

namespace LeanProofs.IPRA.Foundations.SequenceFlattenInverse

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length flatten flattenedPrefix identityInner
  identity_prefix identity_block prefix_zero prefix_succ flatten_length flatten_lookup entry_congr offset_lt)
open LeanProofs.IPRA (lt_zero_absurd)
open LeanProofs.IPRA.Search (mu search_found search_minimal)

open scoped Fm

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def crossingBody : PTm 2 :=
  monus (succ (sndT (var 1))) (flattenedPrefix (fstT (var 1)) (var 0))

private def crossing (outer i : PTm n) : PTm n :=
  mu crossingBody (succ (length outer)) (pairT outer i)

/-- Containing block of an entry in a flattened sequence. -/
def flattenBlock (outer i : PTm n) : PTm n := pred (crossing outer i)

/-- Entry index within the containing block. -/
def flattenOffset (outer i : PTm n) : PTm n :=
  monus i (flattenedPrefix outer (flattenBlock outer i))

private theorem crossing_body_at (outer i j : PTm n) :
    Γ ⊢[PRAAx] inst2 crossingBody j (pairT outer i) ≐ monus (succ i) (flattenedPrefix outer j) := by
  simp only [crossingBody, inst2, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, subst_sndT,
    SequenceComposition.subst_flattenedPrefix, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (monus (succ (var 0)) (flattenedPrefix (var 1) (var 2)) : PTm 3)
    with [snd_pair _ _, fst_pair _ _, .eqRefl j]

private theorem flattened_prefix_zero (outer : PTm n) :
    Γ ⊢[PRAAx] flattenedPrefix outer zero ≐ zero :=
  (identity_prefix outer zero).eqSymm.eqTrans (prefix_zero identityInner outer zero)

private theorem flattened_prefix_succ (outer j : PTm n) :
    Γ ⊢[PRAAx] flattenedPrefix outer (succ j) ≐ flattenedPrefix outer j + length (entry outer j) :=
  (identity_prefix outer (succ j)).eqSymm.eqTrans ((prefix_succ identityInner outer zero j).eqTrans
    (congrAdd (identity_prefix outer j) (congrFst (identity_block outer j))))

/-- Every live flattened entry has a valid computed block and offset.
The original index is exactly the prefix plus that offset. -/
theorem flatten_indices (outer i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length (flatten outer))) :
    Γ ⊢[PRAAx] lt (flattenBlock outer i) (length outer) ⋏
      (lt (flattenOffset outer i) (length (entry outer (flattenBlock outer i))) ⋏
        (i ≐ flattenedPrefix outer (flattenBlock outer i) + flattenOffset outer i)) := by
  let q := crossing outer i
  let b := flattenBlock outer i
  let N := length outer
  have atEnd : Γ ⊢[PRAAx] lt i (flattenedPrefix outer N) :=
    lt_congr (.eqRefl _) (flatten_length outer) hi
  have endLive : Γ ⊢[PRAAx] lt N (succ N) := Order.lt_succ_of_le (le_refl _)
  have found := search_found (f := crossingBody)
    ((crossing_body_at outer i N).eqTrans atEnd) endLive
  have qLive : Γ ⊢[PRAAx] lt q (succ N) := found.andE₁
  have accepted : Γ ⊢[PRAAx] lt i (flattenedPrefix outer q) :=
    (crossing_body_at outer i q).eqSymm.eqTrans found.andE₂.andE₁
  have qSucc : Γ ⊢[PRAAx] q ≐ succ b := by
    refine .orE (zero_or_succ q) ?_ Prf.hyp0
    have emptyPrefix : ((q ≐ zero) :: Γ) ⊢[PRAAx] flattenedPrefix outer q ≐ zero := by
      have read : ((q ≐ zero) :: Γ) ⊢[PRAAx] flattenedPrefix outer q ≐ flattenedPrefix outer zero := by
        ipra_congr (flattenedPrefix (var 0) (var 1) : PTm 2) with [.eqRefl outer, Prf.hyp0]
      exact read.eqTrans (flattened_prefix_zero outer)
    exact lt_zero_absurd _ (lt_congr (.eqRefl _) emptyPrefix accepted.wk)
  have bLive : Γ ⊢[PRAAx] lt b N := Order.le_of_lt_succ (lt_congr qSucc (.eqRefl _) qLive)
  have bBefore : Γ ⊢[PRAAx] lt b q := lt_congr (.eqRefl _) qSucc.eqSymm (Order.lt_succ_of_le (le_refl _))
  have rejected := search_minimal (f := crossingBody) bBefore
  have lower : Γ ⊢[PRAAx] le (flattenedPrefix outer b) i := by
    refine .orE (lt_or_le i (flattenedPrefix outer b)) ?_ Prf.hyp0
    exact .botE _ (.impE rejected.wk ((crossing_body_at outer i b).eqTrans Prf.hyp0))
  have prefixEq : Γ ⊢[PRAAx] flattenedPrefix outer q ≐ flattenedPrefix outer b + length (entry outer b) := by
    have read : Γ ⊢[PRAAx] flattenedPrefix outer q ≐ flattenedPrefix outer (succ b) := by
      ipra_congr (flattenedPrefix (var 0) (var 1) : PTm 2) with [.eqRefl outer, qSucc]
    exact read.eqTrans (flattened_prefix_succ outer b)
  have upper := lt_congr (.eqRefl _) prefixEq accepted
  exact bLive.andI ((offset_lt lower upper).andI (eq_add_of_le lower))

/-- Recover the original entry from the computed block and offset. -/
theorem flatten_lookup_inverse (outer i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length (flatten outer))) :
    Γ ⊢[PRAAx] entry (flatten outer) i ≐ entry (entry outer (flattenBlock outer i)) (flattenOffset outer i) := by
  have read := flatten_indices outer i hi
  exact (entry_congr (.eqRefl _) read.andE₂.andE₂).eqTrans
    (flatten_lookup outer _ _ read.andE₁ read.andE₂.andE₁)

end LeanProofs.IPRA.Foundations.SequenceFlattenInverse
