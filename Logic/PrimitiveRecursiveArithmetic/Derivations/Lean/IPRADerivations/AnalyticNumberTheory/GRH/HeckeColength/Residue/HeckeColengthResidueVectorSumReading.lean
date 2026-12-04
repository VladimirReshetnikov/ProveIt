import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueVectorSumFold

/-! Read an open coordinate of a vector sum through its literal finite summand program. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAdd (sum_vector_at)
open HeckeColengthResidueVectorSumFold
  (residueVectorSumFold subst_residueVectorSumFold residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows)

set_option autoImplicit false
set_option maxHeartbeats 570000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Folding additions in the residue basis agrees with the ordinary finite
sum of the coordinate terms, reduced once at the original modulus. -/
theorem residue_vector_sum_fold_at (f g : PTm 2) (q D N x y l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D)
    (reads : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ inst2 g (var 0) (Syn.shift y) ≐
      entry (inst2 f (var 0) (Syn.shift x)) (Syn.shift l))) :
    Γ ⊢[PRAAx] entry (residueVectorSumFold f q D N x) l ≐ rem (ap2 (sumF g) N y) q := by
  let q' := Syn.shift q
  let D' := Syn.shift D
  let x' := Syn.shift x
  let y' := Syn.shift y
  let l' := Syn.shift l
  let i : PTm (k+1) := var 0
  let I := entry (residueVectorSumFold f q' D' i x') l' ≐ rem (ap2 (sumF g) i y') q'
  have upto : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · let Z := digitRows q D zero
      have init := entry_congr (residue_vector_sum_fold_zero (Γ := Γ) f q D x) (.eqRefl l)
      have hz := zero_coordinates_at Z D l (packed_zero_coordinates q D) hl
      have right := (congrAp2 remF (sum_zero (Γ := Γ) g y) (.eqRefl q)).eqTrans (rem_zero q)
      have base := init.eqTrans (hz.eqTrans right.eqSymm)
      simpa only [I, q', D', x', y', l', i, Fm.subst_eq, subst_entry, subst_residueVectorSumFold, rem, subst_ap2,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt i (Syn.shift N) :: I :: Γ.map Fm.shift
      let base := ap2 (sumF g) i y'
      let term := inst2 f i x'
      let next := inst2 g i y'
      have past : Δ ⊢[PRAAx] I := Prf.hyp0.wk
      have pos := Common.pos_of_one_le ((Order.shift_one_le hq).wk.wk : Δ ⊢[PRAAx] le one q')
      have valid : Δ ⊢[PRAAx] lt l' D' := (Order.shift_lt hl).wk.wk
      have read := reads.allOpen.wk.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift N))
      have extend := entry_congr (residue_vector_sum_fold_succ (Γ := Δ) f q' D' i x') (.eqRefl l')
      have add := sum_vector_at q' D' (residueVectorSumFold f q' D' i x') term l' valid
      have combine : Δ ⊢[PRAAx] rem (rem base q' + entry term l') q' ≐ rem (base + next) q' :=
        rem_add_congr pos (rem_rem' _ pos) (congrAp2 remF read.eqSymm (.eqRefl q'))
      have step := extend.eqTrans (add.eqTrans
        ((congrAp2 remF (congrAdd past (.eqRefl (entry term l'))) (.eqRefl q')).eqTrans
          (combine.eqTrans (congrAp2 remF (sum_succ' g i y').eqSymm (.eqRefl q')))))
      simpa only [I, q', D', x', y', l', i, Fm.subst_eq, subst_entry, subst_residueVectorSumFold,
        rem, subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using step
  simpa only [I, q', D', x', y', l', i, Fm.subst_eq, subst_entry, subst_residueVectorSumFold, rem, subst_ap2,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using upto

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumReading
