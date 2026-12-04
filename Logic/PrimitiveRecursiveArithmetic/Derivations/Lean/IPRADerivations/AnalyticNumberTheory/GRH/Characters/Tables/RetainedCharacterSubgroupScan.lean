import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterEnlargementClosure
import IPRADerivations.Foundations.GuardedTotalization

/-! Repeated subgroup enlargement with one fixed table body and
a scan of the original residue representatives. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSubgroupScan

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_entry subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RetainedCharacterSubgroupReturn (member)
open RetainedCharacterEnlargedSubgroup (enlargedBody enlargedData subst_enlargedData enlarged_body_at enlargedBit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read a membership digit, returning zero outside the sequence width. -/
def tableValue (T i : PTm n) : PTm n := sel (ltBit i (length T)) (entry T i) zero

ipra_subst tableValue [sel,subst_ltBit,subst_entry,length]

def tableBody : PTm 2 := tableValue (var 1) (var 0)

theorem table_body_at (T i : PTm n) :
    inst2 tableBody i T = tableValue T i := by
  simp only [tableBody,inst2,subst_tableValue,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem table_value_live (T i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length T)) :
    Γ ⊢[PRAAx] tableValue T i ≐ entry T i :=
  sel_one ((lt_bit_one_iff _ _).iffMpr hi)

theorem table_value_dead (T i : PTm n) (hi : Γ ⊢[PRAAx] le (length T) i) :
    Γ ⊢[PRAAx] tableValue T i ≐ zero := by
  refine .orE (lt_bit_cases i (length T)) (sel_zero Prf.hyp0) ?_
  exact .botE _ (le_lt_absurd _ hi.wk ((lt_bit_one_iff _ _).wk.iffMp Prf.hyp0))

theorem table_member_range (T i : PTm n) (hi : Γ ⊢[PRAAx] member tableBody T i) :
    Γ ⊢[PRAAx] lt i (length T) := by
  refine .orE (lt_or_le i (length T)) Prf.hyp0 ?_
  have hit : (le (length T) i) :: Γ ⊢[PRAAx] tableValue T i ≐ one := by
    simpa only [member,table_body_at] using hi.wk (ψ := le (length T) i)
  exact .botE _ (succ_ne_zero (hit.eqSymm.eqTrans (table_value_dead T i Prf.hyp0)))

/-- Encode the actual enlargement in the same table format as its input. -/
def next (q u T : PTm n) : PTm n :=
  sequence (enlargedBody tableBody) q (enlargedData q u T)

ipra_subst next [subst_sequence,subst_enlargedData]

theorem next_length (q u T : PTm n) : Γ ⊢[PRAAx] length (next q u T) ≐ q :=
  sequence_length _ _ _

theorem next_at (q u T i : PTm n) (hi : Γ ⊢[PRAAx] lt i q) :
    Γ ⊢[PRAAx] inst2 tableBody i (next q u T) ≐ enlargedBit tableBody q u T i := by
  rw [table_body_at]
  have read : Γ ⊢[PRAAx] entry (next q u T) i ≐ inst2 (enlargedBody tableBody) i (enlargedData q u T) :=
    sequence_decode (enlargedBody tableBody) hi
  exact (table_value_live _ i (lt_congr (.eqRefl i) (next_length q u T).eqSymm hi)).eqTrans
    (read.eqTrans (enlarged_body_at tableBody q u T i))

private def scanStep : PTm 3 :=
  let q := fstT (var 2)
  sel (eqb (gcd (var 0) q) one) (next q (var 0) (var 1)) (var 1)

/-- A single primitive recursion scans the original residue indices.
The table body is fixed throughout the recursion. -/
def scan (q T k : PTm n) : PTm n := ap2 (rec2 (sndT (var 0)) scanStep) k (pairT q T)

ipra_subst scan [subst_ap2,subst_pairT]

theorem scan_zero (q T : PTm n) : Γ ⊢[PRAAx] scan q T zero ≐ T := by
  have start := rec2_zero (Γ := Γ) (sndT (var 0)) scanStep (pairT q T)
  have read : Γ ⊢[PRAAx] scan q T zero ≐ sndT (pairT q T) := by
    simpa only [scan,subst_sndT,Syn.subst_var,Matrix.cons_val_zero] using start
  exact read.eqTrans (snd_pair q T)

theorem scan_succ (q T k : PTm n) :
    Γ ⊢[PRAAx] scan q T (succ k) ≐
      sel (eqb (gcd k q) one) (next q k (scan q T k)) (scan q T k) := by
  let w := scan q T k
  have qRead : Γ ⊢[PRAAx] fstT (pairT q T) ≐ q := fst_pair q T
  have recursion := rec2_succ (Γ := Γ) (sndT (var 0)) scanStep k (pairT q T)
  have rec' : Γ ⊢[PRAAx] scan q T (succ k) ≐
      sel (eqb (gcd k (fstT (pairT q T))) one) (next (fstT (pairT q T)) k w) w := by
    simpa only [scan,scanStep,w,sel,PTm.subst_add,PTm.subst_mul,PTm.subst_monus,subst_eqb,subst_gcd',
      subst_next,subst_fstT,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using recursion
  have bit := Common.congrEqb (congrGcd (.eqRefl k) qRead) (.eqRefl one)
  have nxt : Γ ⊢[PRAAx] next (fstT (pairT q T)) k w ≐ next q k w := by
    ipra_congr (next (var 0) (var 1) (var 2) : PTm 3) with [qRead,.eqRefl k,.eqRefl w] using [subst_next]
  exact rec'.eqTrans (congrAdd (congrMul bit nxt) (congrMul (congrMonus (.eqRefl _) bit) (.eqRefl w)))

theorem scan_succ_unit (q T k : PTm n) (hk : Γ ⊢[PRAAx] gcd k q ≐ one) :
    Γ ⊢[PRAAx] scan q T (succ k) ≐ next q k (scan q T k) :=
  (scan_succ q T k).eqTrans (sel_one (eqb_of_eq hk))

theorem scan_succ_nonunit (q T k : PTm n) (hk : Γ ⊢[PRAAx] neg (gcd k q ≐ one)) :
    Γ ⊢[PRAAx] scan q T (succ k) ≐ scan q T k :=
  (scan_succ q T k).eqTrans (sel_zero (eqb_of_ne hk))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSubgroupScan
