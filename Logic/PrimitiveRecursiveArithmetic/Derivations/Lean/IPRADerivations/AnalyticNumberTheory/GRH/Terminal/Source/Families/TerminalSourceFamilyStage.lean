import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingFillings
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalInterlacingWords

/-!
# One primitive-recursive stage of the source family

The input contains the computed child family for each retained exponent
ordinal. Border all its fillings using that ordinal's actual word, then
concatenate the resulting blocks in the same order.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyStage

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry entry_congr sequence sequence_length sequence_decode subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length flatten flattenedPrefix flatten_length flatten_lookup subst_flattenedPrefix flatMap subst_flatMap)
open TerminalBorderingFillings (borderFilling subst_borderFilling)
open TerminalInterlacingWords (interlacingWords interlacingCount subst_interlacingWords subst_interlacingCount)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 160000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def blockBody : PTm 2 :=
  borderFilling (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (entry (sndT (sndT (sndT (var 1)))) (var 0))

/-- Apply the fixed row border to each member of a literal child family. -/
def mapBorder (p w X P : PTm n) : PTm n :=
  sequence blockBody (length P) (pairT p (pairT w (pairT X P)))

ipra_subst mapBorder [subst_sequence]

theorem map_border_length (p w X P : PTm n) :
    Γ ⊢[PRAAx] length (mapBorder p w X P) ≐ length P :=
  sequence_length _ _ _

theorem map_border_at (p w X P i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length P)) :
    Γ ⊢[PRAAx] entry (mapBorder p w X P) i ≐ borderFilling p w X (entry P i) := by
  refine (sequence_decode blockBody hi (x := pairT p (pairT w (pairT X P)))).eqTrans ?_
  simp only [blockBody, inst2, subst_borderFilling, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have t := snd_pair (Γ := Γ) p (pairT w (pairT X P))
  ipra_congr (borderFilling (var 0) (var 1) (var 2) (entry (var 3) (var 4)) : PTm 5)
    with [fst_pair p (pairT w (pairT X P)), t.fstE, t.sndE.fstE, t.sndE.sndE, .eqRefl i]

private def blocksBody : PTm 2 :=
  mapBorder (fstT (var 1)) (entry (fstT (sndT (var 1))) (var 0))
    (fstT (sndT (sndT (var 1)))) (entry (sndT (sndT (sndT (var 1)))) (var 0))

/-- The bordered block at ordinal `b` uses both the exponent and child
stored at position `b`. -/
def borderedBlocks (p X Q : PTm n) : PTm n :=
  sequence blocksBody (interlacingCount p) (pairT p (pairT (interlacingWords p) (pairT X Q)))

ipra_subst borderedBlocks [subst_sequence, subst_interlacingWords, subst_interlacingCount]

theorem bordered_blocks_length (p X Q : PTm n) :
    Γ ⊢[PRAAx] length (borderedBlocks p X Q) ≐ interlacingCount p :=
  sequence_length _ _ _

theorem bordered_block_at (p X Q b : PTm n) (hb : Γ ⊢[PRAAx] lt b (interlacingCount p)) :
    Γ ⊢[PRAAx] entry (borderedBlocks p X Q) b ≐
      mapBorder p (entry (interlacingWords p) b) X (entry Q b) := by
  let L := interlacingWords p
  refine (sequence_decode blocksBody hb (x := pairT p (pairT L (pairT X Q)))).eqTrans ?_
  simp only [blocksBody, inst2, subst_mapBorder, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have t := snd_pair (Γ := Γ) p (pairT L (pairT X Q))
  ipra_congr (mapBorder (var 0) (entry (var 1) (var 4)) (var 2) (entry (var 3) (var 4)) : PTm 5)
    with [fst_pair p (pairT L (pairT X Q)), t.fstE, t.sndE.fstE, t.sndE.sndE, .eqRefl b]

/-- Count the earlier bordered blocks to locate the start of branch `b`. -/
def branchStart (p X Q b : PTm n) : PTm n :=
  flattenedPrefix (borderedBlocks p X Q) b

def nextFamily (p X Q : PTm n) : PTm n :=
  flatten (borderedBlocks p X Q)

ipra_subst nextFamily [flatten, subst_flatMap, subst_borderedBlocks]

theorem next_family_length (p X Q : PTm n) :
    Γ ⊢[PRAAx] length (nextFamily p X Q) ≐ branchStart p X Q (interlacingCount p) := by
  refine (flatten_length _).eqTrans ?_
  unfold branchStart
  ipra_congr (flattenedPrefix (var 0) (var 1) : PTm 2)
    with [.eqRefl (borderedBlocks p X Q), bordered_blocks_length p X Q]

/-- Read any actual lifted member at its computed offset in the next family. -/
theorem next_family_at (p X Q b i : PTm n)
    (hb : Γ ⊢[PRAAx] lt b (interlacingCount p))
    (hi : Γ ⊢[PRAAx] lt i (length (entry Q b))) :
    Γ ⊢[PRAAx] entry (nextFamily p X Q) (branchStart p X Q b + i) ≐
      borderFilling p (entry (interlacingWords p) b) X (entry (entry Q b) i) := by
  have e := bordered_block_at p X Q b hb
  have l := (congrFst e).eqTrans (map_border_length p (entry (interlacingWords p) b) X (entry Q b))
  refine (flatten_lookup (borderedBlocks p X Q) b i
    (lt_congr (.eqRefl _) (bordered_blocks_length p X Q).eqSymm hb)
    (lt_congr (.eqRefl _) l.eqSymm hi)).eqTrans ?_
  exact (entry_congr e (.eqRefl _)).eqTrans (map_border_at p (entry (interlacingWords p) b) X (entry Q b) i hi)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyStage
