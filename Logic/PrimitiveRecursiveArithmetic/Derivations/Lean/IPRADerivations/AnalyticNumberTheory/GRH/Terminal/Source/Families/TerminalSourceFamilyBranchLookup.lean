import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyTable
import IPRADerivations.Foundations.SequenceFlattenInverse

/-!
# Recover the child of a compiled source family entry

Invert the actual flattened table of bordered blocks. The proof gives
the branch and child bounds and reads the emitted word as a border
of the specified member of the preceding table.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyBranchLookup

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open LeanProofs.IPRA.Foundations.SequenceFlattenInverse (flattenBlock flattenOffset subst_flattenBlock subst_flattenOffset
  flatten_indices flatten_lookup_inverse)
open TerminalBorderingFillings (borderFilling)
open TerminalInterlacingWords (interlacingCount interlacingWords)
open TerminalSourceFamilyStage (borderedBlocks mapBorder map_border_length map_border_at
  bordered_blocks_length bordered_block_at nextFamily subst_borderedBlocks)
open TerminalSourceFamilyTable (tableSize familyAt profile familyTable childAt childTable child_table_at
  restoreRows family_at_succ)

open scoped Fm

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The interlacing branch producing a live next-family entry. -/
def memberBranch (p X Q t : PTm n) : PTm n :=
  flattenBlock (borderedBlocks p X Q) t

/-- The ordinal of that family's child before bordering. -/
def memberChild (p X Q t : PTm n) : PTm n :=
  flattenOffset (borderedBlocks p X Q) t

ipra_subst memberBranch [subst_flattenBlock, subst_borderedBlocks]
ipra_subst memberChild [subst_flattenOffset, subst_borderedBlocks]

theorem next_family_branch_at (p X Q t : PTm n) (ht : Γ ⊢[PRAAx] lt t (length (nextFamily p X Q))) :
    let b := memberBranch p X Q t
    let i := memberChild p X Q t
    Γ ⊢[PRAAx] lt b (interlacingCount p) ⋏ (lt i (length (entry Q b)) ⋏
      (entry (nextFamily p X Q) t ≐ borderFilling p (entry (interlacingWords p) b) X (entry (entry Q b) i))) := by
  intro b i
  have indices := flatten_indices (borderedBlocks p X Q) t ht
  have hb : Γ ⊢[PRAAx] lt b (interlacingCount p) :=
    lt_congr (.eqRefl _) (bordered_blocks_length p X Q) indices.andE₁
  have block := bordered_block_at p X Q b hb
  have len := (congrFst block).eqTrans (map_border_length p (entry (interlacingWords p) b) X (entry Q b))
  have hi : Γ ⊢[PRAAx] lt i (length (entry Q b)) := lt_congr (.eqRefl _) len indices.andE₂.andE₁
  have read := flatten_lookup_inverse (borderedBlocks p X Q) t ht
  exact hb.andI (hi.andI (read.eqTrans ((entry_congr block (.eqRefl _)).eqTrans (map_border_at _ _ _ _ _ hi))))

/-- Every emitted word of a successor table cell comes from an actual
live child at the shortened profile in the previous table. -/
theorem family_at_succ_branch_at (S r c t : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c))) :
    let p := profile S r c
    let T := familyTable S r
    let X := restoreRows S r
    let b := memberBranch p X (childTable T p) t
    let i := memberChild p X (childTable T p) t
    Γ ⊢[PRAAx] lt b (interlacingCount p) ⋏ (lt i (length (childAt T p b)) ⋏
      (entry (familyAt S (succ r) c) t ≐ borderFilling p (entry (interlacingWords p) b) X
        (entry (childAt T p b) i))) := by
  intro p T X b i
  have stage := family_at_succ S r c hc
  have live : Γ ⊢[PRAAx] lt t (length (nextFamily p X (childTable T p))) :=
    lt_congr (.eqRefl _) (congrFst stage) ht
  have read := next_family_branch_at p X (childTable T p) t live
  have child := child_table_at T p b read.andE₁
  have hi := lt_congr (.eqRefl _) (congrFst child) read.andE₂.andE₁
  refine read.andE₁.andI (hi.andI ((entry_congr stage (.eqRefl _)).eqTrans (read.andE₂.andE₂.eqTrans ?_)))
  ipra_congr (borderFilling (var 0) (var 1) (var 2) (var 3) : PTm 4) with
    [.eqRefl p, .eqRefl (entry (interlacingWords p) b), .eqRefl X, entry_congr child (.eqRefl i)]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyBranchLookup
