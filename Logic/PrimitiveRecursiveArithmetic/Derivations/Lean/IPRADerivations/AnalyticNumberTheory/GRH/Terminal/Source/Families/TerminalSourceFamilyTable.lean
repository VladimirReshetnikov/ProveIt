import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceHeightWords
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyStage

/-!
# Compute all bounded source families by one primitive recursion

At stage `r`, one table cell stores the filling family for each height
word. Stage `r + 1` removes row ordinal `r` while building a cell. For
each retained exponent it looks up the shortened height word in the
previous stage's table and borders that child family.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyTable

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry entry_congr sequence sequence_length sequence_decode subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length empty subst_empty subst_length)
open TerminalBorderingColumns (inputs columnCount heightBound shorterHeights
  subst_inputs subst_columnCount subst_heightBound subst_shorterHeights)
open TerminalBorderingFillings (borderFilling subst_borderFilling)
open TerminalInterlacingWords (interlacingCount interlacingWords
  subst_interlacingCount subst_interlacingWords)
open TerminalSourceFamilyStage (nextFamily branchStart next_family_at subst_nextFamily)
open TerminalSourceHeightWords (heightSpace decodedHeights heightWord
  subst_heightSpace subst_decodedHeights subst_heightWord)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 240000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The fixed horizon and column count, followed by the row and column colour lists. -/
def shape (L N R C : PTm n) : PTm n := pairT (pairT L N) (pairT R C)

def horizon (S : PTm n) : PTm n := fstT (fstT S)
def columns (S : PTm n) : PTm n := sndT (fstT S)
def rowColours (S : PTm n) : PTm n := fstT (sndT S)
def columnColours (S : PTm n) : PTm n := sndT (sndT S)

ipra_subst shape
ipra_subst horizon [subst_fstT]
ipra_subst columns [subst_fstT]
ipra_subst rowColours [subst_fstT, subst_sndT]
ipra_subst columnColours [subst_fstT, subst_sndT]

def tableSize (S : PTm n) : PTm n := heightSpace (horizon S) (columns S)

def profile (S r c : PTm n) : PTm n :=
  inputs (columnColours S) (decodedHeights (horizon S) (columns S) c)
    (entry (rowColours S) r) (columns S) (horizon S)

ipra_subst tableSize [subst_heightSpace, subst_horizon, subst_columns]
ipra_subst profile [subst_inputs, subst_columnColours, subst_decodedHeights,
  subst_horizon, subst_columns, subst_entry, subst_rowColours]

/-- The previous-table address after applying the named interlacing word. -/
def childAddress (p w : PTm n) : PTm n :=
  heightWord (heightBound p) (columnCount p) (shorterHeights p w)

def childAt (T p b : PTm n) : PTm n :=
  entry T (childAddress p (entry (interlacingWords p) b))

ipra_subst childAddress [subst_heightWord, subst_heightBound, subst_columnCount, subst_shorterHeights]
ipra_subst childAt [subst_entry, subst_childAddress, subst_interlacingWords]

private def childBody : PTm 2 := childAt (fstT (var 1)) (sndT (var 1)) (var 0)

/-- The child blocks are looked up in retained exponent order. -/
def childTable (T p : PTm n) : PTm n :=
  sequence childBody (interlacingCount p) (pairT T p)

ipra_subst childTable [subst_sequence, subst_interlacingCount]

theorem child_table_at (T p b : PTm n) (hb : Γ ⊢[PRAAx] lt b (interlacingCount p)) :
    Γ ⊢[PRAAx] entry (childTable T p) b ≐ childAt T p b := by
  refine (sequence_decode childBody hb (x := pairT T p)).eqTrans ?_
  simp only [childBody, inst2, subst_childAt, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (childAt (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair T p, snd_pair T p, .eqRefl b]

/-- Every column stores the same restored global row ordinal. -/
def restoreRows (S r : PTm n) : PTm n := sequence (var 1) (columns S) r

theorem restore_rows_at (S r j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] entry (restoreRows S r) j ≐ r := by
  simpa [restoreRows, inst2] using sequence_decode (var 1) (x := r) hj

ipra_subst restoreRows [subst_sequence, subst_columns]

def stageCell (S r T c : PTm n) : PTm n :=
  let p := profile S r c
  nextFamily p (restoreRows S r) (childTable T p)

ipra_subst stageCell [subst_nextFamily, subst_profile, subst_restoreRows, subst_childTable]

private def stageBody : PTm 2 :=
  stageCell (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def stageTable (S r T : PTm n) : PTm n :=
  sequence stageBody (tableSize S) (pairT S (pairT r T))

ipra_subst stageTable [subst_sequence, subst_tableSize]

theorem stage_table_at (S r T c : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S)) :
    Γ ⊢[PRAAx] entry (stageTable S r T) c ≐ stageCell S r T c := by
  refine (sequence_decode stageBody hc (x := pairT S (pairT r T))).eqTrans ?_
  simp only [stageBody, inst2, subst_stageCell, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have t := snd_pair (Γ := Γ) S (pairT r T)
  ipra_congr (stageCell (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair S (pairT r T), t.fstE, t.sndE, .eqRefl c]

def emptyFilling (S : PTm n) : PTm n := sequence empty (columns S) zero

/-- At row count zero, profile zero has one empty filling and the other profiles have none. -/
def seedCell (S c : PTm n) : PTm n := sequence (var 1) (eqb c zero) (emptyFilling S)

private def seedBody : PTm 2 := seedCell (var 1) (var 0)

def seedTable (S : PTm n) : PTm n := sequence seedBody (tableSize S) S

ipra_subst emptyFilling [subst_sequence, subst_empty, subst_columns]
ipra_subst seedCell [subst_sequence, subst_emptyFilling]
ipra_subst seedTable [subst_sequence, subst_tableSize]

theorem seed_table_at (S c : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S)) :
    Γ ⊢[PRAAx] entry (seedTable S) c ≐ seedCell S c := by
  simpa only [seedTable, seedBody, inst2, subst_seedCell, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one] using sequence_decode seedBody (x := S) hc

theorem seed_cell_length (S c : PTm n) :
    Γ ⊢[PRAAx] length (seedCell S c) ≐ eqb c zero :=
  sequence_length _ _ _

theorem seed_cell_at (S c i : PTm n) (hi : Γ ⊢[PRAAx] lt i (eqb c zero)) :
    Γ ⊢[PRAAx] entry (seedCell S c) i ≐ emptyFilling S := by
  simpa [seedCell, inst2] using sequence_decode (var 1) (x := emptyFilling S) hi

private def familyRec : PR 2 := rec2 (seedTable (var 0)) (stageTable (var 2) (var 0) (var 1))

/-- One primitive recursion builds the complete family table at the requested row count. -/
def familyTable (S r : PTm n) : PTm n := ap2 familyRec r S

ipra_subst familyTable [subst_ap2]

theorem family_table_zero (S : PTm n) : Γ ⊢[PRAAx] familyTable S zero ≐ seedTable S := by
  simpa only [familyTable, familyRec, subst_seedTable, Syn.subst_var, Matrix.cons_val_zero] using
    rec2_zero (Γ := Γ) (seedTable (var 0)) (stageTable (var 2) (var 0) (var 1)) S

theorem family_table_succ (S r : PTm n) :
    Γ ⊢[PRAAx] familyTable S (succ r) ≐ stageTable S r (familyTable S r) := by
  simpa only [familyTable, familyRec, subst_stageTable, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
    rec2_succ (Γ := Γ) (seedTable (var 0)) (stageTable (var 2) (var 0) (var 1)) r S

/-- Every row stage has precisely the same bounded height address space. -/
theorem family_table_length (S r : PTm n) :
    Γ ⊢[PRAAx] length (familyTable S r) ≐ tableSize S := by
  refine .orE (zero_or_succ r) ?_ ?_
  · have eq : (r ≐ zero) :: Γ ⊢[PRAAx] familyTable S r ≐ familyTable S zero := by
      ipra_congr (familyTable (var 0) (var 1) : PTm 2) with [.eqRefl S, Prf.hyp0]
    exact (congrFst (eq.eqTrans (family_table_zero S))).eqTrans (sequence_length _ _ _)
  · have eq : (r ≐ succ (pred r)) :: Γ ⊢[PRAAx] familyTable S r ≐ familyTable S (succ (pred r)) := by
      ipra_congr (familyTable (var 0) (var 1) : PTm 2) with [.eqRefl S, Prf.hyp0]
    exact (congrFst (eq.eqTrans (family_table_succ S (pred r)))).eqTrans (sequence_length _ _ _)

/-- Read the computed family at the actual bounded height ordinal. -/
def familyAt (S r c : PTm n) : PTm n := entry (familyTable S r) c

theorem family_at_zero (S c : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S)) :
    Γ ⊢[PRAAx] familyAt S zero c ≐ seedCell S c :=
  (entry_congr (family_table_zero S) (.eqRefl _)).eqTrans (seed_table_at S c hc)

theorem family_at_succ (S r c : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S)) :
    Γ ⊢[PRAAx] familyAt S (succ r) c ≐ stageCell S r (familyTable S r) c :=
  (entry_congr (family_table_succ S r) (.eqRefl _)).eqTrans (stage_table_at S r (familyTable S r) c hc)

/-- The next family reads a lifted child from the previous computed
table at the address of the shortened height profile. -/
theorem family_at_succ_lift (S r c b i : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (hb : Γ ⊢[PRAAx] lt b (interlacingCount (profile S r c)))
    (hi : Γ ⊢[PRAAx] lt i (length (childAt (familyTable S r) (profile S r c) b))) :
    let p := profile S r c
    let T := familyTable S r
    let X := restoreRows S r
    Γ ⊢[PRAAx] entry (familyAt S (succ r) c) (branchStart p X (childTable T p) b + i) ≐
      borderFilling p (entry (interlacingWords p) b) X (entry (childAt T p b) i) := by
  let p := profile S r c
  let T := familyTable S r
  let X := restoreRows S r
  have child := child_table_at T p b hb
  have child_bound := lt_congr (.eqRefl _) (congrFst child).eqSymm hi
  refine (entry_congr (family_at_succ S r c hc) (.eqRefl _)).eqTrans
    ((next_family_at p X (childTable T p) b i hb child_bound).eqTrans ?_)
  ipra_congr (borderFilling (var 0) (var 1) (var 2) (var 3) : PTm 4) with
    [.eqRefl p, .eqRefl (entry (interlacingWords p) b), .eqRefl X, entry_congr child (.eqRefl i)]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyTable
