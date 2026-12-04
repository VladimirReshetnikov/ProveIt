import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthMixedRadixRawEdge
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthMatrixWord

/-!
# Form the original packed matrix directly from its raw residue word

The matrix orders the class, retained exponent, and Weyl index, with
the Weyl index varying fastest. The origin map depends only on the
row class and the outgoing edge.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMixedRadixRawMatrix

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_lt pair_fst pair_snd)
open HeckeColengthPackedMinor (modulus width residuePacket subst_residuePacket unitWord)
open HeckeColengthMatrixWord (matrixWord subst_matrixWord matrix_word_lt matrix_word_digit)
open HeckeColengthExponentWords (exponentCount)
open HeckeColengthMixedRadixRawEdge (edgeEntryFromMixedRadixRawWord subst_edgeEntryFromMixedRadixRawWord)

set_option autoImplicit false
set_option maxHeartbeats 440000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- One native raw word, the class-to-origin rows, the retained
exponent specification, and the original sizes and depth parameters. -/
def rawMatrixInput (Q E O X H prime cut initial W : PTm k) : PTm k :=
  pairT (pairT (pairT Q E) (pairT O (pairT X H))) (pairT (pairT prime cut) (pairT initial W))

ipra_subst rawMatrixInput [subst_pairT]

private abbrev exponents (S : PTm k) : PTm k := fstT (fstT (fstT S))
private abbrev edgeCount (S : PTm k) : PTm k := sndT (fstT (fstT S))
private abbrev origins (S : PTm k) : PTm k := fstT (sndT (fstT S))
private abbrev classCount (S : PTm k) : PTm k := fstT (sndT (sndT (fstT S)))
private abbrev weylCount (S : PTm k) : PTm k := sndT (sndT (sndT (fstT S)))
private abbrev prime (S : PTm k) : PTm k := fstT (fstT (sndT S))
private abbrev cut (S : PTm k) : PTm k := sndT (fstT (sndT S))
private abbrev initial (S : PTm k) : PTm k := fstT (sndT (sndT S))
private abbrev rawWord (S : PTm k) : PTm k := sndT (sndT (sndT S))

/-- The original matrix order under the retained exponent enumeration. -/
def rawMatrixOrder (S : PTm k) : PTm k :=
  classCount S * exponentCount (exponents S) * weylCount S

ipra_subst rawMatrixOrder [subst_fstT, subst_sndT]

/-- The matrix ordinal whose three coordinates have the original
class, retained exponent, and Weyl roles. -/
def rawMatrixOrdinal (S x a i : PTm k) : PTm k :=
  (x * exponentCount (exponents S) + a) * weylCount S + i

ipra_subst rawMatrixOrdinal [subst_fstT, subst_sndT]

private def classIndex (S z : PTm k) : PTm k :=
  quo (quo z (weylCount S)) (exponentCount (exponents S))

ipra_subst classIndex [quo, subst_fstT, subst_sndT]

private def exponentIndex (S z : PTm k) : PTm k :=
  rem (quo z (weylCount S)) (exponentCount (exponents S))

ipra_subst exponentIndex [rem, quo, subst_fstT, subst_sndT]

private def weylIndex (S z : PTm k) : PTm k := rem z (weylCount S)

ipra_subst weylIndex [rem, subst_fstT, subst_sndT]

/-- Compute the chosen cell using the retained exponent and Weyl
coordinates decoded directly from its row and column ordinals. -/
def mixedRadixRawCell (P C S row col : PTm k) : PTm k :=
  edgeEntryFromMixedRadixRawWord P C (exponents S) (edgeCount S)
    (entry (origins S) (classIndex S row)) (classCount S) (classIndex S row) (classIndex S col)
    (weylCount S) (weylIndex S row) (weylIndex S col) (prime S) (cut S) (initial S) (rawWord S)
    (exponentIndex S row) (exponentIndex S col)

ipra_subst mixedRadixRawCell [subst_edgeEntryFromMixedRadixRawWord, subst_entry, subst_classIndex,
  subst_exponentIndex, subst_weylIndex, subst_fstT, subst_sndT]

/-- Original live triples give live row-major matrix indices. -/
theorem raw_matrix_ordinal_lt (S x a i : PTm k) (hx : Γ ⊢[PRAAx] lt x (classCount S))
    (ha : Γ ⊢[PRAAx] lt a (exponentCount (exponents S))) (hi : Γ ⊢[PRAAx] lt i (weylCount S)) :
    Γ ⊢[PRAAx] lt (rawMatrixOrdinal S x a i) (rawMatrixOrder S) :=
  pair_lt (pair_lt hx ha) hi

private theorem raw_matrix_ordinal_fields (S x a i : PTm k)
    (hH : Γ ⊢[PRAAx] le one (weylCount S))
    (hA : Γ ⊢[PRAAx] le one (exponentCount (exponents S)))
    (ha : Γ ⊢[PRAAx] lt a (exponentCount (exponents S))) (hi : Γ ⊢[PRAAx] lt i (weylCount S)) :
    let z := rawMatrixOrdinal S x a i
    Γ ⊢[PRAAx] (classIndex S z ≐ x) ⋏ (exponentIndex S z ≐ a) ⋏ (weylIndex S z ≐ i) := by
  let z := rawMatrixOrdinal S x a i
  have hz : Γ ⊢[PRAAx] quo z (weylCount S) ≐ x * exponentCount (exponents S) + a :=
    pair_fst (Common.pos_of_one_le hH) hi
  have hClass := (congrAp2 quoF hz (.eqRefl (exponentCount (exponents S)))).eqTrans
    (pair_fst (Common.pos_of_one_le hA) ha)
  have hExponent := (congrAp2 remF hz (.eqRefl (exponentCount (exponents S)))).eqTrans
    (pair_snd (Common.pos_of_one_le hA) ha)
  exact .andI hClass (.andI hExponent (pair_snd (Common.pos_of_one_le hH) hi))

/-- At the original triples, the matrix program is the raw edge
program with the exact source origin, transition, and letter inputs. -/
theorem mixed_radix_raw_cell_at (P C S x y a b i j : PTm k)
    (hH : Γ ⊢[PRAAx] le one (weylCount S))
    (hA : Γ ⊢[PRAAx] le one (exponentCount (exponents S)))
    (ha : Γ ⊢[PRAAx] lt a (exponentCount (exponents S)))
    (hb : Γ ⊢[PRAAx] lt b (exponentCount (exponents S)))
    (hi : Γ ⊢[PRAAx] lt i (weylCount S)) (hj : Γ ⊢[PRAAx] lt j (weylCount S)) :
    Γ ⊢[PRAAx] mixedRadixRawCell P C S (rawMatrixOrdinal S x a i) (rawMatrixOrdinal S y b j) ≐
      edgeEntryFromMixedRadixRawWord P C (exponents S) (edgeCount S) (entry (origins S) x)
        (classCount S) x y (weylCount S) i j (prime S) (cut S) (initial S) (rawWord S) a b := by
  have row := raw_matrix_ordinal_fields S x a i hH hA ha hi
  have col := raw_matrix_ordinal_fields S y b j hH hA hb hj
  unfold mixedRadixRawCell
  ipra_congr (edgeEntryFromMixedRadixRawWord (var 0) (var 1) (exponents (var 2))
      (edgeCount (var 2)) (entry (origins (var 2)) (var 3)) (classCount (var 2)) (var 3) (var 4)
      (weylCount (var 2)) (var 5) (var 6) (prime (var 2)) (cut (var 2)) (initial (var 2))
      (rawWord (var 2)) (var 7) (var 8) : PTm 9)
    with [.eqRefl P, .eqRefl C, .eqRefl S, row.andE₁, col.andE₁,
      row.andE₂.andE₂, col.andE₂.andE₂, row.andE₂.andE₁, col.andE₂.andE₁]

private def matrixData (P C S : PTm k) : PTm k := pairT (pairT P C) S

ipra_subst matrixData [subst_pairT]

private def matrixBody : PTm 3 :=
  mixedRadixRawCell (fstT (fstT (var 2))) (sndT (fstT (var 2))) (sndT (var 2)) (var 0) (var 1)

private theorem matrix_body_at (P C S i j : PTm k) :
    Γ ⊢[PRAAx] inst3 matrixBody i j (matrixData P C S) ≐ mixedRadixRawCell P C S i j := by
  simp only [matrixBody, matrixData, inst3, subst_mixedRadixRawCell, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have pc := fst_pair (Γ := Γ) (pairT P C) S
  ipra_congr (mixedRadixRawCell (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst pc).eqTrans (fst_pair P C), (congrSnd pc).eqTrans (snd_pair P C),
      snd_pair (pairT P C) S, .eqRefl i, .eqRefl j]

/-- Form the original matrix word with its determined matrix order
and the basis index varying fastest. -/
def mixedRadixRawMatrixWord (P C S : PTm k) : PTm k :=
  matrixWord matrixBody (modulus P) (width P) (rawMatrixOrder S) (matrixData P C S)

ipra_subst mixedRadixRawMatrixWord [subst_matrixWord, subst_matrixData, subst_rawMatrixOrder, subst_fstT, subst_sndT]

theorem mixed_radix_raw_matrix_word_lt (P C S : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) :
    Γ ⊢[PRAAx] lt (mixedRadixRawMatrixWord P C S)
      (pw (modulus P) (rawMatrixOrder S * rawMatrixOrder S * width P)) :=
  matrix_word_lt _ _ _ _ _ hq

/-- The live packed coordinate reads the actual computed edge cell. -/
theorem mixed_radix_raw_matrix_word_coordinate (P C S i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hd : Γ ⊢[PRAAx] le one (width P))
    (hm : Γ ⊢[PRAAx] le one (rawMatrixOrder S))
    (hi : Γ ⊢[PRAAx] lt i (rawMatrixOrder S)) (hj : Γ ⊢[PRAAx] lt j (rawMatrixOrder S))
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] digit (modulus P) (mixedRadixRawMatrixWord P C S)
      (l + width P * (j + rawMatrixOrder S * i)) ≐
        rem (entry (mixedRadixRawCell P C S i j) l) (modulus P) :=
  (matrix_word_digit matrixBody _ _ _ _ i j l hq hd hm hi hj hl).eqTrans
    (congrAp2 remF (entry_congr (matrix_body_at P C S i j) (.eqRefl l)) (.eqRefl _))

/-- Use the computed matrix word and determined matrix order in the
packet consumed by the original minor-selection and determinant code. -/
def mixedRadixRawPacket (P C S : PTm k) : PTm k :=
  residuePacket (modulus P) (width P) (rawMatrixOrder S) (mixedRadixRawMatrixWord P C S) (unitWord P)

ipra_subst mixedRadixRawPacket [subst_residuePacket, subst_rawMatrixOrder, subst_mixedRadixRawMatrixWord,
  subst_fstT, subst_sndT]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMixedRadixRawMatrix
