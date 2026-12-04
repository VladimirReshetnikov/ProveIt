import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthGeneratedMatrix

/-!
# Feed the generated edge word to the same selected-minor decoder

The residue packet keeps its modulus, basis width, matrix order and
unit word. Its matrix word is the lower-input edge computation.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthGeneratedMinor

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open HeckeColengthPackedMinor (residuePacket subst_residuePacket modulus width order matrixWord unitWord
  originalCoordinate selectedMinor selectedColumn augmented_coordinate_original selected_minor_coordinate_at)
open HeckeColengthGeneratedMatrix (computedEdgeWord subst_computedEdgeWord sourceCell computed_edge_word_coordinate)

set_option autoImplicit false
set_option maxHeartbeats 260000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Reuse the original packet parameters and replace the input matrix
word by the generated one. -/
def generatedPacket (P C H : PTm k) : PTm k :=
  residuePacket (modulus P) (width P) (order P) (computedEdgeWord P C H) (unitWord P)

ipra_subst generatedPacket [subst_residuePacket, subst_computedEdgeWord, subst_fstT, subst_sndT]

/-- The actual generated packet preserves its residue parameters and
exposes the computed word in the field consumed by the decoder. -/
theorem generated_packet_fields (P C H : PTm k) :
    let G := generatedPacket P C H
    Γ ⊢[PRAAx] (modulus G ≐ modulus P) ⋏ (width G ≐ width P) ⋏ (order G ≐ order P) ⋏
      (matrixWord G ≐ computedEdgeWord P C H) ⋏ (unitWord G ≐ unitWord P) := by
  let q := modulus P
  let d := width P
  let m := order P
  let W := computedEdgeWord P C H
  let U := unitWord P
  have qd := fst_pair (Γ := Γ) (pairT q d) (pairT m (pairT W U))
  have mwu := snd_pair (Γ := Γ) (pairT q d) (pairT m (pairT W U))
  have wu := (congrSnd mwu).eqTrans (snd_pair m (pairT W U))
  exact .andI ((congrFst qd).eqTrans (fst_pair q d))
    (.andI ((congrSnd qd).eqTrans (snd_pair q d)) (.andI ((congrFst mwu).eqTrans (fst_pair m (pairT W U)))
      (.andI ((congrFst wu).eqTrans (fst_pair W U)) ((congrSnd wu).eqTrans (snd_pair W U)))))

/-- Looking up an original column reads the same computed residue. -/
theorem generated_original_coordinate_at (P C H i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hd : Γ ⊢[PRAAx] le one (width P))
    (hm : Γ ⊢[PRAAx] le one (order P))
    (hi : Γ ⊢[PRAAx] lt i (order P)) (hj : Γ ⊢[PRAAx] lt j (order P))
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] originalCoordinate (generatedPacket P C H) i j l ≐
      rem (entry (sourceCell P C H i j) l) (modulus P) := by
  let G := generatedPacket P C H
  have fields := generated_packet_fields (Γ := Γ) P C H
  have hAddr : Γ ⊢[PRAAx] l + width G * (j + order G * i) ≐ l + width P * (j + order P * i) :=
    congrAdd (.eqRefl l) (congrMul fields.andE₂.andE₁
      (congrAdd (.eqRefl j) (congrMul fields.andE₂.andE₂.andE₁ (.eqRefl i))))
  have hDigit : Γ ⊢[PRAAx] originalCoordinate G i j l ≐
      digit (modulus P) (computedEdgeWord P C H) (l + width P * (j + order P * i)) := by
    unfold originalCoordinate digit
    exact congrAp2 remF (congrAp2 quoF fields.andE₂.andE₂.andE₂.andE₁ (congrPw fields.andE₁ hAddr)) fields.andE₁
  exact hDigit.eqTrans (computed_edge_word_coordinate P C H i j l hq hd hm hi hj hl)

/-- For a selector pointing into the original block, the actual
selected-minor decoder reads the generated source entry. -/
theorem generated_selected_minor_coordinate (P C H v W i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hd : Γ ⊢[PRAAx] le one (width P))
    (hm : Γ ⊢[PRAAx] le one (order P))
    (hi : Γ ⊢[PRAAx] lt i (order P)) (hj : Γ ⊢[PRAAx] lt j (order P))
    (hl : Γ ⊢[PRAAx] lt l (width P))
    (hc : Γ ⊢[PRAAx] lt (selectedColumn (generatedPacket P C H) W j) (order P)) :
    let G := generatedPacket P C H
    Γ ⊢[PRAAx] entry (cell (selectedMinor G v W) i j) l ≐
      rem (entry (sourceCell P C H i (selectedColumn G W j)) l) (modulus P) := by
  let G := generatedPacket P C H
  have fields := generated_packet_fields (Γ := Γ) P C H
  have hOrder := fields.andE₂.andE₂.andE₁.eqSymm
  have hWidth := fields.andE₂.andE₁.eqSymm
  have eq := selected_minor_coordinate_at G v W i j l
    (lt_congr (.eqRefl _) hOrder hi) (lt_congr (.eqRefl _) hOrder hj) (lt_congr (.eqRefl _) hWidth hl)
  exact eq.eqTrans ((augmented_coordinate_original G v i (selectedColumn G W j) l
    (lt_congr (.eqRefl _) hOrder hc)).eqTrans
    (generated_original_coordinate_at P C H i (selectedColumn G W j) l hq hd hm hi hc hl))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthGeneratedMinor
