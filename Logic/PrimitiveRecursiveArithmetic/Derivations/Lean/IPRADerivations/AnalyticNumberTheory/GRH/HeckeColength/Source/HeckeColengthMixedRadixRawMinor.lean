import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthMixedRadixRawMatrix

/-!
# Select columns from the raw-word edge packet

The original columns use the computed raw edge cells. The appended
columns use the scalar identity in the very same packet and basis.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMixedRadixRawMinor

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open HeckeColengthPackedMinor (residuePacket modulus width order matrixWord unitWord
  originalCoordinate identityCoordinate selectedMinor selectedColumn augmented_coordinate_original
    augmented_coordinate_identity selected_minor_coordinate_at)
open HeckeColengthMixedRadixRawMatrix (rawMatrixOrder mixedRadixRawCell mixedRadixRawMatrixWord
  mixedRadixRawPacket mixed_radix_raw_matrix_word_coordinate)

set_option autoImplicit false
set_option maxHeartbeats 360000

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem mixed_radix_raw_packet_fields (P C S : PTm k) :
    let G := mixedRadixRawPacket P C S
    Γ ⊢[PRAAx] (modulus G ≐ modulus P) ⋏ (width G ≐ width P) ⋏ (order G ≐ rawMatrixOrder S) ⋏
      (matrixWord G ≐ mixedRadixRawMatrixWord P C S) ⋏ (unitWord G ≐ unitWord P) := by
  let q := modulus P
  let d := width P
  let m := rawMatrixOrder S
  let W := mixedRadixRawMatrixWord P C S
  let U := unitWord P
  have qd := fst_pair (Γ := Γ) (pairT q d) (pairT m (pairT W U))
  have mwu := snd_pair (Γ := Γ) (pairT q d) (pairT m (pairT W U))
  have wu := (congrSnd mwu).eqTrans (snd_pair m (pairT W U))
  exact .andI ((congrFst qd).eqTrans (fst_pair q d))
    (.andI ((congrSnd qd).eqTrans (snd_pair q d)) (.andI ((congrFst mwu).eqTrans (fst_pair m (pairT W U)))
      (.andI ((congrFst wu).eqTrans (fst_pair W U)) ((congrSnd wu).eqTrans (snd_pair W U)))))

theorem mixed_radix_raw_original_coordinate (P C S i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hd : Γ ⊢[PRAAx] le one (width P))
    (hm : Γ ⊢[PRAAx] le one (rawMatrixOrder S))
    (hi : Γ ⊢[PRAAx] lt i (rawMatrixOrder S)) (hj : Γ ⊢[PRAAx] lt j (rawMatrixOrder S))
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] originalCoordinate (mixedRadixRawPacket P C S) i j l ≐
      rem (entry (mixedRadixRawCell P C S i j) l) (modulus P) := by
  let G := mixedRadixRawPacket P C S
  have fields := mixed_radix_raw_packet_fields (Γ := Γ) P C S
  have hAddr : Γ ⊢[PRAAx] l + width G * (j + order G * i) ≐ l + width P * (j + rawMatrixOrder S * i) :=
    congrAdd (.eqRefl l) (congrMul fields.andE₂.andE₁
      (congrAdd (.eqRefl j) (congrMul fields.andE₂.andE₂.andE₁ (.eqRefl i))))
  have hDigit : Γ ⊢[PRAAx] originalCoordinate G i j l ≐
      digit (modulus P) (mixedRadixRawMatrixWord P C S) (l + width P * (j + rawMatrixOrder S * i)) := by
    unfold originalCoordinate digit
    exact congrAp2 remF (congrAp2 quoF fields.andE₂.andE₂.andE₂.andE₁
      (congrPw fields.andE₁ hAddr)) fields.andE₁
  exact hDigit.eqTrans (mixed_radix_raw_matrix_word_coordinate P C S i j l hq hd hm hi hj hl)

/-- A live selection into the original block reads the actual raw
edge program at the selected class, exponent and Weyl coordinates. -/
theorem mixed_radix_raw_selected_coordinate (P C S v W i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hd : Γ ⊢[PRAAx] le one (width P))
    (hm : Γ ⊢[PRAAx] le one (rawMatrixOrder S))
    (hi : Γ ⊢[PRAAx] lt i (rawMatrixOrder S)) (hj : Γ ⊢[PRAAx] lt j (rawMatrixOrder S))
    (hl : Γ ⊢[PRAAx] lt l (width P))
    (hc : Γ ⊢[PRAAx] lt (selectedColumn (mixedRadixRawPacket P C S) W j) (rawMatrixOrder S)) :
    let G := mixedRadixRawPacket P C S
    Γ ⊢[PRAAx] entry (cell (selectedMinor G v W) i j) l ≐
      rem (entry (mixedRadixRawCell P C S i (selectedColumn G W j)) l) (modulus P) := by
  let G := mixedRadixRawPacket P C S
  have fields := mixed_radix_raw_packet_fields (Γ := Γ) P C S
  have hOrder := fields.andE₂.andE₂.andE₁.eqSymm
  have hWidth := fields.andE₂.andE₁.eqSymm
  have eq := selected_minor_coordinate_at G v W i j l
    (lt_congr (.eqRefl _) hOrder hi) (lt_congr (.eqRefl _) hOrder hj) (lt_congr (.eqRefl _) hWidth hl)
  exact eq.eqTrans ((augmented_coordinate_original G v i (selectedColumn G W j) l
    (lt_congr (.eqRefl _) hOrder hc)).eqTrans
    (mixed_radix_raw_original_coordinate P C S i (selectedColumn G W j) l hq hd hm hi hc hl))

/-- A live selection from the appended block reads the unchanged
scalar identity coordinate, in the same residue word basis. -/
theorem mixed_radix_raw_selected_identity (P C S v W i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (rawMatrixOrder S)) (hj : Γ ⊢[PRAAx] lt j (rawMatrixOrder S))
    (hl : Γ ⊢[PRAAx] lt l (width P))
    (hc : Γ ⊢[PRAAx] le (rawMatrixOrder S) (selectedColumn (mixedRadixRawPacket P C S) W j)) :
    let G := mixedRadixRawPacket P C S
    Γ ⊢[PRAAx] entry (cell (selectedMinor G v W) i j) l ≐ identityCoordinate G v i (selectedColumn G W j) l := by
  let G := mixedRadixRawPacket P C S
  have fields := mixed_radix_raw_packet_fields (Γ := Γ) P C S
  have hOrder := fields.andE₂.andE₂.andE₁.eqSymm
  have hWidth := fields.andE₂.andE₁.eqSymm
  have eq := selected_minor_coordinate_at G v W i j l
    (lt_congr (.eqRefl _) hOrder hi) (lt_congr (.eqRefl _) hOrder hj) (lt_congr (.eqRefl _) hWidth hl)
  have hIdentity : Γ ⊢[PRAAx] le (order G) (selectedColumn G W j) :=
    (le_congr hOrder (.eqRefl _)) hc
  exact eq.eqTrans (augmented_coordinate_identity G v i (selectedColumn G W j) l hIdentity)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMixedRadixRawMinor
