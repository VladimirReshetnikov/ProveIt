import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyTable

/-! # Addresses stay inside the previous source table -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyTableBounds

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr subst_entry)
open TerminalBorderingColumns (inputs columnCount heightAt heightBound removed shorterHeight shorterHeights
  input_column_count input_height_at input_height_bound shorter_height_at shorter_height_balance
  subst_inputs subst_columnCount subst_heightAt subst_heightBound subst_shorterHeights)
open TerminalSourceFamilyTable (horizon columns columnColours rowColours tableSize profile childAddress)
open TerminalSourceHeightWords (boundedHeights heightRadix heightSpace heightWord decodedHeights
  bounded_height_at decoded_heights_bounded height_word_bound height_decode_pack subst_decodedHeights
  subst_boundedHeights subst_heightRadix subst_heightSpace subst_heightWord)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 200000

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shortened_profile_bounded (L N C H t w : PTm n)
    (h : Γ ⊢[PRAAx] boundedHeights L N H) :
    Γ ⊢[PRAAx] boundedHeights L N (shorterHeights (inputs C H t N L) w) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let p := inputs (Syn.shift C) (Syn.shift H) (Syn.shift t) (Syn.shift N) (Syn.shift L)
  let j : PTm (n + 1) := var 0
  let W := Syn.shift w
  have hs : Γ.map Fm.shift ⊢[PRAAx] boundedHeights (Syn.shift L) (Syn.shift N) (Syn.shift H) := by
    simpa only [Fm.shift, Syn.shift, subst_boundedHeights] using h.shift
  have col : Δ ⊢[PRAAx] lt j (columnCount p) :=
    lt_congr (.eqRefl _) (input_column_count _ _ _ _ _).eqSymm Prf.hyp0
  have oldBound : Δ ⊢[PRAAx] lt (heightAt p j) (heightRadix (Syn.shift L)) :=
    lt_congr (input_height_at _ _ _ _ _ _).eqSymm (.eqRefl _)
      (bounded_height_at _ _ _ _ hs.wk Prf.hyp0)
  have newLe : Δ ⊢[PRAAx] le (shorterHeight p W j) (heightAt p j) :=
    le_congr (.eqRefl _) (shorter_height_balance p W j) (le_add_right _ _)
  have newBound := lt_congr (shorter_height_at p W j col).eqSymm (.eqRefl _)
    (lt_of_le_of_lt newLe oldBound)
  simpa only [Δ, p, W, j, Syn.shift, subst_inputs, subst_shorterHeights] using newBound

theorem shortened_profile_address (L N C H t w : PTm n)
    (h : Γ ⊢[PRAAx] boundedHeights L N H) :
    Γ ⊢[PRAAx] lt (childAddress (inputs C H t N L) w) (heightSpace L N) := by
  let p := inputs C H t N L
  have bound := height_word_bound L N (shorterHeights p w) (shortened_profile_bounded L N C H t w h)
  refine lt_congr ?_ (.eqRefl _) bound
  unfold childAddress
  ipra_congr (heightWord (var 0) (var 1) (var 2) : PTm 3) with
    [(input_height_bound C H t N L).eqSymm, (input_column_count C H t N L).eqSymm, .eqRefl _]

/-- Every stage child, including the corner horizon zero, addresses a
cell of the same finite table as its parent. -/
theorem child_address_bounded (S r c w : PTm n) :
    Γ ⊢[PRAAx] lt (childAddress (profile S r c) w) (tableSize S) :=
  shortened_profile_address (horizon S) (columns S) (columnColours S)
    (decodedHeights (horizon S) (columns S) c) (entry (rowColours S) r) w
    (decoded_heights_bounded (horizon S) (columns S) c)

/-- Decoding the child address gives the precise shortened height at
each original column position. -/
theorem child_address_height_at (S r c w j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] entry (decodedHeights (horizon S) (columns S) (childAddress (profile S r c) w)) j
      ≐ entry (shorterHeights (profile S r c) w) j := by
  let L := horizon S
  let N := columns S
  let C := columnColours S
  let H := decodedHeights L N c
  let t := entry (rowColours S) r
  let p := profile S r c
  have address : Γ ⊢[PRAAx] childAddress p w ≐ heightWord L N (shorterHeights p w) := by
    unfold childAddress
    have hL : Γ ⊢[PRAAx] heightBound p ≐ L := input_height_bound C H t N L
    have hN : Γ ⊢[PRAAx] columnCount p ≐ N := input_column_count C H t N L
    ipra_congr (heightWord (var 0) (var 1) (var 2) : PTm 3) with [hL, hN, .eqRefl _]
  have eq : Γ ⊢[PRAAx] decodedHeights L N (childAddress p w) ≐
      decodedHeights L N (heightWord L N (shorterHeights p w)) := by
    ipra_congr (decodedHeights (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl L, .eqRefl N, address]
  exact (entry_congr eq (.eqRefl _)).eqTrans (height_decode_pack L N (shorterHeights p w) j
    (shortened_profile_bounded L N C H t w (decoded_heights_bounded L N c)) hj)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyTableBounds
