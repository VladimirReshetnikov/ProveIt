import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageDualReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageCandidateReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitLabelReading

/-! The literal tested residue vanishes exactly when the corresponding
padded source integer minor is divisible at the actual precision. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageCandidateSource

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val val_dvd)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthAverageCandidateReading (average_orbit_candidate_det_reads)
open HeckeColengthAverageComputedTrace (orbitTraceScalarPacket orbit_trace_scalar_packet_fields orbitTraceWorkingPrecision)
open HeckeColengthAverageDualMatrix (monomialDualMatrix)
open HeckeColengthAverageDualReading (tensorOrbitBit average_dual_cell_matches_source)
open HeckeColengthAverageMomentWeight (momentProfile momentWeight)
open HeckeColengthAverageMonomialReading (MomentMonomials momentMonomialEquiv)
open HeckeColengthAverageOrbitGenerators (orbitGeneratorMatrix)
open HeckeColengthAverageOrbitLabelReading (orbitRowLabel orbitColumnLabel average_orbit_generator_matches_source)
open HeckeColengthAverageOrbitMinorSearch (orbitMinorCandidateDet orbitMinorRows orbitMinorColumns orbitMinorSearchBound
  orbitMinorSearch)
open HeckeColengthAverageOrbitRankSearch (orbitRank orbitRankOffset orbit_rank_of_nonzero_candidate
  orbit_rank_selected_nonzero)
open HeckeColengthAverageScalarDetReading (average_scalar_modulus_reads average_scalar_unit_reads scalarTraceMatrix
  average_scalar_cramer_reads average_scalar_rectangular_product_reads)
open HeckeColengthAverageSelectedTrace (packOrbitGenerators selectOrbitMinor pack_orbit_generators_at select_orbit_minor_at
  selectedAverageTraceNumerator)
open HeckeColengthExponentWords (exponentCount)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect)
open HeckeColengthResidueSums (scalarVector scalar_vector_at)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueDeterminant (residueDeterminant residue_determinant_coordinate_reduced)
open HeckeColengthSelectedDeterminant (read_residue_word_vector_at)
open RuntimeDeterminantPermutationReading (digits_of_list eval_entry)
open StandardArithmetic (eval_pw eval_mul eval_quo eval_rem holds_le holds_lt eval_eq_single)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ}

private theorem rowCount_pos (K d : PTm k) (e : Fin k → ℕ) (hK : 1 < termValue K e) :
    0 < termValue (pw K d) e := by
  rw [eval_pw]
  exact Nat.pow_pos (by omega)

private theorem columnCount_pos (K d : PTm k) (e : Fin k → ℕ) (hK : 1 < termValue K e) :
    0 < termValue (pw K d * exponentCount (momentProfile K d)) e := by
  let z : Fin (termValue K e) × Fin (termValue K e) := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let γ : MomentMonomials (termValue K e) (termValue d e) :=
    ⟨Finsupp.single z (termValue d e), by simp [Finset.mem_finsuppAntidiag, Finsupp.single_apply]⟩
  let i := (momentMonomialEquiv K d e).symm γ
  rw [eval_mul]
  exact Nat.mul_pos (rowCount_pos K d e hK) (Nat.zero_lt_of_lt i.isLt)

private def rowRead (K d n w : PTm k) (e : Fin k → ℕ) (hK : 1 < termValue K e)
    (i : Fin (termValue n e)) : Fin (termValue (pw K d) e) :=
  ⟨termValue (entry (orbitMinorRows K d n w) (num i.val)) e, by
    let s := pw K d
    have pos := rowCount_pos K d e hK
    have read := read_residue_word_vector_at s n (rem w (pw s n)) e pos i
    change termValue (entry (orbitMinorRows K d n w) (num i.val)) e = _ at read
    rw [read]
    exact Nat.mod_lt _ pos⟩

private def columnRead (K d n w : PTm k) (e : Fin k → ℕ) (hK : 1 < termValue K e)
    (j : Fin (termValue n e)) : Fin (termValue (pw K d * exponentCount (momentProfile K d)) e) :=
  ⟨termValue (entry (orbitMinorColumns K d n w) (num j.val)) e, by
    let s := pw K d
    let u := s * exponentCount (momentProfile K d)
    have pos := columnCount_pos K d e hK
    have read := read_residue_word_vector_at u n (quo w (pw s n)) e pos j
    change termValue (entry (orbitMinorColumns K d n w) (num j.val)) e = _ at read
    rw [read]
    exact Nat.mod_lt _ pos⟩

private noncomputable def paddedOrbitCell (K d a r t : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue d e) → Fin (termValue K e))
    (col : (Fin (termValue d e) → Fin (termValue K e)) × MomentMonomials (termValue K e) (termValue d e)) : ℤ :=
  let K' := termValue K e
  let d' := termValue d e
  let j := col.1
  let γ := col.2.val
  let τ (b : Fin K') : ℕ := if b.val < termValue r e then 0 else 1
  let ρ (b : Fin K') : ℤ := (if b.val = termValue r e then 1 else 0) - (if b.val = termValue a e then 1 else 0)
  if (termValue t e : ℤ) < ∑ l : Fin d', ρ (j l) ∧
    (∀ z, (∑ l : Fin d', Finsupp.single (j l, i l) (1 : ℕ)) z = γ z) ∧
    (∀ l : Fin d', τ (i l) = τ (j l)) then 1 else 0

/-- The original padded integer minor at specified source row and column labels. -/
noncomputable def paddedOrbitMinorFromLabels (K d a r t n : PTm k) (e : Fin k → ℕ)
    (rows : Fin (termValue n e) → Fin (termValue d e) → Fin (termValue K e))
    (cols : Fin (termValue n e) → (Fin (termValue d e) → Fin (termValue K e)) ×
      MomentMonomials (termValue K e) (termValue d e)) : Matrix (Fin (termValue n e)) (Fin (termValue n e)) ℤ := fun i j =>
  paddedOrbitCell K d a r t e (rows i) (cols j)

/-- The original integer padded minor on the actual tested row and
column words, in their exact tensor and monomial labels. -/
noncomputable def decodedPaddedOrbitMinor (K d a r t n w : PTm k) (e : Fin k → ℕ) (hK : 1 < termValue K e) :
    Matrix (Fin (termValue n e)) (Fin (termValue n e)) ℤ :=
  paddedOrbitMinorFromLabels K d a r t n e (fun i => orbitRowLabel K d e hK (rowRead K d n w e hK i))
    (fun j => orbitColumnLabel K d e hK (columnRead K d n w e hK j))

private theorem scalar_modulus_gt_one (p K d c : PTm k) (e : Fin k → ℕ) (hp : 1 < termValue p e) :
    1 < termValue (modulus (orbitTraceScalarPacket p K d c)) e := by
  rw [average_scalar_modulus_reads]
  exact (Nat.succ_le_succ (Nat.zero_le _)).trans_lt (Nat.lt_pow_self hp)

private theorem candidate_residue_lt (p K d a r t c n w : PTm k) (e : Fin k → ℕ) (hp : 1 < termValue p e) :
    let R := orbitTraceScalarPacket p K d c
    termValue (orbitMinorCandidateDet R one K d a r t n w) e < termValue (modulus R) e := by
  intro R
  let q := modulus R
  let D := width R
  let s := pw K d
  let u := s * exponentCount (momentProfile K d)
  let G := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) s u
  let A := selectOrbitMinor G (orbitMinorRows K d n w) (orbitMinorColumns K d n w) n
  let X := entry (residueDeterminant q (productTable R one) D (unitVector R) A n) zero
  have hq : 1 < termValue q e := scalar_modulus_gt_one p K d c e hp
  have hD : termValue D e = 1 :=
    (StandardArithmetic.eval_eq e (orbit_trace_scalar_packet_fields (Γ := []) p K d c).andE₂.andE₁).trans (eval_numeral 1 e)
  have formal : ([] : List (Fm PTm k)) ⊢[PRAAx] le one q ⟶ lt zero D ⟶ rem X q ≐ X :=
    .impI (.impI (residue_determinant_coordinate_reduced q (productTable R one) D (unitVector R) A n zero Prf.hyp1 Prf.hyp0))
  have equality : termValue (rem X q) e = termValue X e :=
    naturalTerms_sound formal e (by simp)
      ((holds_le one q e).2 (by rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e]; omega))
      ((holds_lt zero D e).2 (by rw [show termValue (zero : PTm k) e = 0 from rfl, hD]; decide))
  have positive : 0 < termValue q e := by omega
  rw [eval_rem _ _ e positive] at equality
  change termValue X e < termValue q e
  rw [← equality]
  exact Nat.mod_lt _ positive

/-- The determinant tested by the bounded search reduces the original
signed integer determinant at the common scalar working precision. -/
theorem average_orbit_candidate_matches_integer (p K d a r t c n w : PTm k) (e : Fin k → ℕ)
    (hp : 1 < termValue p e) (hK : 1 < termValue K e) :
    let R := orbitTraceScalarPacket p K d c
    let q := termValue (modulus R) e
    let F := ZMod q
    (termValue (orbitMinorCandidateDet R one K d a r t n w) e : F) =
      ((decodedPaddedOrbitMinor K d a r t n w e hK).det : F) := by
  intro R q F
  let rows := orbitMinorRows K d n w
  let cols := orbitMinorColumns K d n w
  let G := orbitGeneratorMatrix K d a r t
  let X := termValue (orbitMinorCandidateDet R one K d a r t n w) e
  let A := decodedPaddedOrbitMinor K d a r t n w e hK
  let M : Matrix (Fin (termValue n e)) (Fin (termValue n e)) F := fun i j =>
    (termValue (cell G (entry rows (num i.val)) (entry cols (num j.val))) e : F)
  have read := average_orbit_candidate_det_reads p K d a r t c n w e
    (rowCount_pos K d e hK) (columnCount_pos K d e hK) (scalar_modulus_gt_one p K d c e hp)
  change (X : F) = M.det at read
  have same : M = (Int.castRingHom F).mapMatrix A := by
    ext i j
    have value := average_orbit_generator_matches_source K d a r t (entry rows (num i.val)) (entry cols (num j.val)) e hK
      (rowRead K d n w e hK i).isLt (columnRead K d n w e hK j).isLt
    rw [show M i j = (termValue (cell G (entry rows (num i.val)) (entry cols (num j.val))) e : F) from rfl, value]
    simp only [A, decodedPaddedOrbitMinor, paddedOrbitMinorFromLabels, paddedOrbitCell, RingHom.mapMatrix_apply, Matrix.map_apply, Nat.cast_ite, Nat.cast_zero,
      Nat.cast_one, apply_ite (Int.castRingHom F), map_zero, map_one, rows, cols, rowRead, columnRead]
  rw [same, ← RingHom.map_det] at read
  exact read

/-- The literal zero test is exactly divisibility of the corresponding
original padded integer minor at the common working modulus. -/
theorem average_orbit_candidate_zero_iff_padded (p K d a r t c n w : PTm k) (e : Fin k → ℕ)
    (hp : 1 < termValue p e) (hK : 1 < termValue K e) :
    let R := orbitTraceScalarPacket p K d c
    let q := termValue (modulus R) e
    termValue (orbitMinorCandidateDet R one K d a r t n w) e = 0 ↔
      (q : ℤ) ∣ (decodedPaddedOrbitMinor K d a r t n w e hK).det := by
  intro R q
  let F := ZMod q
  let X := termValue (orbitMinorCandidateDet R one K d a r t n w) e
  let A := decodedPaddedOrbitMinor K d a r t n w e hK
  have read := average_orbit_candidate_matches_integer p K d a r t c n w e hp hK
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change X = 0 ↔ (A.det : F) = 0
  change (X : F) = (A.det : F) at read
  rw [← read]
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  have bound : X < q := candidate_residue_lt p K d a r t c n w e hp
  have model := congrArg ZMod.val h
  simpa only [ZMod.val_cast_of_lt bound, ZMod.val_zero] using model

private def radixWord {b N : ℕ} (f : Fin N → Fin b) : ℕ :=
  if 1 < b then Nat.ofDigits b (List.ofFn fun i => (f i).val) else 0

private theorem radix_word_reads {b N : ℕ} (hb : 0 < b) (f : Fin N → Fin b) :
    radixWord f < b^N ∧ ∀ l : Fin N, ((radixWord f / b^l.val) % b) = (f l).val := by
  by_cases large : 1 < b
  · let L := List.ofFn fun l => (f l).val
    have small (x : ℕ) (hx : x ∈ L) : x < b := by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hx
      exact (f l).isLt
    have bw : Nat.ofDigits b L < b^N := by
      simpa only [L, List.length_ofFn] using Nat.ofDigits_lt_base_pow_length large small
    refine ⟨by simpa only [radixWord, if_pos large, L] using bw, fun l => ?_⟩
    have same := digits_of_list b large L l.val (by simpa only [L, List.length_ofFn] using l.isLt) small
    simpa only [radixWord, if_pos large, L, List.getElem_ofFn] using same
  · have b1 : b = 1 := by omega
    subst b
    exact ⟨by simp [radixWord], fun _ => by simp [radixWord]⟩

/-- Every selection of genuine source labels can be represented by an
actual candidate strictly within the compiled search horizon. -/
theorem exists_encoded_orbit_minor (K d a r t n : PTm k) (e : Fin k → ℕ) (hK : 1 < termValue K e)
    (rows : Fin (termValue n e) → Fin (termValue d e) → Fin (termValue K e))
    (cols : Fin (termValue n e) → (Fin (termValue d e) → Fin (termValue K e)) ×
      MomentMonomials (termValue K e) (termValue d e)) :
    ∃ w : ℕ, w < termValue (orbitMinorSearchBound K d n) e ∧
      decodedPaddedOrbitMinor K d a r t n (num w) e hK = paddedOrbitMinorFromLabels K d a r t n e rows cols := by
  let s := pw K d
  let u := s * exponentCount (momentProfile K d)
  let N := termValue n e
  let L := (termValue s e)^N
  let f (i : Fin N) := (orbitRowLabel K d e hK).symm (rows i)
  let g (j : Fin N) := (orbitColumnLabel K d e hK).symm (cols j)
  let W := radixWord f
  let V := radixWord g
  let w := W+L*V
  have hr := radix_word_reads (rowCount_pos K d e hK) f
  have hc := radix_word_reads (columnCount_pos K d e hK) g
  have Lpos : 0 < L := Nat.pow_pos (rowCount_pos K d e hK)
  have live : w < L*(termValue u e)^N := calc
    _ < L+L*V := Nat.add_lt_add_right hr.1 _
    _ = L*(V+1) := by ring
    _ ≤ L*(termValue u e)^N := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hc.1)
  have Lread : termValue (pw s n) e = L := eval_pw s n e
  have pos : 0 < termValue (pw s n) e := Lread.symm ▸ Lpos
  have rowWord : termValue (rem (num w) (pw s n)) e = W := by
    rw [eval_rem _ _ e pos, eval_numeral, Lread, show w = W+L*V from rfl,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr.1]
  have colWord : termValue (quo (num w) (pw s n)) e = V := by
    rw [eval_quo _ _ e pos, eval_numeral, Lread, show w = W+L*V from rfl,
      Nat.add_mul_div_left _ _ Lpos, Nat.div_eq_of_lt hr.1, Nat.zero_add]
  refine ⟨w, by simpa only [orbitMinorSearchBound, s, u, N, L, eval_mul, eval_pw] using live, ?_⟩
  have rowOrd (i : Fin N) : rowRead K d n (num w) e hK i = f i := by
    apply Fin.ext
    have read := read_residue_word_vector_at s n (rem (num w) (pw s n)) e (rowCount_pos K d e hK) i
    change (rowRead K d n (num w) e hK i).val = _ at read
    rw [read, rowWord]
    exact hr.2 i
  have colOrd (j : Fin N) : columnRead K d n (num w) e hK j = g j := by
    apply Fin.ext
    have read := read_residue_word_vector_at u n (quo (num w) (pw s n)) e (columnCount_pos K d e hK) j
    change (columnRead K d n (num w) e hK j).val = _ at read
    rw [read, colWord]
    exact hc.2 j
  have sameRows : (fun i => orbitRowLabel K d e hK (rowRead K d n (num w) e hK i)) = rows := by
    funext i
    rw [rowOrd]
    exact Equiv.apply_symm_apply _ _
  have sameCols : (fun j => orbitColumnLabel K d e hK (columnRead K d n (num w) e hK j)) = cols := by
    funext j
    rw [colOrd]
    exact Equiv.apply_symm_apply _ _
  rw [decodedPaddedOrbitMinor, sameRows, sameCols]


/-- At the common working precision, a surviving source minor and the
vanishing of larger source minors determine the actual computed orbit rank. -/
theorem average_orbit_rank_matches_source (p K d a r t c n : PTm k) (e : Fin k → ℕ)
    (hp : 1 < termValue p e) (hK : 1 < termValue K e) :
    let R := orbitTraceScalarPacket p K d c
    let q := termValue (modulus R) e
    (∃ (rows : Fin (termValue n e) → Fin (termValue d e) → Fin (termValue K e))
      (cols : Fin (termValue n e) → (Fin (termValue d e) → Fin (termValue K e)) ×
        MomentMonomials (termValue K e) (termValue d e)),
      ¬ (q : ℤ) ∣ (paddedOrbitMinorFromLabels K d a r t n e rows cols).det) →
    (∀ (m : PTm k), termValue n e < termValue m e →
      ∀ (rows : Fin (termValue m e) → Fin (termValue d e) → Fin (termValue K e))
        (cols : Fin (termValue m e) → (Fin (termValue d e) → Fin (termValue K e)) ×
          MomentMonomials (termValue K e) (termValue d e)),
        (q : ℤ) ∣ (paddedOrbitMinorFromLabels K d a r t m e rows cols).det) →
    let m := orbitRank R one K d a r t (pw K d)
    let s := orbitMinorSearch R one K d a r t m
    termValue m e = termValue n e ∧ termValue s e < termValue (orbitMinorSearchBound K d m) e ∧
      termValue (orbitMinorCandidateDet R one K d a r t m s) e ≠ 0 := by
  intro R q existence ceiling m s
  let B := pw K d
  let o := orbitRankOffset R one K d a r t B
  obtain ⟨rows, cols, nonzero⟩ := existence
  have injective : Function.Injective rows := by
    intro i j same
    by_contra ne
    apply nonzero
    rw [Matrix.det_zero_of_row_eq ne (by funext l; simp only [paddedOrbitMinorFromLabels, same])]
    exact ⟨0, by simp⟩
  have hn : termValue n e ≤ termValue B e := by
    rw [show termValue B e = termValue K e ^ termValue d e from eval_pw K d e]
    simpa only [Fintype.card_fin, Fintype.card_fun] using Fintype.card_le_of_injective rows injective
  obtain ⟨w, live, labelReads⟩ := exists_encoded_orbit_minor K d a r t n e hK rows cols
  let W : PTm k := num w
  have liveW : termValue W e < termValue (orbitMinorSearchBound K d n) e := by
    simpa only [W, eval_numeral] using live
  have nonzeroW : termValue (orbitMinorCandidateDet R one K d a r t n W) e ≠ 0 := by
    intro hz
    apply nonzero
    rw [← labelReads]
    exact (average_orbit_candidate_zero_iff_padded p K d a r t c n W e hp hK).mp hz
  have reach : ([] : List (Fm PTm k)) ⊢[PRAAx] le n B ⟶ lt W (orbitMinorSearchBound K d n) ⟶
      neg (orbitMinorCandidateDet R one K d a r t n W ≐ zero) ⟶ (lt o (succ B) ⋏ le n m) :=
    .impI (.impI (.impI (orbit_rank_of_nonzero_candidate R one K d a r t B n W Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))
  have reached := naturalTerms_sound reach e (by simp) ((holds_le _ _ e).2 hn) ((holds_lt _ _ e).2 liveW) nonzeroW
  have chosen : ([] : List (Fm PTm k)) ⊢[PRAAx] lt o (succ B) ⟶
      (lt s (orbitMinorSearchBound K d m) ⋏ neg (orbitMinorCandidateDet R one K d a r t m s ≐ zero)) :=
    .impI (orbit_rank_selected_nonzero R one K d a r t B Prf.hyp0)
  have selected := naturalTerms_sound chosen e (by simp) reached.1
  have selectedNonzero : termValue (orbitMinorCandidateDet R one K d a r t m s) e ≠ 0 := selected.2
  refine ⟨Nat.le_antisymm (Nat.le_of_not_gt ?_) ((holds_le _ _ e).1 reached.2),
    (holds_lt _ _ e).1 selected.1, selectedNonzero⟩
  intro above
  apply selectedNonzero
  apply (average_orbit_candidate_zero_iff_padded p K d a r t c m s e hp hK).2
  exact ceiling m above _ _

/-- The actual generator's scalar packing preserves precisely its
ordered integer cells at the common working precision. -/
private theorem scalar_orbit_generator_reads (p K d a r t c : PTm k) (e : Fin k → ℕ)
    (hq : 1 < termValue (modulus (orbitTraceScalarPacket p K d c)) e) :
    let R := orbitTraceScalarPacket p K d c
    let q := modulus R
    let s := pw K d
    let u := s * exponentCount (momentProfile K d)
    let G := orbitGeneratorMatrix K d a r t
    scalarTraceMatrix (q := q) (packOrbitGenerators R G s u) s u e = fun i j =>
      (termValue (cell G (num i.val) (num j.val)) e : ZMod (termValue q e)) := by
  intro R q s u G
  ext i j
  let I : PTm k := num i.val
  let J : PTm k := num j.val
  let X := cell G I J
  let D := width R
  let U := unitVector R
  have hi := (holds_lt I s e).2 (by simpa only [I, eval_numeral] using i.isLt)
  have hj := (holds_lt J u e).2 (by simpa only [J, eval_numeral] using j.isLt)
  have hD : termValue D e = 1 := by
    exact (StandardArithmetic.eval_eq e (orbit_trace_scalar_packet_fields (Γ := []) p K d c).andE₂.andE₁).trans (eval_numeral 1 e)
  have hz := (holds_lt zero D e).2 (by rw [show termValue (zero : PTm k) e = 0 from rfl, hD]; decide)
  let Δ := [lt J u, lt I s]
  have pf := entry_congr (pack_orbit_generators_at (Γ := Δ) R G s u I J Prf.hyp1 Prf.hyp0) (.eqRefl zero)
  have read : termValue (entry (cell (packOrbitGenerators R G s u) I J) zero) e =
      termValue (entry (scalarVector q D X U) zero) e := naturalTerms_sound pf e (by simp [Δ, hi, hj])
  have digit := eval_eq_single e hz (scalar_vector_at q D X U zero Prf.hyp0)
  have unit : termValue (entry U zero) e = 1 := average_scalar_unit_reads p K d c e hq
  change (termValue (entry (cell (packOrbitGenerators R G s u) I J) zero) e : ZMod (termValue q e)) = _
  rw [read, digit, eval_rem _ _ e (Nat.zero_lt_of_lt hq), ZMod.natCast_mod, eval_mul, unit, Nat.mul_one]

private theorem scalar_selected_orbit_reads (q K d n w X : PTm k) (e : Fin k → ℕ) (hK : 1 < termValue K e) :
    let s := pw K d
    let u := s * exponentCount (momentProfile K d)
    let rows := orbitMinorRows K d n w
    let cols := orbitMinorColumns K d n w
    scalarTraceMatrix (q := q) (selectOrbitMinor X rows cols n) n n e = fun i j =>
      scalarTraceMatrix (q := q) X s u e (rowRead K d n w e hK i) (columnRead K d n w e hK j) := by
  intro s u rows cols
  ext i j
  let I : PTm k := num i.val
  let J : PTm k := num j.val
  let I' := entry rows I
  let J' := entry cols J
  have hi := (holds_lt I n e).2 (by simpa only [I, eval_numeral] using i.isLt)
  have hj := (holds_lt J n e).2 (by simpa only [J, eval_numeral] using j.isLt)
  let Δ := [lt J n, lt I n]
  have pf := entry_congr (select_orbit_minor_at (Γ := Δ) X rows cols n I J Prf.hyp1 Prf.hyp0) (.eqRefl zero)
  have read : termValue (entry (cell (selectOrbitMinor X rows cols n) I J) zero) e =
      termValue (entry (cell X I' J') zero) e := naturalTerms_sound pf e (by simp [Δ, hi, hj])
  have ri : termValue I' e = termValue (num (rowRead K d n w e hK i).val) e := (eval_numeral _ e).symm
  have cj : termValue J' e = termValue (num (columnRead K d n w e hK j).val) e := (eval_numeral _ e).symm
  change (termValue (entry (cell (selectOrbitMinor X rows cols n) I J) zero) e : ZMod (termValue q e)) =
    (termValue (entry (cell X (num (rowRead K d n w e hK i).val) (num (columnRead K d n w e hK j).val)) zero) e : ZMod (termValue q e))
  rw [read]
  simp only [cell, eval_entry, ri, cj]

/-- The selected Cramer numerator combines the original padded integer
minor with the actual dual action of the generated orbit table. The
same decoded row and column labels are used in every summand. -/
theorem selected_average_trace_cramer_matches_source (p K d a r t f c n w m : PTm k) (e : Fin k → ℕ)
    (hp : 1 < termValue p e) (hK : 1 < termValue K e) :
    let R := orbitTraceScalarPacket p K d c
    let q := modulus R
    let F := ZMod (termValue q e)
    let h := orbitTraceWorkingPrecision K d c
    let s := pw K d
    let u := s * exponentCount (momentProfile K d)
    let rows := orbitMinorRows K d n w
    let cols := orbitMinorColumns K d n w
    let A := (Int.castRingHom F).mapMatrix (decodedPaddedOrbitMinor K d a r t n w e hK)
    let E := scalarTraceMatrix (q := q) (monomialDualMatrix R K d r p h f m) s s e
    let G : Matrix (Fin (termValue s e)) (Fin (termValue u e)) F := fun i j =>
      (termValue (cell (orbitGeneratorMatrix K d a r t) (num i.val) (num j.val)) e : F)
    let C : Matrix (Fin (termValue n e)) (Fin (termValue n e)) F := fun i j =>
      (E*G) (rowRead K d n w e hK i) (columnRead K d n w e hK j)
    (termValue (selectedAverageTraceNumerator R one K d a r t p h f m rows cols n zero) e : F) =
      ∑ j : Fin (termValue n e), (A.updateCol j (C.col j)).det := by
  intro R q F h s u rows cols A E G C
  let P := packOrbitGenerators R (orbitGeneratorMatrix K d a r t) s u
  let B := monomialDualMatrix R K d r p h f m
  let X := residueMatrixProductRect R one B P s u
  let A' := selectOrbitMinor P rows cols n
  let C' := selectOrbitMinor X rows cols n
  have hq := scalar_modulus_gt_one p K d c e hp
  have g := scalar_orbit_generator_reads p K d a r t c e hq
  have product := average_scalar_rectangular_product_reads p K d c B P s u e hq
  change scalarTraceMatrix (q := q) X s u e = E * scalarTraceMatrix (q := q) P s u e at product
  change scalarTraceMatrix (q := q) P s u e = G at g
  rw [g] at product
  have readC : scalarTraceMatrix (q := q) C' n n e = C := by
    rw [show C' = selectOrbitMinor X (orbitMinorRows K d n w) (orbitMinorColumns K d n w) n from rfl,
      scalar_selected_orbit_reads q K d n w X e hK]
    change (fun i j => scalarTraceMatrix (q := q) X s u e _ _) = C
    rw [product]
  have readA : scalarTraceMatrix (q := q) A' n n e = A := by
    rw [show A' = selectOrbitMinor P (orbitMinorRows K d n w) (orbitMinorColumns K d n w) n from rfl,
      scalar_selected_orbit_reads q K d n w P e hK]
    change (fun i j => scalarTraceMatrix (q := q) P s u e _ _) = A
    rw [g]
    ext i j
    let i' := rowRead K d n w e hK i
    let j' := columnRead K d n w e hK j
    have hi : termValue (num i'.val : PTm k) e < termValue (pw K d) e := (eval_numeral _ e).symm ▸ i'.isLt
    have hj : termValue (num j'.val : PTm k) e < termValue (pw K d * exponentCount (momentProfile K d)) e :=
      (eval_numeral _ e).symm ▸ j'.isLt
    have value := average_orbit_generator_matches_source K d a r t (num i'.val) (num j'.val) e hK hi hj
    change (termValue (cell (orbitGeneratorMatrix K d a r t) (num i'.val) (num j'.val)) e : F) = _
    rw [value]
    simp only [A, decodedPaddedOrbitMinor, paddedOrbitMinorFromLabels, paddedOrbitCell, RingHom.mapMatrix_apply, Matrix.map_apply,
      Nat.cast_ite, Nat.cast_zero, Nat.cast_one, apply_ite (Int.castRingHom F), map_zero, map_one, eval_numeral,
      i', j', Fin.eta]
  have cramer := average_scalar_cramer_reads p K d c A' C' n e hq
  change (termValue (selectedAverageTraceNumerator R one K d a r t p h f m rows cols n zero) e : F) =
    ∑ j : Fin (termValue n e), ((scalarTraceMatrix (q := q) A' n n e).updateCol j
      ((scalarTraceMatrix (q := q) C' n n e).col j)).det at cramer
  rwa [readA, readC] at cramer

/-- The original signed numerator on the actual selected rows and columns,
before inserting the one-copy moment weight. -/
noncomputable def decodedIntegralAverageNumerator (K d a r t n w : PTm k) (e : Fin k → ℕ)
    (hK : 1 < termValue K e) (m : Fin (termValue (exponentCount (momentProfile K d)) e)) : ℤ :=
  let A := decodedPaddedOrbitMinor K d a r t n w e hK
  let τ (b : Fin (termValue K e)) := if b.val < termValue r e then 0 else 1
  let γ := (momentMonomialEquiv K d e m).val
  let C : Matrix (Fin (termValue n e)) (Fin (termValue n e)) ℤ := fun i j =>
    let u := orbitRowLabel K d e hK (rowRead K d n w e hK i)
    let col := orbitColumnLabel K d e hK (columnRead K d n w e hK j)
    ∑ v : Fin (termValue d e) → Fin (termValue K e),
      (tensorOrbitBit τ u v γ : ℤ) * paddedOrbitCell K d a r t e v col
  ∑ j : Fin (termValue n e), (A.updateCol j (C.col j)).det

/-- The compiled numerator reduces the original signed integer numerator
multiplied by the generated weight of the exact same source monomial. -/
theorem selected_average_trace_reads_integral_numerator (p K d a r t f c n w : PTm k) (e : Fin k → ℕ)
    (hp : 1 < termValue p e) (hK : 1 < termValue K e)
    (m : Fin (termValue (exponentCount (momentProfile K d)) e)) :
    let R := orbitTraceScalarPacket p K d c
    let q := modulus R
    let F := ZMod (termValue q e)
    let h := orbitTraceWorkingPrecision K d c
    let rows := orbitMinorRows K d n w
    let cols := orbitMinorColumns K d n w
    let η := termValue (momentWeight K d (num m.val) p h f) e
    (termValue (selectedAverageTraceNumerator R one K d a r t p h f (num m.val) rows cols n zero) e : F) =
      (η : F) * (decodedIntegralAverageNumerator K d a r t n w e hK m : F) := by
  intro R q F h rows cols η
  let s := pw K d
  let u := s * exponentCount (momentProfile K d)
  let A := decodedPaddedOrbitMinor K d a r t n w e hK
  let E := scalarTraceMatrix (q := q) (monomialDualMatrix R K d r p h f (num m.val)) s s e
  let G : Matrix (Fin (termValue s e)) (Fin (termValue u e)) F := fun i j =>
    (termValue (cell (orbitGeneratorMatrix K d a r t) (num i.val) (num j.val)) e : F)
  let C : Matrix (Fin (termValue n e)) (Fin (termValue n e)) F := fun i j =>
    (E*G) (rowRead K d n w e hK i) (columnRead K d n w e hK j)
  let τ (b : Fin (termValue K e)) := if b.val < termValue r e then 0 else 1
  let γ := (momentMonomialEquiv K d e m).val
  let CI : Matrix (Fin (termValue n e)) (Fin (termValue n e)) ℤ := fun i j =>
    let x := orbitRowLabel K d e hK (rowRead K d n w e hK i)
    let col := orbitColumnLabel K d e hK (columnRead K d n w e hK j)
    ∑ v : Fin (termValue d e) → Fin (termValue K e),
      (tensorOrbitBit τ x v γ : ℤ) * paddedOrbitCell K d a r t e v col
  let φ := Int.castRingHom F
  let label := orbitRowLabel K d e hK
  have hq := scalar_modulus_gt_one p K d c e hp
  have Gread (i : Fin (termValue s e)) (j : Fin (termValue u e)) :
      G i j = φ (paddedOrbitCell K d a r t e (label i) (orbitColumnLabel K d e hK j)) := by
    have hi : termValue (num i.val : PTm k) e < termValue (pw K d) e := (eval_numeral _ e).symm ▸ i.isLt
    have hj : termValue (num j.val : PTm k) e < termValue (pw K d * exponentCount (momentProfile K d)) e :=
      (eval_numeral _ e).symm ▸ j.isLt
    have g := average_orbit_generator_matches_source K d a r t (num i.val) (num j.val) e hK hi hj
    change (termValue (cell (orbitGeneratorMatrix K d a r t) (num i.val) (num j.val)) e : F) = _
    rw [g]
    simp only [paddedOrbitCell, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, apply_ite φ, map_zero, map_one,
      eval_numeral, label, Fin.eta]
  have hC (i j : Fin (termValue n e)) : C i j = (η : F) * φ (CI i j) := by
    let i' := rowRead K d n w e hK i
    let j' := columnRead K d n w e hK j
    let col := orbitColumnLabel K d e hK j'
    let summand (v : Fin (termValue d e) → Fin (termValue K e)) : F :=
      (tensorOrbitBit τ (label i') v γ : F) * φ (paddedOrbitCell K d a r t e v col)
    change (∑ l, E i' l * G l j') = (η : F) * φ (∑ v, (tensorOrbitBit τ (label i') v γ : ℤ) * paddedOrbitCell K d a r t e v col)
    simp only [map_sum, map_mul, map_natCast, Finset.mul_sum]
    change _ = ∑ v, (η : F) * summand v
    rw [← label.sum_comp (fun v => (η : F) * summand v)]
    refine Finset.sum_congr rfl fun l _ => ?_
    have readE := average_dual_cell_matches_source p K d r f c e hK i' l m hq
    change E i' l = ((η * tensorOrbitBit τ (label i') (label l) γ : ℕ) : F) at readE
    rw [readE, Gread, Nat.cast_mul]
    exact _root_.mul_assoc _ _ _
  have cramer := selected_average_trace_cramer_matches_source p K d a r t f c n w (num m.val) e hp hK
  change _ = ∑ j, ((φ.mapMatrix A).updateCol j (C.col j)).det at cramer
  rw [cramer]
  change _ = (η : F) * φ (∑ j, (A.updateCol j (CI.col j)).det)
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have col : C.col j = (η : F) • (φ.mapMatrix CI).col j := funext fun i => hC i j
  rw [col, Matrix.det_updateCol_smul, RingHom.map_det]
  change (η : F) * ((A.map φ).updateCol j ((CI.map φ).col j)).det = (η : F) * ((A.updateCol j (CI.col j)).map φ).det
  rw [Matrix.map_updateCol]
  rfl

private theorem padded_orbit_minor_abs_le (K d a r t n w : PTm k) (e : Fin k → ℕ) (hK : 1 < termValue K e) :
    (decodedPaddedOrbitMinor K d a r t n w e hK).det.natAbs ≤ (termValue n e).factorial := by
  let G := decodedPaddedOrbitMinor K d a r t n w e hK
  let N := termValue n e
  have hEntry (i j : Fin N) : G i j = 0 ∨ G i j = 1 := by
    simp only [G, decodedPaddedOrbitMinor, paddedOrbitMinorFromLabels, paddedOrbitCell]
    split <;> simp
  have hAbs : |G.det| ≤ (N.factorial : ℤ) := by
    rw [Matrix.det_apply']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      (∑ σ : Equiv.Perm (Fin N), |(Equiv.Perm.sign σ : ℤ) * ∏ i, G (σ i) i|) ≤
          ∑ _ : Equiv.Perm (Fin N), (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro σ _
        rw [abs_mul, Equiv.Perm.sign_abs, _root_.one_mul, Finset.abs_prod]
        by_cases all : ∀ i : Fin N, G (σ i) i = 1
        · simp only [all, abs_one, Finset.prod_const_one, _root_.le_refl]
        · obtain ⟨i, hi⟩ := not_forall.mp all
          have z := (hEntry (σ i) i).resolve_right hi
          rw [Finset.prod_eq_zero (f := fun i : Fin N => |G (σ i) i|) (Finset.mem_univ i) (by simp only [z, abs_zero])]
          decide
      _ = (N.factorial : ℤ) := by simp [Fintype.card_perm]
  rw [Int.abs_eq_natAbs] at hAbs
  exact_mod_cast hAbs

/-- The actual selected determinant residue costs at most the factorial
part of the working precision. The remaining prime digits are available
for the quotient. -/
theorem selected_average_determinant_valuation_budget (p K d a r t c n w : PTm k) (e : Fin k → ℕ)
    (hp : Nat.Prime (termValue p e)) (hK : 1 < termValue K e) (hn : termValue n e ≤ termValue (pw K d) e) :
    let R := orbitTraceScalarPacket p K d c
    let D := orbitMinorCandidateDet R one K d a r t n w
    0 < termValue D e →
      termValue (val p D) e + termValue c e ≤ termValue (orbitTraceWorkingPrecision K d c) e := by
  intro R D live
  let G := (decodedPaddedOrbitMinor K d a r t n w e hK).det
  let B := (termValue K e)^(termValue d e)
  let H := termValue c e + (B.factorial+1)
  let q := termValue (modulus R) e
  let p' := termValue p e
  let v := termValue (val p D) e
  have qread : q = p'^H := by simpa only [q, H, p', B, Nat.add_assoc] using average_scalar_modulus_reads p K d c e
  have hH : termValue (orbitTraceWorkingPrecision K d c) e = H := by
    rw [orbitTraceWorkingPrecision, StandardArithmetic.eval_add, StandardArithmetic.eval_succ,
      LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound.factorial, StandardArithmetic.eval_factF, eval_pw]
  have nonzero : G ≠ 0 := by
    intro hg
    have wrong := (average_orbit_candidate_zero_iff_padded p K d a r t c n w e hp.one_lt hK).mpr
      (show (q : ℤ) ∣ G from ⟨0, by simp [hg]⟩)
    exact live.ne' wrong
  have read := average_orbit_candidate_matches_integer p K d a r t c n w e hp.one_lt hK
  have diff : (q : ℤ) ∣ (termValue D e : ℤ) - G := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast]
    rw [read, sub_self]
  have vDvd : p'^v ∣ termValue D e := by
    have formal := StandardArithmetic.eval_eq e (val_dvd (Γ := ([] : List (Fm PTm k))) (p := p) (m := D))
    change termValue (rem D (pw p (val p D))) e = 0 at formal
    have pos : 0 < termValue (pw p (val p D)) e := by rw [eval_pw]; exact Nat.pow_pos hp.pos
    rw [eval_rem _ _ e pos, eval_pw] at formal
    exact Nat.dvd_of_mod_eq_zero formal
  have cap : v ≤ B.factorial := by
    by_contra! tooLarge
    have sDvd : p'^(B.factorial+1) ∣ termValue D e := (pow_dvd_pow _ tooLarge).trans vDvd
    have sq : p'^(B.factorial+1) ∣ q := by rw [qread]; exact pow_dvd_pow _ (by dsimp [H]; omega)
    have hsD : (p' : ℤ)^(B.factorial+1) ∣ (termValue D e : ℤ) := by exact_mod_cast sDvd
    have hsq : (p' : ℤ)^(B.factorial+1) ∣ (q : ℤ) := by exact_mod_cast sq
    have gDvd : (p' : ℤ)^(B.factorial+1) ∣ G := by
      simpa only [sub_sub_cancel] using _root_.dvd_sub hsD (hsq.trans diff)
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast] at gDvd
    have abs := Nat.le_of_dvd (Int.natAbs_pos.mpr nonzero) gDvd
    have hN : termValue n e ≤ B := by simpa only [eval_pw, B] using hn
    have small := (padded_orbit_minor_abs_le K d a r t n w e hK).trans (Nat.factorial_le hN)
    have bigger : B.factorial < p'^(B.factorial+1) := (Nat.lt_succ_self _).trans (Nat.lt_pow_self hp.one_lt)
    exact bigger.not_ge (abs.trans small)
  rw [hH]
  dsimp [H]
  omega

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageCandidateSource
