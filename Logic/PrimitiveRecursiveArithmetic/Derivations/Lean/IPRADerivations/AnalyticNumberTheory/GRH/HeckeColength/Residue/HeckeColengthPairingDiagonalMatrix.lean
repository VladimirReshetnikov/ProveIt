import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthPairingDiagonalProvider
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueScalar
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixIdentity
import IPRADerivations.Foundations.ClockMajorants

/-! Assemble the original pairing and inverse pairing weights as
literal diagonal matrices in the monic residue basis. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPairingDiagonalMatrix

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (prime_shift)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientSum (carryDotSum dotBody dotData subst_dotData dot_body_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct residue_matrix_product_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates product_vector_zero)
open TerminalJetResidueProducts (zero_coordinates_at zero_coordinates_congr)
open HeckeColengthDiagonalWeights (pairingWeight subst_pairingWeight)
open HeckeColengthExponentWords (variableCount degree exponentCount exponentWords subst_exponentCount subst_exponentWords)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPairingDiagonalProvider (pairingPower subst_pairingPower retained_pairing_weight_mul)
open HeckeColengthPairingMultinomial (pairingDenominator subst_pairingDenominator)
open HeckeColengthPivotMatrix (unitVector zeroVector)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields raw_packet_modulus_positive raw_packet_tensor_unit_certified)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueScalar (product_vector_scale_left monic_product_vector_scale_right scalar_vector_multiply)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def scalarDiagonalBody (f : PTm 2) : PTm 3 :=
  let R := fstT (var 2)
  let a := inst2 f (var 0) (sndT (var 2))
  sel (eqb (var 0) (var 1)) (scalarVector (modulus R) (width R) a (unitVector R)) (zeroVector R)

private def scalarDiagonal (f : PTm 2) (R n x : PTm k) : PTm k :=
  table (scalarDiagonalBody f) n n (pairT R x)
ipra_subst scalarDiagonal [subst_table, subst_pairT]

private theorem scalar_diagonal_at (f : PTm 2) (R n x i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] cell (scalarDiagonal f R n x) i j ≐
      sel (eqb i j) (scalarVector (modulus R) (width R) (inst2 f i x) (unitVector R)) (zeroVector R) := by
  refine (table_lookup (scalarDiagonalBody f) n n (pairT R x) i j hi hj).eqTrans ?_
  simp only [scalarDiagonalBody, subst_scalarVector, subst_inst2, sel, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
    subst_eqb, unitVector, residueWordVector, subst_digitRows, modulus, width, unitWord, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, one]
  have packed : Γ ⊢[PRAAx] scalarVector (modulus (fstT (pairT R x))) (width (fstT (pairT R x)))
      (inst2 f i (sndT (pairT R x))) (unitVector (fstT (pairT R x))) ≐
      scalarVector (modulus R) (width R) (inst2 f i x) (unitVector R) := by
    ipra_congr (scalarVector (modulus (var 0)) (width (var 0)) (inst2 f (var 1) (var 2)) (unitVector (var 0)) : PTm 3)
      with [fst_pair R x, .eqRefl i, snd_pair R x]
    using [subst_inst2, unitVector, residueWordVector, subst_digitRows, modulus, width, unitWord, subst_fstT, subst_sndT]
  have zeroRead : Γ ⊢[PRAAx] zeroVector (fstT (pairT R x)) ≐ zeroVector R := by
    ipra_congr (zeroVector (var 0) : PTm 1) with [fst_pair R x]
    using [residueWordVector, subst_digitRows, modulus, width, subst_fstT, subst_sndT]
  exact congrAdd (congrMul (.eqRefl _) packed) (congrMul (.eqRefl _) zeroRead)

private def denominatorAt (P i : PTm k) : PTm k := pairingDenominator P (entry (exponentWords P) i)
ipra_subst denominatorAt [subst_pairingDenominator, subst_entry, subst_exponentWords]

private def request (P p h f : PTm k) : PTm k := pairVector 3 ![P,p,h,f]
ipra_subst request [pairVector, subst_pairT]

private def field (z : PTm k) (i : Fin 4) : PTm k := pairVectorField 3 z i
private theorem subst_field {n : ℕ} (s : Fin k → PTm n) (z : PTm k) (i : Fin 4) :
    Syn.subst s (field z i) = field (Syn.subst s z) i := subst_pairVectorField s 3 z i

private def pairingCoefficientBody : PTm 2 :=
  let z := var 1
  let P := field z 0
  pairingWeight (field z 1) (field z 2) (pairingPower P (field z 3)) (denominatorAt P (var 0))

private theorem pairing_coefficient_at (P p h f i : PTm k) :
    Γ ⊢[PRAAx] inst2 pairingCoefficientBody i (request P p h f) ≐
      pairingWeight p h (pairingPower P f) (denominatorAt P i) := by
  simp only [pairingCoefficientBody, inst2, subst_pairingWeight, subst_pairingPower, subst_denominatorAt,
    subst_field, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have read (j : Fin 4) : Γ ⊢[PRAAx] field (request P p h f) j ≐ ![P,p,h,f] j :=
    pairVectorField_eq 3 ![P,p,h,f] (.eqRefl _) j
  ipra_congr (pairingWeight (var 1) (var 2) (pairingPower (var 0) (var 3)) (denominatorAt (var 0) (var 4)) : PTm 5)
    with [read 0, read 1, read 2, read 3, .eqRefl i]

private def dualCoefficientBody : PTm 2 := denominatorAt (var 1) (var 0)

/-- The diagonal matrix of original weights `b` at the given prime
precision, in retained exponent order. -/
def pairingDiagonal (R P p h f : PTm k) : PTm k :=
  scalarDiagonal pairingCoefficientBody R (exponentCount P) (request P p h f)
ipra_subst pairingDiagonal [subst_scalarDiagonal, subst_exponentCount, subst_request]

/-- The diagonal matrix of original denominators `b′`. -/
def dualPairingDiagonal (R P : PTm k) : PTm k :=
  scalarDiagonal dualCoefficientBody R (exponentCount P) P
ipra_subst dualPairingDiagonal [subst_scalarDiagonal, subst_exponentCount]

theorem pairing_diagonal_at (R P p h f i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (exponentCount P)) (hj : Γ ⊢[PRAAx] lt j (exponentCount P)) :
    Γ ⊢[PRAAx] cell (pairingDiagonal R P p h f) i j ≐
      sel (eqb i j) (scalarVector (modulus R) (width R) (pairingWeight p h (pairingPower P f) (denominatorAt P i))
        (unitVector R)) (zeroVector R) := by
  refine (scalar_diagonal_at pairingCoefficientBody R (exponentCount P) (request P p h f) i j hi hj).eqTrans ?_
  have same : Γ ⊢[PRAAx] scalarVector (modulus R) (width R) (inst2 pairingCoefficientBody i (request P p h f)) (unitVector R) ≐
      scalarVector (modulus R) (width R) (pairingWeight p h (pairingPower P f) (denominatorAt P i)) (unitVector R) := by
    ipra_congr (scalarVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _, .eqRefl _, pairing_coefficient_at P p h f i, .eqRefl _]
  exact congrAdd (congrMul (.eqRefl _) same) (.eqRefl _)

theorem dual_pairing_diagonal_at (R P i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (exponentCount P)) (hj : Γ ⊢[PRAAx] lt j (exponentCount P)) :
    Γ ⊢[PRAAx] cell (dualPairingDiagonal R P) i j ≐
      sel (eqb i j) (scalarVector (modulus R) (width R) (denominatorAt P i) (unitVector R)) (zeroVector R) := by
  simpa only [dualPairingDiagonal, dualCoefficientBody, inst2, subst_denominatorAt,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    scalar_diagonal_at dualCoefficientBody R (exponentCount P) P i j hi hj

private theorem monic_scalar_unit_product_at (q D F S a b c l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (same : Γ ⊢[PRAAx] rem (a*b) q ≐ rem c q) :
    let C := monicProductWord q D F
    let R := rawPacketFromTensor q D C S
    let r := modulus R
    let d := width R
    let T := productTable R C
    let U := unitVector R
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (productVector r T d (scalarVector r d a U) (scalarVector r d b U)) l ≐
      entry (scalarVector r d c U) l) := by
  intro C R r d T U hl
  let X := productVector r T d U U
  let bU := scalarVector r d b U
  have rq := (raw_packet_tensor_unit_fields (Γ := Γ) q D C S).andE₁
  have positive := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have modPos := Common.pos_of_one_le positive
  have unit := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)
  have unitRead := certified_left_unit_at R C (unitWord R) U l positive unit hl
  have pull₁ := product_vector_scale_left r T d a U bU positive
  have pull₂ := monic_product_vector_scale_right q D F S b U U (le_trans le_one_two hq) hD
  have rep : Γ ⊢[PRAAx] scalarVector r d a (productVector r T d U bU) ≐
      scalarVector r d a (scalarVector r d b X) := by
    ipra_congr (scalarVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl r, .eqRefl d, .eqRefl a, pull₂]
  have scales := pull₁.eqTrans (rep.eqTrans (scalar_vector_multiply r d a b X positive))
  have remEq : Γ ⊢[PRAAx] rem (a*b) r ≐ rem c r :=
    (congrAp2 remF (.eqRefl (a*b)) rq).eqTrans (same.eqTrans (congrAp2 remF (.eqRefl c) rq.eqSymm))
  have unitCongr : Γ ⊢[PRAAx] rem (entry X l) r ≐ rem (entry U l) r :=
    (congrAp2 remF unitRead (.eqRefl r)).eqTrans (rem_rem' (entry U l) modPos)
  exact (entry_congr scales (.eqRefl l)).eqTrans
    ((scalar_vector_at r d (a*b) X l hl).eqTrans
      ((rem_mul_congr_both modPos remEq unitCongr).eqTrans (scalar_vector_at r d c U l hl).eqSymm))

/-- At each original exponent, the two diagonal cells of the monic
packet have product exactly the source-scaled unit vector. -/
theorem monic_pairing_diagonal_cell_product_at (P p h f D F S i l : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw (pw p h) D))
    (rank : Γ ⊢[PRAAx] le one (variableCount P)) (hi : Γ ⊢[PRAAx] lt i (exponentCount P))
    (degreeBound : Γ ⊢[PRAAx] lt (degree P) (pw p f)) :
    let q := pw p h
    let C := monicProductWord q D F
    let R := rawPacketFromTensor q D C S
    let r := modulus R
    let d := width R
    let T := productTable R C
    let X := pairingDiagonal R P p h f
    let Y := dualPairingDiagonal R P
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (productVector r T d (cell X i i) (cell Y i i)) l ≐
      entry (scalarVector r d (pw p (pairingPower P f)) (unitVector R)) l) := by
  intro q C R r d T X Y hl
  let b := denominatorAt P i
  let a := pairingWeight p h (pairingPower P f) b
  let U := unitVector R
  have hq : Γ ⊢[PRAAx] le two q := by
    exact le_trans hp.andE₁ (le_congr (pw_one p) (.eqRefl q)
      (LeanProofs.IPRA.Foundations.ClockMajorants.pw_mono_exp (le_trans le_one_two hp.andE₁) hh))
  have x := (pairing_diagonal_at R P p h f i i hi hi).eqTrans (sel_one (eqb_of_eq (.eqRefl i)))
  have y := (dual_pairing_diagonal_at R P i i hi hi).eqTrans (sel_one (eqb_of_eq (.eqRefl i)))
  have read : Γ ⊢[PRAAx] productVector r T d (cell X i i) (cell Y i i) ≐
      productVector r T d (scalarVector r d a U) (scalarVector r d b U) := by
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl r, .eqRefl T, .eqRefl d, x, y]
  exact (entry_congr read (.eqRefl l)).eqTrans (monic_scalar_unit_product_at q D F S a b (pw p (pairingPower P f)) l
    hq hD hF (retained_pairing_weight_mul P i p h f hp rank hi degreeBound) hl)

/-- The scalar identity carrying the original power paid by the two
pairing matrices. -/
def scaledPairingIdentity (R P p f : PTm k) : PTm k :=
  scalarDiagonal (var 1) R (exponentCount P) (pw p (pairingPower P f))
ipra_subst scaledPairingIdentity [subst_scalarDiagonal, subst_exponentCount, subst_pairingPower, pw, subst_ap2]

private theorem scaled_pairing_identity_at (R P p f i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (exponentCount P)) (hj : Γ ⊢[PRAAx] lt j (exponentCount P)) :
    Γ ⊢[PRAAx] cell (scaledPairingIdentity R P p f) i j ≐
      sel (eqb i j) (scalarVector (modulus R) (width R) (pw p (pairingPower P f)) (unitVector R)) (zeroVector R) := by
  simpa only [scaledPairingIdentity, inst2, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero] using
    scalar_diagonal_at (var 1) R (exponentCount P) (pw p (pairingPower P f)) i j hi hj

private theorem monic_pairing_diagonal_at_row (P p h f D F S i j l : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw (pw p h) D))
    (rank : Γ ⊢[PRAAx] le one (variableCount P))
    (hi : Γ ⊢[PRAAx] lt i (exponentCount P)) (hj : Γ ⊢[PRAAx] lt j (exponentCount P))
    (degreeBound : Γ ⊢[PRAAx] lt (degree P) (pw p f)) :
    let q := pw p h
    let C := monicProductWord q D F
    let R := rawPacketFromTensor q D C S
    let X := pairingDiagonal R P p h f
    let Y := dualPairingDiagonal R P
    let I := scaledPairingIdentity R P p f
    (Γ ⊢[PRAAx] lt l (width R)) →
    (Γ ⊢[PRAAx] entry (productVector (modulus R) (productTable R C) (width R) (cell X i i) (cell Y i j)) l ≐
      entry (cell I i j) l) := by
  intro q C R X Y I hl
  let r := modulus R
  let d := width R
  let T := productTable R C
  let U := unitVector R
  have iRead := scaled_pairing_identity_at R P p f i j hi hj
  refine .orE (eq_or_ne i j) ?_ ?_
  · let Δ := (i ≐ j) :: Γ
    have same : Δ ⊢[PRAAx] i ≐ j := Prf.hyp0
    have y : Δ ⊢[PRAAx] cell Y i j ≐ cell Y i i :=
      entry_congr (entry_congr (.eqRefl Y) (.eqRefl i)) same.eqSymm
    have prod : Δ ⊢[PRAAx] productVector r T d (cell X i i) (cell Y i j) ≐
        productVector r T d (cell X i i) (cell Y i i) := by
      ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl r, .eqRefl T, .eqRefl d, .eqRefl _, y]
    have diag := monic_pairing_diagonal_cell_product_at (Γ := Δ) P p h f D F S i l hp.wk hh.wk hD.wk hF.wk
      rank.wk hi.wk degreeBound.wk hl.wk
    exact (entry_congr prod (.eqRefl l)).eqTrans
      (diag.eqTrans (entry_congr (iRead.wk.eqTrans (sel_one (eqb_of_eq same))).eqSymm (.eqRefl l)))
  · let Δ := neg (i ≐ j) :: Γ
    have off : Δ ⊢[PRAAx] neg (i ≐ j) := Prf.hyp0
    have y := (dual_pairing_diagonal_at R P i j hi.wk hj.wk).eqTrans (sel_zero (eqb_of_ne off))
    have zeros := zero_coordinates_congr d y.eqSymm (packed_zero_coordinates r d)
    let out := productVector r T d (cell X i i) (cell Y i j)
    have z := zero_coordinates_at out d l (product_vector_zero r T d (cell X i i) (cell Y i j) (.orI₂ zeros)) hl.wk
    have iz := (entry_congr (iRead.wk.eqTrans (sel_zero (eqb_of_ne off))) (.eqRefl l)).eqTrans
      (zero_coordinates_at (zeroVector R) d l (packed_zero_coordinates r d) hl.wk)
    exact z.eqTrans iz.eqSymm

private theorem monic_pairing_diagonal_summand (P p h f D F S i j s l : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw (pw p h) D))
    (rank : Γ ⊢[PRAAx] le one (variableCount P))
    (hi : Γ ⊢[PRAAx] lt i (exponentCount P)) (hj : Γ ⊢[PRAAx] lt j (exponentCount P))
    (hs : Γ ⊢[PRAAx] lt s (exponentCount P))
    (degreeBound : Γ ⊢[PRAAx] lt (degree P) (pw p f)) :
    let q := pw p h
    let C := monicProductWord q D F
    let R := rawPacketFromTensor q D C S
    let X := pairingDiagonal R P p h f
    let Y := dualPairingDiagonal R P
    let I := scaledPairingIdentity R P p f
    (Γ ⊢[PRAAx] lt l (width R)) →
    (Γ ⊢[PRAAx] inst2 dotBody s (dotData R C X Y i j l) ≐ eqb i s * entry (cell I i j) l) := by
  intro q C R X Y I hl
  let r := modulus R
  let d := width R
  let T := productTable R C
  let z := entry (cell I i j) l
  let w := productVector r T d (cell X i s) (cell Y s j)
  refine (dot_body_at R C X Y i j s l).eqTrans ?_
  refine .orE (eq_or_ne i s) ?_ ?_
  · let Δ := (i ≐ s) :: Γ
    have same : Δ ⊢[PRAAx] i ≐ s := Prf.hyp0
    have x : Δ ⊢[PRAAx] cell X i s ≐ cell X i i :=
      entry_congr (entry_congr (.eqRefl X) (.eqRefl i)) same.eqSymm
    have y : Δ ⊢[PRAAx] cell Y s j ≐ cell Y i j :=
      entry_congr (entry_congr (.eqRefl Y) same.eqSymm) (.eqRefl j)
    have read : Δ ⊢[PRAAx] w ≐ productVector r T d (cell X i i) (cell Y i j) := by
      unfold w
      ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl r, .eqRefl T, .eqRefl d, x, y]
    have row := monic_pairing_diagonal_at_row (Γ := Δ) P p h f D F S i j l hp.wk hh.wk hD.wk hF.wk
      rank.wk hi.wk hj.wk degreeBound.wk hl.wk
    exact (entry_congr read (.eqRefl l)).eqTrans
      (row.eqTrans ((congrMul (eqb_of_eq same) (.eqRefl z)).eqTrans (one_mul z)).eqSymm)
  · let Δ := neg (i ≐ s) :: Γ
    have off : Δ ⊢[PRAAx] neg (i ≐ s) := Prf.hyp0
    have x := (pairing_diagonal_at R P p h f i s hi.wk hs.wk).eqTrans (sel_zero (eqb_of_ne off))
    have zeros := zero_coordinates_congr d x.eqSymm (packed_zero_coordinates r d)
    have zRead := zero_coordinates_at w d l (product_vector_zero r T d (cell X i s) (cell Y s j) (.orI₁ zeros)) hl.wk
    exact zRead.eqTrans ((congrMul (eqb_of_ne off) (.eqRefl z)).eqTrans (zero_mul z)).eqSymm

/-- The original two pairing matrices multiply to the source-scaled
identity, in the same packed monomial block used by the near inverse. -/
theorem monic_pairing_diagonal_product_at (P p h f D F S i j l : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw (pw p h) D))
    (rank : Γ ⊢[PRAAx] le one (variableCount P))
    (hi : Γ ⊢[PRAAx] lt i (exponentCount P)) (hj : Γ ⊢[PRAAx] lt j (exponentCount P))
    (degreeBound : Γ ⊢[PRAAx] lt (degree P) (pw p f)) :
    let C := monicProductWord (pw p h) D F
    let R := rawPacketFromTensor (pw p h) D C S
    let X := pairingDiagonal R P p h f
    let Y := dualPairingDiagonal R P
    let I := scaledPairingIdentity R P p f
    (Γ ⊢[PRAAx] lt l (width R)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProduct R C X Y (exponentCount P)) i j) l ≐
      rem (entry (cell I i j) l) (modulus R)) := by
  intro C R X Y I hl
  let z := entry (cell I i j) l
  let n := exponentCount P
  let g := dB (var 1 : PTm 2)
  have total : Γ ⊢[PRAAx] carryDotSum R C X Y n i j l ≐ z := by
    refine (sum_congr_bounded dotBody g (dotData R C X Y i j l) (pairT i z) n (.allI (.impI ?_))).eqTrans
      (sum_delta (var 1 : PTm 2) (x := z) hi)
    let s : PTm (k+1) := var 0
    let Δ := lt s (Syn.shift n) :: Γ.map Fm.shift
    let sh (u : PTm k) := Syn.shift u
    let C' := monicProductWord (pw (sh p) (sh h)) (sh D) (sh F)
    let R' := rawPacketFromTensor (pw (sh p) (sh h)) (sh D) C' (sh S)
    let I' := scaledPairingIdentity R' (sh P) (sh p) (sh f)
    let z' := entry (cell I' (sh i) (sh j)) (sh l)
    have prime' : Δ ⊢[PRAAx] prime (sh p) := (prime_shift hp).wk
    have hh' : Δ ⊢[PRAAx] le one (sh h) := (Order.shift_one_le hh).wk
    have hD' : Δ ⊢[PRAAx] le one (sh D) := (Order.shift_one_le hD).wk
    have hF' : Δ ⊢[PRAAx] lt (sh F) (pw (pw (sh p) (sh h)) (sh D)) := by
      simpa only [sh, Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk
    have rank' : Δ ⊢[PRAAx] le one (variableCount (sh P)) := by
      simpa only [sh, Syn.shift, variableCount, subst_sndT, subst_fstT] using (Order.shift_one_le rank).wk
    have hi' : Δ ⊢[PRAAx] lt (sh i) (exponentCount (sh P)) := by
      simpa only [sh, Syn.shift, subst_exponentCount] using (Order.shift_lt hi).wk
    have hj' : Δ ⊢[PRAAx] lt (sh j) (exponentCount (sh P)) := by
      simpa only [sh, Syn.shift, subst_exponentCount] using (Order.shift_lt hj).wk
    have hs' : Δ ⊢[PRAAx] lt s (exponentCount (sh P)) := by
      simpa only [Δ, n, sh, Syn.shift, subst_exponentCount] using (Prf.hyp0 : Δ ⊢[PRAAx] lt s (Syn.shift n))
    have degree' : Δ ⊢[PRAAx] lt (degree (sh P)) (pw (sh p) (sh f)) := by
      simpa only [sh, Syn.shift, degree, pw, subst_ap2, subst_sndT] using (Order.shift_lt degreeBound).wk
    have hl' : Δ ⊢[PRAAx] lt (sh l) (width R') := by
      simpa only [sh, Syn.shift, R, C, R', C', width, subst_fstT, subst_sndT, subst_rawPacketFromTensor, subst_monicProductWord,
        pw, subst_ap2] using (Order.shift_lt hl).wk
    have oneTerm := monic_pairing_diagonal_summand (sh P) (sh p) (sh h) (sh f) (sh D) (sh F) (sh S) (sh i) (sh j)
      s (sh l) prime' hh' hD' hF' rank' hi' hj' hs' degree' hl'
    have weight : Δ ⊢[PRAAx] inst2 g s (pairT (sh i) z') ≐ eqb (sh i) s*z' := by
      change Δ ⊢[PRAAx] inst2 (dB (var 1 : PTm 2)) s (pairT (sh i) z') ≐ eqb (sh i) s*z'
      rw [inst2_dB]
      exact congrMul (Common.congrEqb (fst_pair _ _) (.eqRefl s)) (snd_pair _ _)
    simpa only [Δ, s, sh, z, z', C, R, X, Y, I, C', R', I', Syn.shift, subst_pairT, subst_entry, subst_cell,
      subst_dotData, subst_pairingDiagonal, subst_dualPairingDiagonal, subst_scaledPairingIdentity,
      subst_rawPacketFromTensor, subst_monicProductWord, pw, subst_ap2] using oneTerm.eqTrans weight.eqSymm
  exact (residue_matrix_product_at R C X Y n i j l hi hj hl).eqTrans (congrAp2 remF total (.eqRefl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPairingDiagonalMatrix
