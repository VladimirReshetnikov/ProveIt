import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicTensorPrime

/-!
# The original prime action is contraction in the computed prime tensor

Read the packet dimensions and literal coefficient addresses. Compare
the same output slice of both tensors and keep the original row input
and prime word throughout the contraction.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrimeTensorContraction

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicTensorPrime (monic_product_word_prime_at)
open HeckeColengthMonicWordLift (liftMonicWord subst_liftMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable product_table_coordinate_at)
open HeckeColengthPrimeInverse (primeWordAction)
open HeckeColengthPrimePrecision (prime_word_action_reduce_precision_at)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_vector_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalFiniteAlgebraEmbedding (basisProductEntry subst_basisProductEntry)
open TerminalJetResidueProducts (equalResidueSlice product_coordinate_congr_residue_slice)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 560000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The generated raw packet uses the original monic tensor digit
at the original basis width and packed address. -/
theorem generated_monic_table_at (q D F S i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i D) (hj : Γ ⊢[PRAAx] lt j D) (hl : Γ ⊢[PRAAx] lt l D) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    Γ ⊢[PRAAx] basisProductEntry (productTable P C) i j l ≐ digit q C (l+D*(j+D*i)) := by
  intro C P
  let d := width P
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have dEq : Γ ⊢[PRAAx] d ≐ D := fields.andE₂.andE₁
  have addr : Γ ⊢[PRAAx] l+d*(j+d*i) ≐ l+D*(j+D*i) :=
    congrAdd (.eqRefl l) (congrMul dEq (congrAdd (.eqRefl j) (congrMul dEq (.eqRefl i))))
  exact (product_table_coordinate_at P C i j l (lt_congr (.eqRefl i) dEq.eqSymm hi)
    (lt_congr (.eqRefl j) dEq.eqSymm hj) (lt_congr (.eqRefl l) dEq.eqSymm hl)).eqTrans
    (digit_congr fields.andE₁ (.eqRefl C) addr)

private theorem generated_monic_prime_slice (q p m D F S s l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hpq : Γ ⊢[PRAAx] le p q)
    (multiple : Γ ⊢[PRAAx] q ≐ p*m) (hD : Γ ⊢[PRAAx] le one D) (hl : Γ ⊢[PRAAx] lt l D) :
    let Fq := liftMonicWord p q D F
    let Cq := monicProductWord q D Fq
    let Cp := monicProductWord p D F
    let Pq := rawPacketFromTensor q D Cq S
    let Pp := rawPacketFromTensor p D Cp s
    Γ ⊢[PRAAx] equalResidueSlice p D l (productTable Pq Cq) (productTable Pp Cp) := by
  intro Fq Cq Cp Pq Pp
  refine .allI (.impI (.allI (.impI ?_)))
  let q'' := Syn.shift (Syn.shift q)
  let p'' := Syn.shift (Syn.shift p)
  let m'' := Syn.shift (Syn.shift m)
  let D'' := Syn.shift (Syn.shift D)
  let F'' := Syn.shift (Syn.shift F)
  let S'' := Syn.shift (Syn.shift S)
  let s'' := Syn.shift (Syn.shift s)
  let l'' := Syn.shift (Syn.shift l)
  let i : PTm (k+2) := var 1
  let j : PTm (k+2) := var 0
  let Δ := lt j D'' :: (lt (var 0) (Syn.shift D) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i D'' := by
    have raw : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift D)).shift := Prf.hyp0.wk
    simpa only [i, D'', Fm.shift, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using raw
  have hj : Δ ⊢[PRAAx] lt j D'' := Prf.hyp0
  have hl' : Δ ⊢[PRAAx] lt l'' D'' := (Order.shift_lt (Order.shift_lt hl)).wk.wk
  have hq' : Δ ⊢[PRAAx] le two q'' := (shift_two_le (shift_two_le hq)).wk.wk
  have hp' : Δ ⊢[PRAAx] le two p'' := (shift_two_le (shift_two_le hp)).wk.wk
  have order : Δ ⊢[PRAAx] le p'' q'' := (Order.shift_le (Order.shift_le hpq)).wk.wk
  have multiple' : Δ ⊢[PRAAx] q'' ≐ p''*m'' := by
    simpa only [Δ, List.map_cons, q'', p'', m'', Fm.shift, Fm.subst_eq, Syn.shift, PTm.subst_mul] using multiple.shift.shift.wk.wk
  have readq := generated_monic_table_at q'' D'' (liftMonicWord p'' q'' D'' F'') S'' i j l'' hi hj hl'
  have readp := generated_monic_table_at p'' D'' F'' s'' i j l'' hi hj hl'
  have agrees := monic_product_word_prime_at q'' p'' m'' D'' F'' i j l'' hq' hp' order multiple'
    (Order.shift_one_le (Order.shift_one_le hD)).wk.wk hi hj hl'
  have reduced : Δ ⊢[PRAAx] rem (digit p'' (monicProductWord p'' D'' F'') (l''+D''*(j+D''*i))) p'' ≐
      digit p'' (monicProductWord p'' D'' F'') (l''+D''*(j+D''*i)) :=
    rem_rem' _ (Common.pos_of_one_le (le_trans le_one_two hp'))
  have result := (congrAp2 remF readq (.eqRefl p'')).eqTrans
    (agrees.eqTrans (reduced.eqSymm.eqTrans (congrAp2 remF readp.eqSymm (.eqRefl p''))))
  simpa only [Δ, Fq, Cq, Cp, Pq, Pp, q'', p'', D'', F'', S'', s'', l'', i, j, Syn.shift, subst_basisProductEntry,
    subst_productTable, subst_rawPacketFromTensor, subst_monicProductWord, subst_liftMonicWord] using result

/-- Each digit of the literal prime word action is computed by the
same row in the tensor generated directly at the residue prime. -/
theorem prime_word_action_of_lifted_monic_at (q p m D F S s A W l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hpq : Γ ⊢[PRAAx] le p q)
    (multiple : Γ ⊢[PRAAx] q ≐ p*m) (hD : Γ ⊢[PRAAx] le one D) (hl : Γ ⊢[PRAAx] lt l D) :
    let Cq := monicProductWord q D (liftMonicWord p q D F)
    let Cp := monicProductWord p D F
    let Pq := rawPacketFromTensor q D Cq S
    let Pp := rawPacketFromTensor p D Cp s
    Γ ⊢[PRAAx] digit p (primeWordAction Pq Cq p A W) l ≐
      entry (productVector p (productTable Pp Cp) D A (residueWordVector p D W)) l := by
  intro Cq Cp Pq Pp
  let d := width Pq
  let B := residueWordVector p D W
  let Tq := productTable Pq Cq
  let Tp := productTable Pp Cp
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D Cq S
  have dEq : Γ ⊢[PRAAx] d ≐ D := fields.andE₂.andE₁
  have pos : Γ ⊢[PRAAx] le one (modulus Pq) :=
    le_congr (.eqRefl one) fields.andE₁.eqSymm (le_trans le_one_two hq)
  have pPos : Γ ⊢[PRAAx] le one p := le_trans le_one_two hp
  have source := prime_word_action_reduce_precision_at Pq Cq p m A W l pos pPos
    (fields.andE₁.eqTrans multiple) (lt_congr (.eqRefl l) dEq.eqSymm hl)
  have atWidth : Γ ⊢[PRAAx] productVector p Tq d A (residueWordVector p d W) ≐ productVector p Tq D A B := by
    unfold B
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (residueWordVector (var 0) (var 2) (var 4)) : PTm 5)
      with [.eqRefl p, .eqRefl Tq, dEq, .eqRefl A, .eqRefl W]
  have slice : Γ ⊢[PRAAx] equalResidueSlice p D l Tq Tp :=
    generated_monic_prime_slice q p m D F S s l hq hp hpq multiple hD hl
  have product := product_coordinate_congr_residue_slice p Tq Tp D A B A B l pPos
    (.allI (.impI (.eqRefl _))) (.allI (.impI (.eqRefl _))) slice
  exact source.eqTrans ((entry_congr atWidth (.eqRefl l)).eqTrans
    ((product_vector_at p Tq D A B l hl).eqTrans (product.eqTrans (product_vector_at p Tp D A B l hl).eqSymm)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrimeTensorContraction
