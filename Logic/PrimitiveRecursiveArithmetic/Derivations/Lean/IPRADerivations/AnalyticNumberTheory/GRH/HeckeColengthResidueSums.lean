import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd

/-!
# Weighted vector sums at Hecke residue precision

Add vectors over the same finite scalar ring. The weights used for the
determinant are the natural residues of the retained permutation signs.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSums

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open StandardArithmetic (eval_eq_single eval_sumF eval_inst2 eval_mul eval_rem holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open HeckeColengthResidueAlgebra (readResidueVector)
open HeckeColengthResidueAdd (sumVector sum_vector_at)
open TerminalJetResidueProducts (rem_sum_factor)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 230000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def weightedTerm (w t : PTm 2) (x j l : PTm k) : PTm k :=
  inst2 w j x * entry (inst2 t j x) l

ipra_subst weightedTerm [subst_inst2, subst_entry]

private def coordinateBody (w t : PTm 2) : PTm 2 :=
  weightedTerm w t (fstT (var 1)) (var 0) (sndT (var 1))

/-- One coordinate of the weighted sum, reduced at the same modulus. -/
def weightedCoordinate (w t : PTm 2) (q N x l : PTm k) : PTm k :=
  rem (ap2 (sumF (coordinateBody w t)) N (pairT x l)) q

ipra_subst weightedCoordinate [rem, subst_ap2, subst_pairT]

private def vectorBody (w t : PTm 2) : PTm 2 :=
  weightedCoordinate w t (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- Compute every coordinate of the same weighted sum. -/
def weightedVector (w t : PTm 2) (q D N x : PTm k) : PTm k :=
  sequence (vectorBody w t) D (pairT q (pairT N x))

ipra_subst weightedVector [subst_sequence, subst_pairT]

theorem weighted_vector_length (w t : PTm 2) (q D N x : PTm k) :
    Γ ⊢[PRAAx] length (weightedVector w t q D N x) ≐ D :=
  sequence_length _ _ _

theorem weighted_vector_at (w t : PTm 2) (q D N x l : PTm k) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (weightedVector w t q D N x) l ≐ weightedCoordinate w t q N x l := by
  refine (sequence_decode (vectorBody w t) hl).eqTrans ?_
  simp only [vectorBody, inst2, subst_weightedCoordinate, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := snd_pair (Γ := Γ) q (pairT N x)
  ipra_congr (weightedCoordinate w t (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair q (pairT N x), (congrFst h).eqTrans (fst_pair N x),
      (congrSnd h).eqTrans (snd_pair N x), .eqRefl l]

private theorem coordinate_body_at (w t : PTm 2) (x j l : PTm k) :
    Γ ⊢[PRAAx] inst2 (coordinateBody w t) j (pairT x l) ≐ weightedTerm w t x j l := by
  simp only [coordinateBody, inst2, subst_weightedTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (weightedTerm w t (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair x l, .eqRefl j, snd_pair x l]

/-- The actual weighted coordinate sum can be read using any body
proved to equal its literal weighted terms on the live interval. -/
theorem weighted_coordinate_as_residue_sum (w t f : PTm 2) (q N x y l : PTm k)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ inst2 f (var 0) (Syn.shift y) ≐
      inst2 w (var 0) (Syn.shift x) * entry (inst2 t (var 0) (Syn.shift x)) (Syn.shift l))) :
    Γ ⊢[PRAAx] weightedCoordinate w t q N x l ≐ rem (ap2 (sumF f) N y) q := by
  apply congrAp2 remF _ (.eqRefl q)
  refine sum_congr_bounded (coordinateBody w t) f (pairT x l) y N (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  have atTerm := coordinate_body_at (Γ := Δ) w t (Syn.shift x) (var 0) (Syn.shift l)
  simpa only [Δ, Syn.shift, subst_pairT] using atTerm.eqTrans (h.allOpen.wk.impE live).eqSymm

/-- Pull a fixed scalar out of a weighted residue sum when each
live vector coordinate has that scalar and the weights agree. -/
theorem weighted_coordinate_scale (w t : PTm 2) (q N a x y l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 w (var 0) (Syn.shift x) ≐ inst2 w (var 0) (Syn.shift y)) ⋏
      (entry (inst2 t (var 0) (Syn.shift x)) (Syn.shift l) ≐
        rem (Syn.shift a * entry (inst2 t (var 0) (Syn.shift y)) (Syn.shift l)) (Syn.shift q)))) :
    Γ ⊢[PRAAx] weightedCoordinate w t q N x l ≐ rem (a * weightedCoordinate w t q N y l) q := by
  let G := coordinateBody w t
  let hp := Common.pos_of_one_le hq
  refine (rem_sum_factor G G N q a (pairT x l) (pairT y l) hq ?_).eqTrans
    (rem_mul_congr hp (.eqRefl (rem a q)) (rem_rem' _ hp).eqSymm)
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let a' := Syn.shift a
  let x' := Syn.shift x
  let y' := Syn.shift y
  let l' := Syn.shift l
  let j : PTm (k+1) := var 0
  have here := h.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt j (Syn.shift N))
  have positive := Common.pos_of_one_le ((Order.shift_one_le hq).wk : Δ ⊢[PRAAx] le one q')
  have reduce : Δ ⊢[PRAAx] rem (weightedTerm w t x' j l') q' ≐ rem (a' * weightedTerm w t y' j l') q' := by
    unfold weightedTerm
    refine (rem_mul_congr positive (congrAp2 remF here.andE₁ (.eqRefl q'))
      (rem_eq_of_eq_rem positive here.andE₂)).eqTrans ?_
    exact congrAp2 remF (by ipra_ring) (.eqRefl q')
  have result := (congrAp2 remF (coordinate_body_at (Γ := Δ) w t x' j l') (.eqRefl q')).eqTrans
    (reduce.eqTrans (congrAp2 remF (congrMul (.eqRefl a') (coordinate_body_at w t y' j l').eqSymm) (.eqRefl q')))
  simpa only [Δ, G, q', a', x', y', l', j, Syn.shift, subst_pairT] using result

/-- The literal weighted coordinate is additive under pointwise
addition of the input vectors with unchanged weights. -/
theorem weighted_coordinate_add (w t : PTm 2) (q D N x y z l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 w (var 0) (Syn.shift x) ≐ inst2 w (var 0) (Syn.shift y)) ⋏
      (inst2 w (var 0) (Syn.shift x) ≐ inst2 w (var 0) (Syn.shift z)) ⋏
      (inst2 t (var 0) (Syn.shift x) ≐ sumVector (Syn.shift q) (Syn.shift D)
        (inst2 t (var 0) (Syn.shift y)) (inst2 t (var 0) (Syn.shift z))))) :
    Γ ⊢[PRAAx] weightedCoordinate w t q N x l ≐
      rem (weightedCoordinate w t q N y l + weightedCoordinate w t q N z l) q := by
  let G := coordinateBody w t
  have positive := Common.pos_of_one_le hq
  refine (rem_sum_add G G G q N (pairT x l) (pairT y l) (pairT z l) hq ?_).eqTrans
    (rem_add_rems _ _ positive)
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let D' := Syn.shift D
  let x' := Syn.shift x
  let y' := Syn.shift y
  let z' := Syn.shift z
  let l' := Syn.shift l
  let j : PTm (k+1) := var 0
  have hq' : Δ ⊢[PRAAx] le one q' := by simpa [Δ, q', Fm.shift, Syn.shift] using hq.shift.wk
  have hl' : Δ ⊢[PRAAx] lt l' D' := by
    simpa only [Δ, D', l', Fm.shift, Syn.shift, subst_lt] using hl.shift.wk
  have hp := Common.pos_of_one_le hq'
  have hAt := h.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt j (Syn.shift N))
  have column := (entry_congr hAt.andE₂.andE₂ (.eqRefl l')).eqTrans
    (sum_vector_at q' D' (inst2 t j y') (inst2 t j z') l' hl')
  have reduce : Δ ⊢[PRAAx] rem (weightedTerm w t x' j l') q' ≐
      rem (weightedTerm w t y' j l' + weightedTerm w t z' j l') q' := by
    unfold weightedTerm
    refine (rem_mul_congr hp (.eqRefl _) (rem_eq_of_eq_rem hp column)).eqTrans ?_
    exact congrAp2 remF ((mul_add _ _ _).eqTrans
      (congrAdd (congrMul hAt.andE₁ (.eqRefl _)) (congrMul hAt.andE₂.andE₁ (.eqRefl _)))) (.eqRefl q')
  have eq := (congrAp2 remF (coordinate_body_at (Γ := Δ) w t x' j l') (.eqRefl q')).eqTrans
    (reduce.eqTrans (congrAp2 remF (congrAdd (coordinate_body_at w t y' j l').eqSymm
      (coordinate_body_at w t z' j l').eqSymm) (.eqRefl q')))
  simpa only [Δ, G, q', x', y', z', l', j, Syn.shift, subst_pairT] using eq

/-- A weighted coordinate sum with one possibly nonzero term reduces
to that term at the original residue precision. -/
theorem weighted_coordinate_single (w t : PTm 2) (q N x l i : PTm k)
    (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
      entry (inst2 t (var 0) (Syn.shift x)) (Syn.shift l) ≐ zero)) :
    Γ ⊢[PRAAx] weightedCoordinate w t q N x l ≐
      rem (inst2 w i x * entry (inst2 t i x) l) q := by
  let G := coordinateBody w t
  have hSum : Γ ⊢[PRAAx] ap2 (sumF G) N (pairT x l) ≐ inst2 G i (pairT x l) := by
    refine (sum_congr_bounded G (dB G) (pairT x l) (pairT i (pairT x l)) N
      (.allI (.impI ?_))).eqTrans (sum_delta G hi)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let i' := Syn.shift i
    let x' := Syn.shift x
    let l' := Syn.shift l
    let p := pairT x' l'
    let a := weightedTerm w t x' (var 0) l'
    have plain : Δ ⊢[PRAAx] inst2 G (var 0) p ≐ a := coordinate_body_at w t x' (var 0) l'
    have masked : Δ ⊢[PRAAx] inst2 (dB G) (var 0) (pairT i' p) ≐ eqb i' (var 0) * a := by
      rw [inst2_dB]
      exact congrMul (Common.congrEqb (fst_pair i' p) (.eqRefl _))
        ((congrInst2 G (.eqRefl _) (snd_pair i' p)).eqTrans plain)
    have hTerms : Δ ⊢[PRAAx] inst2 G (var 0) p ≐ inst2 (dB G) (var 0) (pairT i' p) := by
      refine .orE (eq_or_ne i' (var 0)) ?_ ?_
      · exact plain.wk.eqTrans (((congrMul (eqb_of_eq Prf.hyp0) (.eqRefl a)).eqTrans
          (one_mul a)).eqSymm.eqTrans masked.wk.eqSymm)
      · have ne : (neg (i' ≐ var 0) :: Δ) ⊢[PRAAx] neg (var 0 ≐ i') :=
          .impI (.impE Prf.hyp0.wk Prf.hyp0.eqSymm)
        have z := ((h.allOpen.wk.wk).impE Prf.hyp0.wk).impE ne
        exact (plain.wk.eqTrans (mul_eq_zero_of_right z)).eqTrans
          ((masked.wk.eqTrans (mul_eq_zero_of_left (eqb_of_ne Prf.hyp0))).eqSymm)
    simpa only [Δ, i', p, x', l', Syn.shift, subst_pairT] using hTerms
  exact congrAp2 remF (hSum.eqTrans (coordinate_body_at w t x i l)) (.eqRefl q)

private theorem read_weighted_coordinate (w t : PTm 2) (q N x l : PTm k)
    (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    (termValue (weightedCoordinate w t q N x l) e : ZMod (termValue q e)) =
      ∑ j ∈ Finset.range (termValue N e), (termValue (inst2 w (num j) x) e : ZMod (termValue q e)) *
        (termValue (entry (inst2 t (num j) x) l) e : ZMod (termValue q e)) := by
  unfold weightedCoordinate
  rw [eval_rem _ _ e hq, ZMod.natCast_mod, eval_sumF, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  conv_lhs => rw [← eval_numeral j e, ← eval_inst2,
    StandardArithmetic.eval_eq e (coordinate_body_at w t x (num j) l)]
  rw [weightedTerm, eval_mul, Nat.cast_mul]

private theorem read_weighted_vector_at (w t : PTm 2) (q D N x : PTm k) (e : Fin k → ℕ)
    (l : Fin (termValue D e)) :
    termValue (entry (weightedVector w t q D N x) (num l.val)) e =
      termValue (weightedCoordinate w t q N x (num l.val)) e := by
  have hl : naturalTerms.Holds (lt (num l.val) D) e :=
    (holds_lt _ _ e).mpr (by simpa only [eval_numeral] using l.isLt)
  exact eval_eq_single e hl (weighted_vector_at w t q D N x (num l.val) Prf.hyp0)

/-- The literal coordinate program reads as the weighted sum in the
same target ring. -/
theorem weighted_vector_reads_sum {K : Type*} [CommRing K] {q : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue q e) →+* K) (w t : PTm 2) (D N x : PTm k)
    (hq : 0 < termValue q e) (basis : Fin (termValue D e) → K) :
    readResidueVector φ (weightedVector w t q D N x) D basis =
      ∑ j ∈ Finset.range (termValue N e),
        φ (termValue (inst2 w (num j) x) e) * readResidueVector φ (inst2 t (num j) x) D basis := by
  unfold readResidueVector
  simp_rw [read_weighted_vector_at, read_weighted_coordinate _ _ _ _ _ _ e hq, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [_root_.mul_assoc]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSums
