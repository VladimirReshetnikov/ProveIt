import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicPrimeReduction

/-!
# Prime reduction through the actual bounded long-division loop

The induction compares the packed lower-precision word with the
literal prime remainder. This keeps the induction quantifier-free
while the live coefficient readback remains available at each step.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicPrimeDivision

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.SequenceComposition (add_lt_left)
open HeckeColengthMonicPrimeReduction (primeWordAgreement subst_primeWordAgreement monic_prime_step_at)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector pack_residue_vector_at pack_residue_vector_lt)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 760000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def lowerWord (q p N A : PTm k) : PTm k :=
  packResidueVector p N (residueWordVector q N A)

ipra_subst lowerWord [subst_packResidueVector, residueWordVector, subst_digitRows]

private theorem lower_word_at (q p N A l : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] coef p (lowerWord q p N A) l ≐ rem (coef q A l) p :=
  (pack_residue_vector_at p N (residueWordVector q N A) l hp hl).eqTrans
    (congrAp2 remF (residue_word_vector_at q N A l hl) (.eqRefl p))

private theorem equality_from_agreement (q p N A B : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (fit : Γ ⊢[PRAAx] lt B (pw p N))
    (agreement : Γ ⊢[PRAAx] primeWordAgreement q p N A B) :
    Γ ⊢[PRAAx] lowerWord q p N A ≐ B := by
  refine word_ext hp (pack_residue_vector_lt p N (residueWordVector q N A) hp) fit ?_
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let l : PTm (k+1) := var 0
  let q' := Syn.shift q
  let p' := Syn.shift p
  let N' := Syn.shift N
  let A' := Syn.shift A
  let B' := Syn.shift B
  have live : Δ ⊢[PRAAx] lt l N' := Prf.hyp0
  have digit' : Δ ⊢[PRAAx] rem (coef q' A' l) p' ≐ coef p' B' l := agreement.allOpen.wk.impE live
  simpa only [Δ, l, q', p', N', A', B', Syn.shift, subst_lowerWord] using
    (lower_word_at q' p' N' A' l (Order.shift_one_le hp).wk live).eqTrans digit'

private theorem agreement_from_equality (q p N A B : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (eq : Γ ⊢[PRAAx] lowerWord q p N A ≐ B) :
    Γ ⊢[PRAAx] primeWordAgreement q p N A B := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let l : PTm (k+1) := var 0
  let q' := Syn.shift q
  let p' := Syn.shift p
  let N' := Syn.shift N
  let A' := Syn.shift A
  let B' := Syn.shift B
  have live : Δ ⊢[PRAAx] lt l N' := Prf.hyp0
  have words : Δ ⊢[PRAAx] lowerWord q' p' N' A' ≐ B' := by
    simpa only [q', p', N', A', B', Fm.shift, Fm.subst_eq, Syn.shift, subst_lowerWord] using eq.shift.wk
  exact (lower_word_at q' p' N' A' l (Order.shift_one_le hp).wk live).eqSymm.eqTrans
    (digit_congr (.eqRefl p') words (.eqRefl l))

private theorem lower_step_eq (q p m N d Fq Fp Rq Rp s cq cp : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (multiple : Γ ⊢[PRAAx] q ≐ p*m)
    (rel : Γ ⊢[PRAAx] primeWordAgreement q p d Fq Fp)
    (word : Γ ⊢[PRAAx] primeWordAgreement q p N Rq Rp)
    (hcq : Γ ⊢[PRAAx] le cq q) (hcp : Γ ⊢[PRAAx] le cp p)
    (clear : Γ ⊢[PRAAx] rem cq p ≐ rem cp p) :
    Γ ⊢[PRAAx] lowerWord q p N (stepTm q N d Fq Rq s cq) ≐ stepTm p N d Fp Rp s cp := by
  refine equality_from_agreement q p N _ _ hp (step_lt _ _ _ _ _ _ _ hp) (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let l : PTm (k+1) := var 0
  let q' := Syn.shift q
  let p' := Syn.shift p
  let m' := Syn.shift m
  let N' := Syn.shift N
  let d' := Syn.shift d
  let Fq' := Syn.shift Fq
  let Fp' := Syn.shift Fp
  let Rq' := Syn.shift Rq
  let Rp' := Syn.shift Rp
  let s' := Syn.shift s
  let cq' := Syn.shift cq
  let cp' := Syn.shift cp
  have live : Δ ⊢[PRAAx] lt l N' := Prf.hyp0
  have multiple' : Δ ⊢[PRAAx] q' ≐ p'*m' := by
    simpa only [q', p', m', Fm.shift, Fm.subst_eq, Syn.shift, PTm.subst_mul] using multiple.shift.wk
  have rel' : Δ ⊢[PRAAx] primeWordAgreement q' p' d' Fq' Fp' := by
    simpa only [q', p', d', Fq', Fp', Fm.shift, Syn.shift, subst_primeWordAgreement] using rel.shift.wk
  have word' : Δ ⊢[PRAAx] primeWordAgreement q' p' N' Rq' Rp' := by
    simpa only [q', p', N', Rq', Rp', Fm.shift, Syn.shift, subst_primeWordAgreement] using word.shift.wk
  have clear' : Δ ⊢[PRAAx] rem cq' p' ≐ rem cp' p' := by
    simpa only [cq', cp', p', Fm.shift, Fm.subst_eq, Syn.shift, rem, subst_ap2] using clear.shift.wk
  have step := monic_prime_step_at q' p' m' N' d' Fq' Fp' Rq' Rp' s' cq' cp' l
    (Order.shift_one_le hq).wk (Order.shift_one_le hp).wk multiple' live
    (Order.shift_le hcq).wk (Order.shift_le hcp).wk rel' word' clear'
  simpa only [Δ, l, q', p', N', d', Fq', Fp', Rq', Rp', s', cq', cp', Syn.shift, stepTm, subst_seven] using step

private theorem monic_prime_division_advance (q p m d K Fq Fp Aq Ap t : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (multiple : Γ ⊢[PRAAx] q ≐ p*m)
    (rel : Γ ⊢[PRAAx] primeWordAgreement q p d Fq Fp) (ht : Γ ⊢[PRAAx] lt t K)
    (old : Γ ⊢[PRAAx] lowerWord q p (d+K) (remAt q d K Fq Aq t) ≐ remAt p d K Fp Ap t) :
    Γ ⊢[PRAAx] lowerWord q p (d+K) (remAt q d K Fq Aq (succ t)) ≐ remAt p d K Fp Ap (succ t) := by
  let N := d+K
  let Rq := remAt q d K Fq Aq t
  let Rp := remAt p d K Fp Ap t
  let s := monus K (succ t)
  let top := s+d
  let cq := coef q Rq top
  let cp := coef p Rp top
  have within : Γ ⊢[PRAAx] lt s K :=
    lt_congr (add_zero s) ((add_comm s (succ t)).eqTrans (eq_add_of_le ht).eqSymm)
      (add_lt_left s (Order.lt_succ_of_le (zero_le t)))
  have topLive : Γ ⊢[PRAAx] lt top N := lt_congr (add_comm d s) (.eqRefl N) (add_lt_left d within)
  have word := agreement_from_equality q p N Rq Rp hp old
  have atTop : Γ ⊢[PRAAx] lt top N ⟶ rem cq p ≐ cp := by
    ipra_simpa_inst [primeWordAgreement, coef, rem, quo, pw, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_ap2,
      cq, cp] using Prf.allE top word
  have clear := (rem_eq_of_eq_rem (Common.pos_of_one_le hp) (atTop.impE topLive).eqSymm).eqSymm
  have localEq := lower_step_eq q p m N d Fq Fp Rq Rp s cq cp hq hp multiple rel word
    (le_of_lt (coef_lt q Rq top hq)) (le_of_lt (coef_lt p Rp top hp)) clear
  have wide : Γ ⊢[PRAAx] lowerWord q p N (remAt q d K Fq Aq (succ t)) ≐ lowerWord q p N (stepTm q N d Fq Rq s cq) := by
    ipra_congr (lowerWord (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl q, .eqRefl p, .eqRefl N, remAt_succ q d K Fq Aq t]
  exact wide.eqTrans (localEq.eqTrans (remAt_succ p d K Fp Ap t).eqSymm)

/-- The original long-division loop preserves agreement at the
prime from its input word to the final remainder. -/
theorem monic_prime_division_agreement (q p m d K Fq Fp Aq Ap : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (multiple : Γ ⊢[PRAAx] q ≐ p*m)
    (rel : Γ ⊢[PRAAx] primeWordAgreement q p d Fq Fp)
    (word : Γ ⊢[PRAAx] primeWordAgreement q p (d+K) Aq Ap) (fit : Γ ⊢[PRAAx] lt Ap (pw p (d+K))) :
    Γ ⊢[PRAAx] primeWordAgreement q p (d+K) (remAt q d K Fq Aq K) (remAt p d K Fp Ap K) := by
  let q' := Syn.shift q
  let p' := Syn.shift p
  let m' := Syn.shift m
  let d' := Syn.shift d
  let K' := Syn.shift K
  let Fq' := Syn.shift Fq
  let Fp' := Syn.shift Fp
  let Aq' := Syn.shift Aq
  let Ap' := Syn.shift Ap
  let t : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := lowerWord q' p' (d'+K') (remAt q' d' K' Fq' Aq' t) ≐ remAt p' d' K' Fp' Ap' t
  have atK : Γ ⊢[PRAAx] I.subst (Syn.inst K) := by
    refine qfIndUpTo K trivial ?_ ?_
    · have first : Γ ⊢[PRAAx] lowerWord q p (d+K) (remAt q d K Fq Aq zero) ≐ lowerWord q p (d+K) Aq := by
        ipra_congr (lowerWord (var 0) (var 1) (var 2) (var 3) : PTm 4)
          with [.eqRefl q, .eqRefl p, .eqRefl (d+K), remAt_zero q d K Fq Aq]
      have base := first.eqTrans ((equality_from_agreement q p (d+K) Aq Ap hp fit word).eqTrans
        (remAt_zero p d K Fp Ap).eqSymm)
      simpa only [I, q', p', d', K', Fq', Fp', Aq', Ap', t, Fm.subst_eq, subst_lowerWord, subst_remAt, PTm.subst_add,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt t K' :: I :: Γ.map Fm.shift
      have old : Δ ⊢[PRAAx] I := Prf.hyp0.wk
      have live : Δ ⊢[PRAAx] lt t K' := Prf.hyp0
      have multiple' : Δ ⊢[PRAAx] q' ≐ p'*m' := by
        simpa only [q', p', m', Fm.shift, Fm.subst_eq, Syn.shift, PTm.subst_mul] using multiple.shift.wk.wk
      have rel' : Δ ⊢[PRAAx] primeWordAgreement q' p' d' Fq' Fp' := by
        simpa only [q', p', d', Fq', Fp', Fm.shift, Syn.shift, subst_primeWordAgreement] using rel.shift.wk.wk
      have step := monic_prime_division_advance q' p' m' d' K' Fq' Fp' Aq' Ap' t
        (Order.shift_one_le hq).wk.wk (Order.shift_one_le hp).wk.wk multiple' rel' live old
      simpa only [Δ, I, q', p', d', K', Fq', Fp', Aq', Ap', t, Fm.subst_eq, subst_lowerWord, subst_remAt, PTm.subst_add,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift] using step
  apply agreement_from_equality _ _ _ _ _ hp
  simpa only [I, q', p', d', K', Fq', Fp', Aq', Ap', t, Fm.subst_eq, subst_lowerWord, subst_remAt, PTm.subst_add,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using atK

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicPrimeDivision
