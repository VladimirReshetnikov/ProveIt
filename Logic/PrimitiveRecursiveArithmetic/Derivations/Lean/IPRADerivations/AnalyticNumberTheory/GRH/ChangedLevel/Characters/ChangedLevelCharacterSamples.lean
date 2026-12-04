import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelExponentPacketValidity
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootPhaseArithmetic
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterPrunedSampling

/-!
# Literal character samples under change of level

The generated exponent packet at the multiple has exactly the source
sample on units of the larger modulus and zero at all the other slots.
Both sides use the same Machin clock, so scaling the root order and
exponent gives a literal Gaussian rational equality.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelCharacterSamples

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt' gcd_rem)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalReciprocal (qone)
open GaussianRationalPowerAlgebra (qmul_commutative)
open CharacterRootObservation (rootSample rootSample_canonical subst_rootSample)
open CharacterRootPhaseArithmetic (rootSample_scale_order)
open NonprincipalExponentCoefficient (valueRow valueTable valueTable_entry subst_valueRow)
open GeneratedExponentTables (count block block_entry rawAt)
open RawExponentTableProgram (totientT)
open RawCharacterVerifier (nonzeroT)
open ChangedLevelExponentPacket (changedIndex liftDigit)
open ChangedLevelExponentPacketValidity (changedIndex_live changedIndex_digit source_support_at sourceDigit_read)
open ChangedLevelExponentPacketBounds (totient_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sample (q ordinal p N : PTm n) : PTm n :=
  let T := entry (block q) ordinal
  valueRow (sndT T) (fstT T) p (rem N q)

ipra_subst sample

theorem table_sample_at (q ordinal p N : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    let T := entry (block q) ordinal
    Γ ⊢[PRAAx] entry (valueTable (sndT T) q (fstT T) p) (rem N q) ≐ sample q ordinal p N :=
  valueTable_entry _ _ _ _ _ (rem_lt' hq N)

private theorem row_zero (C h p r : PTm n) (hd : Γ ⊢[PRAAx] entry C r ≐ zero) :
    Γ ⊢[PRAAx] valueRow C h p r ≐ qzero := by
  let d := entry C r
  let ζ := rootSample p h (monus d one)
  have bit := (congrMonus (.eqRefl one) (eqb_of_eq hd)).eqTrans (monus_self one)
  have hp : Γ ⊢[PRAAx] StandardGaussianFiniteFolds.naturalPoint (nonzeroT d) ≐ qzero := by
    change Γ ⊢[PRAAx] StandardGaussianFiniteFolds.naturalPoint (monus one (eqb (entry C r) zero)) ≐
      StandardGaussianFiniteFolds.naturalPoint zero
    ipra_congr (StandardGaussianFiniteFolds.naturalPoint (var 0) : PTm 1)
      with [bit] using [NonprincipalExponentCoefficient.subst_naturalPoint]
  exact (qmul_congr hp (.eqRefl ζ)).eqTrans (qmul_zero_left ζ)

private theorem row_root (C h p r : PTm n) (hb : Γ ⊢[PRAAx] nonzeroT (entry C r) ≐ one) :
    Γ ⊢[PRAAx] valueRow C h p r ≐ rootSample p h (monus (entry C r) one) := by
  let ζ := rootSample p h (monus (entry C r) one)
  have hp : Γ ⊢[PRAAx] StandardGaussianFiniteFolds.naturalPoint (nonzeroT (entry C r)) ≐ qone := by
    change Γ ⊢[PRAAx] StandardGaussianFiniteFolds.naturalPoint (nonzeroT (entry C r)) ≐
      StandardGaussianFiniteFolds.naturalPoint one
    ipra_congr (StandardGaussianFiniteFolds.naturalPoint (var 0) : PTm 1)
      with [hb] using [NonprincipalExponentCoefficient.subst_naturalPoint]
  exact (qmul_congr hp (.eqRefl ζ)).eqTrans ((qmul_commutative qone ζ).eqTrans
    (GaussianReciprocalHorner.qmul_one_right ζ (rootSample_canonical _ _ _)))

/-- The surviving source samples read back exactly at the computed
larger-level ordinal, even though the stored root order changes. -/
theorem induced_sample (q Q ordinal p N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hd : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt ordinal (count q)) :
    Γ ⊢[PRAAx] sample Q (changedIndex q Q ordinal) p N ≐
      sel (eqb (gcd N Q) one) (sample q ordinal p N) qzero := by
  let T := entry (block q) ordinal
  let U := entry (block Q) (changedIndex q Q ordinal)
  let C := sndT T
  let D := sndT U
  let r := rem N Q
  let s := rem N q
  let h := totientT q
  let H := totientT Q
  let v := quo H h
  let d := entry C s
  let e := monus d one
  have hr : Γ ⊢[PRAAx] lt r Q := rem_lt' hQ N
  have hs : Γ ⊢[PRAAx] lt s q := rem_lt' hq N
  have atTarget := changedIndex_digit hq hQ hd hi r hr
  have er : Γ ⊢[PRAAx] rem r q ≐ s := Division.rem_rem_of_mul hq hQ (eq_of_dvd' hq hd)
  have gc : Γ ⊢[PRAAx] gcd r Q ≐ gcd N Q := gcd_rem hQ N
  have srcOrd : Γ ⊢[PRAAx] fstT T ≐ h := (congrFst (block_entry q ordinal hi)).eqTrans (fst_pair _ _)
  have tgtOrd : Γ ⊢[PRAAx] fstT U ≐ H :=
    (congrFst (changedIndex_live hq hQ hd hi).andE₂).eqTrans (fst_pair _ _)
  refine .orE (eq_or_ne (gcd N Q) one) ?_ ?_
  · let Δ := (gcd N Q ≐ one) :: Γ
    have unitQ : Δ ⊢[PRAAx] gcd r Q ≐ one := gc.wk.eqTrans Prf.hyp0
    have unitSource : Δ ⊢[PRAAx] gcd s q ≐ one :=
      ChangedLevelUnitProducts.unit_project hq.wk hd.wk Prf.hyp0
    have digit : Δ ⊢[PRAAx] entry D r ≐ succ (e*v) :=
      atTarget.wk.eqTrans ((congrMul (eqb_of_eq unitQ)
        (congrSucc (congrMul (congrMonus (entry_congr (.eqRefl C) er.wk) (.eqRefl one)) (.eqRefl v)))).eqTrans
          (one_mul _))
    have rawBit := (source_support_at q ordinal s hi.wk hs.wk).eqTrans (eqb_of_eq unitSource)
    have sourceBit : Δ ⊢[PRAAx] nonzeroT d ≐ one :=
      (congrMonus (.eqRefl one) (Common.congrEqb (sourceDigit_read q ordinal s hi.wk hs.wk) (.eqRefl zero))).eqTrans rawBit
    have digitNe : Δ ⊢[PRAAx] neg (entry D r ≐ zero) :=
      .impI (succ_ne_zero' _ (digit.wk.eqSymm.eqTrans Prf.hyp0))
    have targetBit : Δ ⊢[PRAAx] nonzeroT (entry D r) ≐ one :=
      (congrMonus (.eqRefl one) (eqb_of_ne digitNe)).eqTrans (monus_zero one)
    have hscl := totient_scale (Γ := Δ) q Q hq.wk hQ.wk hd.wk
    have hpos : Δ ⊢[PRAAx] le one h := Common.one_le_of_pos (Order.phi_pos hq.wk)
    have ord : Δ ⊢[PRAAx] fstT U ≐ v*h := tgtOrd.wk.eqTrans (hscl.andE₂.eqTrans (mul_comm _ _))
    have expon : Δ ⊢[PRAAx] monus (entry D r) one ≐ v*e :=
      (congrMonus digit (.eqRefl _)).eqTrans
        ((succ_monus_succ _ _).eqTrans ((monus_zero _).eqTrans (mul_comm _ _)))
    have trg : Δ ⊢[PRAAx] rootSample p (fstT U) (monus (entry D r) one) ≐ rootSample p (v*h) (v*e) := by
      ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, ord, expon]
    have src : Δ ⊢[PRAAx] rootSample p h e ≐ rootSample p (fstT T) e := by
      ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, srcOrd.wk.eqSymm, .eqRefl e]
    exact (row_root D (fstT U) p r targetBit).eqTrans
      (trg.eqTrans ((rootSample_scale_order p h e v hpos hscl.andE₁).eqTrans
        (src.eqTrans ((row_root C (fstT T) p s sourceBit).eqSymm.eqTrans
          (sel_one (eqb_of_eq Prf.hyp0)).eqSymm))))
  · have unitQ := eqb_of_ne (show ((neg (gcd N Q ≐ one)) :: Γ) ⊢[PRAAx] neg (gcd r Q ≐ one) from
      .impI (.impE Prf.hyp1 (gc.wk.wk.eqSymm.eqTrans Prf.hyp0)))
    have dz := atTarget.wk.eqTrans ((congrMul unitQ (.eqRefl _)).eqTrans (zero_mul _))
    exact (row_zero D (fstT U) p r dz).eqTrans (sel_zero (eqb_of_ne Prf.hyp0)).eqSymm

open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open CorrectedCharacterScheduledTail (tableData subst_tableData body_at)
open CorrectedCharacterWeightedTail (body)
open ComplexQuarticVariation (weightedPhase)
open GaussianRationalFiniteSum (sum sum_congr_bounded termsEqual)
open RawCharacterPrunedSampling (shortPrefix)

private theorem subst_sel {k : ℕ} (σ : Fin n → PTm k) (u v w : PTm n) :
    Syn.subst σ (sel u v w) = sel (Syn.subst σ u) (Syn.subst σ v) (Syn.subst σ w) := by
  simp only [sel,PTm.subst_add,PTm.subst_mul,PTm.subst_monus,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

private theorem sel_zero_congr {u u' v v' : PTm n}
    (hu : Γ ⊢[PRAAx] u ≐ u') (hv : Γ ⊢[PRAAx] v ≐ v') :
    Γ ⊢[PRAAx] sel u v qzero ≐ sel u' v' qzero :=
  congrAdd (congrMul hu hv) (congrMul (congrMonus (.eqRefl _) hu) (.eqRefl _))

private def filteredBody : PTm 2 :=
  sel (eqb (gcd (succ (var 0)) (fstT (var 1))) one) (inst2 body (var 0) (sndT (var 1))) qzero

private def prefixData (q ordinal c K p a b tpos tneg den : PTm n) : PTm n :=
  let T := entry (block q) ordinal
  tableData (valueTable (sndT T) q (fstT T) c) q K p a b tpos tneg den

ipra_subst prefixData

/-- The original divisor prefix with exactly the rows retained by the
larger modulus. The filter uses the literal coprimality bit. -/
def filteredPrefix (N q Q ordinal c K p a b tpos tneg den : PTm n) : PTm n :=
  sum filteredBody N (pairT Q (prefixData q ordinal c K p a b tpos tneg den))

ipra_subst filteredPrefix

private theorem filtered_body_at (Q x i : PTm n) : Γ ⊢[PRAAx]
    inst2 filteredBody i (pairT Q x) ≐
      sel (eqb (gcd (succ i) Q) one) (inst2 body i x) qzero := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT Q x] filteredBody ≐ _
  simp only [filteredBody,subst_sel,subst_eqb,subst_gcd',subst_fstT,subst_sndT,subst_inst2,
    GaussianRationalHorner.subst_qzero,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,
    one,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact sel_zero_congr
    (Common.congrEqb (LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep.congrGcd (.eqRefl _) (fst_pair Q x)) (.eqRefl _))
    (congrInst2 body (.eqRefl i) (snd_pair Q x))

private theorem product_filter (N Q u v w : PTm n)
    (h : Γ ⊢[PRAAx] u ≐ sel (eqb (gcd N Q) one) v qzero) :
    Γ ⊢[PRAAx] qmul u w ≐ sel (eqb (gcd N Q) one) (qmul v w) qzero := by
  refine .orE (eq_or_ne (gcd N Q) one) ?_ ?_
  · have bit := eqb_of_eq (Prf.hyp0 : ((gcd N Q ≐ one) :: Γ) ⊢[PRAAx] gcd N Q ≐ one)
    exact (qmul_congr (h.wk.eqTrans (sel_one bit)) (.eqRefl _)).eqTrans (sel_one bit).eqSymm
  · have bit := eqb_of_ne (Prf.hyp0 : (neg (gcd N Q ≐ one) :: Γ) ⊢[PRAAx] neg (gcd N Q ≐ one))
    exact (qmul_congr (h.wk.eqTrans (sel_zero bit)) (.eqRefl _)).eqTrans
      ((qmul_zero_left _).eqTrans (sel_zero bit).eqSymm)

private theorem prefix_row (q Q ordinal c K p a b tpos tneg den i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hd : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt ordinal (count q)) :
    Γ ⊢[PRAAx] inst2 body i (prefixData Q (changedIndex q Q ordinal) c K p a b tpos tneg den) ≐
      inst2 filteredBody i (pairT Q (prefixData q ordinal c K p a b tpos tneg den)) := by
  let T := entry (block q) ordinal
  let j := changedIndex q Q ordinal
  let U := entry (block Q) j
  let G := valueTable (sndT T) q (fstT T) c
  let H := valueTable (sndT U) Q (fstT U) c
  let N := succ i
  have sourceRow := body_at (Γ := Γ) G q K p a b tpos tneg den i
  have targetRow := body_at (Γ := Γ) H Q K p a b tpos tneg den i
  have asked := induced_sample q Q ordinal c N hq hQ hd hi
  have left := table_sample_at Q j c N hQ
  have right := table_sample_at q ordinal c N hq
  have rightSel : Γ ⊢[PRAAx] sel (eqb (gcd N Q) one) (sample q ordinal c N) qzero ≐
      sel (eqb (gcd N Q) one) (entry G (rem N q)) qzero := by
    exact sel_zero_congr (.eqRefl _) right.eqSymm
  have filt := product_filter N Q _ _ (weightedPhase K p a b tpos tneg den N)
    (left.eqTrans (asked.eqTrans rightSel))
  have align : Γ ⊢[PRAAx] sel (eqb (gcd N Q) one)
      (qmul (entry G (rem N q)) (weightedPhase K p a b tpos tneg den N)) qzero ≐
      sel (eqb (gcd N Q) one) (inst2 body i (prefixData q ordinal c K p a b tpos tneg den)) qzero := by
    exact sel_zero_congr (.eqRefl _) sourceRow.eqSymm
  exact targetRow.eqTrans (filt.eqTrans (align.eqTrans (filtered_body_at Q _ i).eqSymm))

private theorem subst_changedIndex {k : ℕ} (σ : Fin n → PTm k) (q Q ordinal : PTm n) :
    Syn.subst σ (changedIndex q Q ordinal) =
      changedIndex (Syn.subst σ q) (Syn.subst σ Q) (Syn.subst σ ordinal) := by
  simp only [changedIndex,GeneratedExponentTables.indexOfRaw,LeanProofs.IPRA.Foundations.FilteredEnumeration.rank,
    subst_ap2,ChangedLevelExponentPacketValidity.subst_changedRaw]

/-- The literal raw short prefix of the induced character is exactly the
coprime-filtered prefix of the divisor character at all shared clocks. -/
theorem induced_short_prefix (N q Q ordinal c K p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hd : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt ordinal (count q)) :
    Γ ⊢[PRAAx] shortPrefix N Q (changedIndex q Q ordinal) c K p a b tpos tneg den ≐
      filteredPrefix N q Q ordinal c K p a b tpos tneg den := by
  refine GaussianRationalFiniteSum.sum_congr_bounded body filteredBody N
    (prefixData Q (changedIndex q Q ordinal) c K p a b tpos tneg den)
    (pairT Q (prefixData q ordinal c K p a b tpos tneg den)) (.allI (.impI ?_))
  let sh (t : PTm n) := Syn.shift t
  have hqs : Γ.map Fm.shift ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
    simpa only [sh,Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift
  have hQs : Γ.map Fm.shift ⊢[PRAAx] sh Q ≐ succ (pred (sh Q)) := by
    simpa only [sh,Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hQ.shift
  have hds : Γ.map Fm.shift ⊢[PRAAx] dvd (sh q) (sh Q) := by
    simpa [sh,Fm.shift,Syn.shift] using hd.shift
  have his : Γ.map Fm.shift ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
    simpa [sh,Fm.shift,Syn.shift] using hi.shift
  simpa only [sh,termsEqual,Syn.shift,subst_prefixData,subst_changedIndex,subst_pairT] using
    prefix_row (sh q) (sh Q) (sh ordinal) (sh c) (sh K) (sh p) (sh a) (sh b)
      (sh tpos) (sh tneg) (sh den) (var 0) hqs.wk hQs.wk hds.wk his.wk

theorem induced_sample_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (((var 0 ≐ succ (pred (var 0))) ⋏ (var 1 ≐ succ (pred (var 1))) ⋏ dvd (var 0) (var 1) ⋏
        lt (var 2) (count (var 0))) ⟶
      sample (var 1) (changedIndex (var 0) (var 1) (var 2)) (var 3) (var 4) ≐
        sel (eqb (gcd (var 4) (var 1)) one) (sample (var 0) (var 2) (var 3) (var 4)) qzero) :=
  closeUniv 5 (.impI (induced_sample _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelCharacterSamples
