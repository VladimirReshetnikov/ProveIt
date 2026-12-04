import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelNamedFactorTransport
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeProduct
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeChainBounds

/-!
# A shared table of sampled named Euler factors

The original correction fold subtracts its table entry from one.
Store one minus each sample of the source factor name so subtraction
recovers the sample exactly. Source-prime entries are zero, and the
first-introduction product on this table equals the original correction.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelNamedFactorTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length subst_sequence subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 isP_of_prime prime_of_isP)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelExponentPacketValidity (changedIndex_live)
open ChangedLevelNamedFactorTransport (sample_of_dividing_prime sample_of_fresh_prime)
open ChangedLevelPrimeChain (level edge level_positive edge_le_target)
open ChangedLevelPrimeChainBounds (source_divides_level)
open ChangedLevelPrimeMask (mask)
open ChangedLevelPrimeProduct (chainProduct edgeFactor edge_factor_fresh edge_factor_repeated edge_factor_padding)
open GaussianEulerCorrection (correction)
open GaussianRationalHorner (canonical canonical_congr canonical_unique represents_congr qzero)
open GaussianRationalMetric (qsub qsub_canonical qsub_represents subst_qsub)
open GaussianRationalL1 (rawDen raw_den_positive raw_represents)
open GaussianRationalReciprocal (qone_represents_scaled)
open GaussianRationalSyntheticDivision (qone qsub_congr)
open GeneratedExponentTables (count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def namedSample (s q ordinal p a b tpos tneg den : PTm n) : PTm n :=
  ap2 ChangedLevelEulerFactorName.nameF s
    (ChangedLevelEulerFactorName.data q ordinal p a b tpos tneg den)

def stored (s q ordinal p a b tpos tneg den : PTm n) : PTm n :=
  qsub qone (namedSample s q ordinal p a b tpos tneg den)

ipra_subst namedSample [ChangedLevelEulerFactorName.subst_data]
ipra_subst stored [subst_qsub]

private def row : PTm 9 :=
  stored (var 1) (var 2) (var 3) (var 0) (var 4) (var 5) (var 6) (var 7) (var 8)

private def tableBody : PTm 2 :=
  Syn.subst (Fin.cases (var 0) (fun i => at1 (projections 8 i) (var 1))) row

/-- The computed source-factor samples through the inclusive target modulus. -/
def table (s q m ordinal a b tpos tneg den : PTm n) : PTm n :=
  sequence tableBody (succ (q*m)) (pack ![s,q,ordinal,a,b,tpos,tneg,den])

theorem subst_table {k : ℕ} (σ : Fin n → PTm k) (s q m ordinal a b tpos tneg den : PTm n) :
    Syn.subst σ (table s q m ordinal a b tpos tneg den) =
      table (Syn.subst σ s) (Syn.subst σ q) (Syn.subst σ m) (Syn.subst σ ordinal)
        (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ tpos) (Syn.subst σ tneg) (Syn.subst σ den) := by
  simp only [table,subst_sequence,subst_pack,PTm.subst_mul,ConciseIPRA.PTm.subst_succ]
  apply congrArg (fun xs : Fin 8 → PTm k => sequence tableBody (succ (Syn.subst σ q*Syn.subst σ m)) (pack xs))
  funext j
  fin_cases j <;> rfl

theorem table_length (s q m ordinal a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] length (table s q m ordinal a b tpos tneg den) ≐ succ (q*m) :=
  sequence_length _ _ _

theorem table_entry (s q m ordinal a b tpos tneg den p : PTm n)
    (hp : Γ ⊢[PRAAx] lt p (succ (q*m))) :
    Γ ⊢[PRAAx] entry (table s q m ordinal a b tpos tneg den) p ≐ stored s q ordinal p a b tpos tneg den := by
  let xs : Fin 8 → PTm n := ![s,q,ordinal,a,b,tpos,tneg,den]
  refine (sequence_decode tableBody hp).eqTrans ?_
  have read : Γ ⊢[PRAAx] inst2 tableBody p (pack xs) ≐ Syn.subst (Fin.cases p xs) row := by
    rw [tableBody,inst2,Syn.subst_subst]
    apply Prf.eqCongr
    intro j
    cases j using Fin.cases with
    | zero => simp only [Fin.cases_zero,Syn.subst_var,Matrix.cons_val_zero]; exact .eqRefl _
    | succ j =>
      simpa only [Fin.cases_succ,at1_subst,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using
        projections_pack (Γ := Γ) xs j
  have e : Fin.cases p xs = ![p,s,q,ordinal,a,b,tpos,tneg,den] := by
    funext j
    fin_cases j <;> rfl
  rw [e,row,subst_stored] at read
  exact read

theorem named_sample_canonical (s q ordinal p a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] canonical (namedSample s q ordinal p a b tpos tneg den) :=
  canonical_congr (ChangedLevelEulerFactorName.name_at_literal_factor s q ordinal p a b tpos tneg den)
    (qsub_canonical _ _)

private theorem complement_complement (x : PTm n) (hx : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] qsub qone (qsub qone x) ≐ x := by
  let E := rawDen x
  have hE := raw_den_positive (Γ := Γ) x
  have oneRep := qone_represents_scaled (Γ := Γ) E
  have value := raw_represents (Γ := Γ) x
  have twice := qsub_represents _ _ _ _ E hE oneRep (qsub_represents _ _ _ _ E hE oneRep value)
  apply canonical_unique _ _ _ _ (qsub_canonical _ _) hx hE (hrv := value)
  apply represents_congr (.eqRefl _) _ (.eqRefl _) twice
  apply GaussianRootAlgebra.equal_of_values <;>
    simp only [GaussianRootAlgebra.re_sub, GaussianRootAlgebra.im_sub] <;> ring

/-- Subtraction by the existing correction fold recovers the original
named factor, at the exact same requested precision. -/
theorem table_factor_at (s q m ordinal a b tpos tneg den p : PTm n)
    (hp : Γ ⊢[PRAAx] lt p (succ (q*m))) :
    Γ ⊢[PRAAx] qsub qone (entry (table s q m ordinal a b tpos tneg den) p) ≐
      namedSample s q ordinal p a b tpos tneg den :=
  (qsub_congr (.eqRefl _) (table_entry s q m ordinal a b tpos tneg den p hp)).eqTrans
    (complement_complement _ (named_sample_canonical s q ordinal p a b tpos tneg den))

theorem table_entry_zero (s q m ordinal a b tpos tneg den p : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hr : Γ ⊢[PRAAx] lt p (succ (q*m))) (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] dvd p q) :
    Γ ⊢[PRAAx] entry (table s q m ordinal a b tpos tneg den) p ≐ qzero :=
  (table_entry s q m ordinal a b tpos tneg den p hr).eqTrans
    ((qsub_congr (.eqRefl qone) (sample_of_dividing_prime s q ordinal p a b tpos tneg den hq ho hp hd)).eqTrans
      (GaussianCoefficientNormOrder.qsub_self qone))

private theorem source_mask_live (p q : PTm n) (h : Γ ⊢[PRAAx] mask p q ≐ one) :
    Γ ⊢[PRAAx] prime p ⋏ dvd p q := by
  have e : Γ ⊢[PRAAx] isP p*eqb (rem q p) zero ≐ one := by
    simpa only [mask,inst2_e] using h
  have hp : Γ ⊢[PRAAx] isP p ≐ one := by
    refine .orE (isP_01 p) ?_ Prf.hyp0
    exact succ_ne_zero' _ (e.wk.eqSymm.eqTrans (mul_eq_zero_of_left Prf.hyp0))
  have bit := (((congrMul hp (.eqRefl (eqb (rem q p) zero))).eqTrans (one_mul _)).eqSymm.eqTrans e)
  exact .andI (prime_of_isP hp) (Common.eq_of_eqb bit)

/-- On the actual table, the edge product is the original finite
correction fold. -/
theorem chain_product_eq_correction (s q m ordinal a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hm : Γ ⊢[PRAAx] le one m)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q)) :
    let Z := table s q m ordinal a b tpos tneg den
    Γ ⊢[PRAAx] chainProduct q m Z ≐ correction (q*m) Z := by
  dsimp only
  refine ChangedLevelPrimeProduct.chain_product_eq_correction q m _ (Common.one_le_of_pos hq) hm (.allI (.impI (.impI ?_)))
  let sh (x : PTm n) := Syn.shift x
  let p : PTm (n+1) := var 0
  let Δ := (mask p (sh q) ≐ one) :: lt p (succ (sh q*sh m)) :: Γ.map Fm.shift
  have hqs : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := (Common.pos_shift hq).wk.wk
  have hos : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,GeneratedExponentTables.subst_count] using ho.shift.wk.wk
  have ht := source_mask_live p (sh q) (Prf.hyp0 : Δ ⊢[PRAAx] mask p (sh q) ≐ one)
  simpa only [Δ,sh,p,Syn.shift,subst_table,PTm.subst_mul,ConciseIPRA.PTm.subst_succ] using
    table_entry_zero (sh s) (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) p
      hqs hos Prf.hyp1 ht.andE₁ ht.andE₂

/-- A genuine prime step uses precisely the factor sample at the
current level and its induced packet. A repeated prime gives one
on both sides. -/
theorem prime_edge_against_level_name (s q m ordinal a b tpos tneg den i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hm : Γ ⊢[PRAAx] le one m)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (hp : Γ ⊢[PRAAx] prime (edge m i)) :
    let L := level q m i
    Γ ⊢[PRAAx] edgeFactor i q m (table s q m ordinal a b tpos tneg den) ≐
      namedSample s L (changedIndex q L ordinal) (edge m i) a b tpos tneg den := by
  dsimp only
  let d := edge m i
  let L := level q m i
  let Z := table s q m ordinal a b tpos tneg den
  let o := changedIndex q L ordinal
  have hL := Common.pos_of_one_le (level_positive q m i (Common.one_le_of_pos hq) hm)
  have hdiv := source_divides_level q m i (Common.one_le_of_pos hq) hm
  have live := (changedIndex_live hq hL hdiv ho).andE₁
  have hr := Order.lt_succ_of_le (edge_le_target q m i (Common.one_le_of_pos hq) hm)
  refine .orE (eq_or_ne (rem L d) zero) ?_ ?_
  · let Δ := dvd d L :: Γ
    have selected : Δ ⊢[PRAAx] mask d L ≐ one := by
      unfold mask
      rw [inst2_e]
      exact (congrMul (isP_of_prime hp.wk) (eqb_of_eq Prf.hyp0)).eqTrans (one_mul one)
    exact (edge_factor_repeated i q m Z selected).eqTrans
      (sample_of_dividing_prime s L o d a b tpos tneg den hL.wk live.wk hp.wk Prf.hyp0).eqSymm
  · let Δ := neg (dvd d L) :: Γ
    have fresh : Δ ⊢[PRAAx] neg (dvd d L) := Prf.hyp0
    have unselected : Δ ⊢[PRAAx] mask d L ≐ zero := by
      unfold mask
      rw [inst2_e]
      exact mul_eq_zero_of_right (eqb_of_ne fresh)
    exact (edge_factor_fresh i q m Z hp.wk unselected).eqTrans
      ((table_factor_at s q m ordinal a b tpos tneg den d hr.wk).eqTrans
        (sample_of_fresh_prime s q L ordinal d a b tpos tneg den hq.wk hL.wk hdiv.wk ho.wk hp.wk fresh).eqSymm)

theorem padding_edge_factor (s q m ordinal a b tpos tneg den i : PTm n)
    (h : Γ ⊢[PRAAx] edge m i ≐ one) :
    Γ ⊢[PRAAx] edgeFactor i q m (table s q m ordinal a b tpos tneg den) ≐ qone :=
  edge_factor_padding i q m _ h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelNamedFactorTable
