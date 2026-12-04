import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.LocalEulerObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedExponentTables

/-!
# Indexed Euler observations at a common rational vertex

Slot `N` stores the local observation for the literal index `N`.
Both the principal character and a supplied exponent packet use the
same vertex and the same finite exponential program.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LocalEulerObservationTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (eval_succ eval_eq_single holds_lt)
open StandardEuclideanReading (eval_eqb eval_gcd)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (naturalPoint read_naturalPoint eval_numeral read_eq_of_value_eq)
open ComplexPhaseReading (read_qmul)
open GaussianRationalHorner (qmul)
open PrincipalRightBoxGrid (vertex)
open NonprincipalExponentCoefficient (TableMatches subst_naturalPoint)
open LocalEulerObservation (sample exponential sample_error read_exponential_error subst_sample subst_exponential)
open GeneratedExponentTables (block count block_entry subst_block)
open RawExponentTableProgram (totientT read_totientT)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def tableBody {k : ℕ} (row : PTm (k+1)) : PTm 2 :=
  Syn.subst (Fin.cases (var 0) (fun i => at1 (projections k i) (var 1))) row

private theorem tableBody_at {k : ℕ} (row : PTm (k+1)) (xs : Fin k → PTm n) (N : PTm n) :
    Γ ⊢[PRAAx] inst2 (tableBody row) N (pack xs) ≐ Syn.subst (Fin.cases N xs) row := by
  rw [tableBody,inst2,Syn.subst_subst]
  apply Prf.eqCongr
  intro i
  cases i using Fin.cases with
  | zero => simp only [Fin.cases_zero,Syn.subst_var,Matrix.cons_val_zero]; exact .eqRefl _
  | succ i =>
    simpa only [Fin.cases_succ,at1_subst,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using
      projections_pack (Γ := Γ) xs i

private def nonprincipalRow : PTm 9 :=
  sample (var 1) (var 2) (var 3) (var 4) (var 0) (var 5) (var 6) (var 7) (var 8)

/-- The packet observations at a fixed vertex through the inclusive upper index (Q). -/
def nonprincipalTable (C q h s Q S H i j : PTm n) : PTm n :=
  sequence (tableBody nonprincipalRow) (succ Q) (pack ![C,q,h,s,S,H,i,j])

/-- The exact principal value at (N) is its unit bit. -/
def principalSample (q s N S H i j : PTm n) : PTm n :=
  qmul (naturalPoint (eqb (gcd N q) one)) (exponential N s S H i j)

theorem subst_principalSample {m : ℕ} (σ : Fin n → PTm m) (q s N S H i j : PTm n) :
    Syn.subst σ (principalSample q s N S H i j) =
      principalSample (Syn.subst σ q) (Syn.subst σ s) (Syn.subst σ N) (Syn.subst σ S)
        (Syn.subst σ H) (Syn.subst σ i) (Syn.subst σ j) := by
  simp only [principalSample,GaussianRationalHorner.subst_qmul,subst_naturalPoint,subst_eqb,subst_gcd',
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,subst_exponential]

private def principalRow : PTm 7 :=
  principalSample (var 1) (var 2) (var 0) (var 3) (var 4) (var 5) (var 6)

/-- The principal observations are a separate packed table at the same vertex. -/
def principalTable (q s Q S H i j : PTm n) : PTm n :=
  sequence (tableBody principalRow) (succ Q) (pack ![q,s,S,H,i,j])

theorem subst_nonprincipalTable {m : ℕ} (σ : Fin n → PTm m) (C q h s Q S H i j : PTm n) :
    Syn.subst σ (nonprincipalTable C q h s Q S H i j) =
      nonprincipalTable (Syn.subst σ C) (Syn.subst σ q) (Syn.subst σ h) (Syn.subst σ s)
        (Syn.subst σ Q) (Syn.subst σ S) (Syn.subst σ H) (Syn.subst σ i) (Syn.subst σ j) := by
  simp only [nonprincipalTable,subst_sequence,subst_pack,ConciseIPRA.PTm.subst_succ]
  apply congrArg (fun xs : Fin 8 → PTm m => sequence (tableBody nonprincipalRow) (succ (Syn.subst σ Q)) (pack xs))
  funext a
  fin_cases a <;> rfl

theorem subst_principalTable {m : ℕ} (σ : Fin n → PTm m) (q s Q S H i j : PTm n) :
    Syn.subst σ (principalTable q s Q S H i j) =
      principalTable (Syn.subst σ q) (Syn.subst σ s) (Syn.subst σ Q) (Syn.subst σ S)
        (Syn.subst σ H) (Syn.subst σ i) (Syn.subst σ j) := by
  simp only [principalTable,subst_sequence,subst_pack,ConciseIPRA.PTm.subst_succ]
  apply congrArg (fun xs : Fin 6 → PTm m => sequence (tableBody principalRow) (succ (Syn.subst σ Q)) (pack xs))
  funext a
  fin_cases a <;> rfl

theorem nonprincipalTable_length (C q h s Q S H i j : PTm n) :
    Γ ⊢[PRAAx] length (nonprincipalTable C q h s Q S H i j) ≐ succ Q :=
  sequence_length _ _ _

theorem principalTable_length (q s Q S H i j : PTm n) :
    Γ ⊢[PRAAx] length (principalTable q s Q S H i j) ≐ succ Q :=
  sequence_length _ _ _

/-- Open-term object readback of a nonprincipal table entry. -/
theorem nonprincipalTable_entry (C q h s Q S H i j N : PTm n)
    (hN : Γ ⊢[PRAAx] lt N (succ Q)) :
    Γ ⊢[PRAAx] entry (nonprincipalTable C q h s Q S H i j) N ≐ sample C q h s N S H i j := by
  refine (sequence_decode (tableBody nonprincipalRow) hN).eqTrans ?_
  have hp := tableBody_at (Γ := Γ) nonprincipalRow ![C,q,h,s,S,H,i,j] N
  have he : Fin.cases N (![C,q,h,s,S,H,i,j] : Fin 8 → PTm n) = ![N,C,q,h,s,S,H,i,j] := by
    funext a
    fin_cases a <;> rfl
  rw [he,nonprincipalRow,subst_sample] at hp
  exact hp

/-- Open-term object readback of a principal table entry. -/
theorem principalTable_entry (q s Q S H i j N : PTm n)
    (hN : Γ ⊢[PRAAx] lt N (succ Q)) :
    Γ ⊢[PRAAx] entry (principalTable q s Q S H i j) N ≐ principalSample q s N S H i j := by
  refine (sequence_decode (tableBody principalRow) hN).eqTrans ?_
  have h := tableBody_at (Γ := Γ) principalRow ![q,s,S,H,i,j] N
  have he : Fin.cases N (![q,s,S,H,i,j] : Fin 6 → PTm n) = ![N,q,s,S,H,i,j] := by
    funext a
    fin_cases a <;> rfl
  rw [he,principalRow,subst_principalSample] at h
  exact h

/-- The data source is the actual packet at the supplied retained index. -/
def retainedTable (q a s Q S H i j : PTm n) : PTm n :=
  let p := entry (block q) a
  nonprincipalTable (sndT p) q (fstT p) s Q S H i j

ipra_subst retainedTable [subst_nonprincipalTable,subst_block,LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry]

theorem retainedTable_length (q a s Q S H i j : PTm n) :
    Γ ⊢[PRAAx] length (retainedTable q a s Q S H i j) ≐ succ Q :=
  nonprincipalTable_length _ _ _ _ _ _ _ _ _

theorem retainedTable_entry (q a s Q S H i j N : PTm n)
    (hN : Γ ⊢[PRAAx] lt N (succ Q)) :
    Γ ⊢[PRAAx] entry (retainedTable q a s Q S H i j) N ≐
      sample (sndT (entry (block q) a)) q (fstT (entry (block q) a)) s N S H i j :=
  nonprincipalTable_entry _ _ _ _ _ _ _ _ _ _ hN

private theorem read_principalValue (q N : PTm n) (e : Fin n → ℕ) (hq : 0 < termValue q e) :
    readGaussian (naturalPoint (eqb (gcd N q) one)) e =
      (1 : DirichletCharacter ℂ (termValue q e)) (termValue N e : ℕ) := by
  rw [read_naturalPoint,eval_eqb,eval_gcd _ _ _ hq,show termValue (one : PTm n) e = 1 from rfl]
  have hU := ZMod.isUnit_iff_coprime (termValue N e) (termValue q e)
  by_cases h : (termValue N e).gcd (termValue q e) = 1
  · rw [if_pos h,Nat.cast_one,MulChar.one_apply (hU.2 h)]
  · rw [if_neg h,Nat.cast_zero,MulChar.map_nonunit _ (fun hu => h (hU.1 hu))]

/-- The principal local observation pays only the error of the finite exponential. -/
theorem principalSample_error (q s N S H i j : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hN : 0 < termValue N e) (hS : 0 < termValue S e)
    (hi : termValue i e ≤ 4*termValue S e) (hj : termValue j e ≤ 2*termValue H e*termValue S e) :
    let z := vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)
    let χ : DirichletCharacter ℂ (termValue q e) := 1
    ‖readGaussian (principalSample q s N S H i j) e-χ (termValue N e : ℕ)*(termValue N e : ℂ)^(-z)‖ ≤
      (1/2 : ℝ)^termValue s e := by
  dsimp only
  rw [principalSample,read_qmul,read_principalValue q N e hq,← mul_sub,norm_mul]
  have hpow : (1/2 : ℝ)^(termValue s e+2) ≤ (1/2 : ℝ)^termValue s e :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact (mul_le_mul ((1 : DirichletCharacter ℂ (termValue q e)).norm_le_one _)
    ((read_exponential_error N s S H i j e hN hS hi hj).trans hpow) (norm_nonneg _) (by norm_num)).trans_eq
    (_root_.one_mul _)

private theorem read_slot {Q : PTm n} (e : Fin n → ℕ) (N : ℕ) (hN : N ≤ termValue Q e) :
    naturalTerms.Holds (lt (num N) (succ Q)) e :=
  (holds_lt _ _ _).2 (by simpa only [eval_numeral,eval_succ] using Nat.lt_succ_of_le hN)

/-- Standard-model error at any positive slot in the actual nonprincipal table. -/
theorem nonprincipalTable_error (C q h s Q S H i j : PTm n) (e : Fin n → ℕ) (N : ℕ)
    (hq : 0 < termValue q e) (hh : 0 < termValue h e)
    (hN : 0 < N) (hNQ : N ≤ termValue Q e) (hS : 0 < termValue S e)
    (hi : termValue i e ≤ 4*termValue S e) (hj : termValue j e ≤ 2*termValue H e*termValue S e)
    (χ : DirichletCharacter ℂ (termValue q e)) (hc : TableMatches C q h e χ) :
    let z := vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)
    ‖readGaussian (entry (nonprincipalTable C q h s Q S H i j) (num N)) e-χ (N : ℕ)*(N : ℂ)^(-z)‖ ≤
      (1/2 : ℝ)^termValue s e := by
  let I : PTm n := num N
  have hread := read_eq_of_value_eq e (eval_eq_single e (read_slot e N hNQ)
    (nonprincipalTable_entry (Γ := [lt I (succ Q)]) C q h s Q S H i j I Prf.hyp0))
  rw [hread]
  have hp : 0 < termValue I e := by simpa only [I,eval_numeral] using hN
  simpa only [I,eval_numeral] using sample_error C q h s I S H i j e hq hh hp hS hi hj χ hc

/-- A live generated packet supplies the positive order for its actual correction inputs. -/
theorem retainedTable_error (q a s Q S H i j : PTm n) (e : Fin n → ℕ) (N : ℕ)
    (hq : 0 < termValue q e) (ha : termValue a e < termValue (count q) e)
    (hN : 0 < N) (hNQ : N ≤ termValue Q e) (hS : 0 < termValue S e)
    (hi : termValue i e ≤ 4*termValue S e) (hj : termValue j e ≤ 2*termValue H e*termValue S e)
    (χ : DirichletCharacter ℂ (termValue q e))
    (hc : TableMatches (sndT (entry (block q) a)) q (fstT (entry (block q) a)) e χ) :
    let z := vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)
    ‖readGaussian (entry (retainedTable q a s Q S H i j) (num N)) e-χ (N : ℕ)*(N : ℂ)^(-z)‖ ≤
      (1/2 : ℝ)^termValue s e := by
  let p := entry (block q) a
  have hp : [lt a (count q)] ⊢[PRAAx] fstT p ≐ totientT q :=
    (congrFst (block_entry q a Prf.hyp0)).eqTrans (fst_pair _ _)
  have hOrder := eval_eq_single e ((holds_lt _ _ e).2 ha) hp
  have hh : 0 < termValue (fstT p) e := by
    rw [hOrder,read_totientT _ _ hq]
    exact Nat.totient_pos.2 hq
  exact nonprincipalTable_error _ _ _ _ _ _ _ _ _ e N hq hh hN hNQ hS hi hj χ hc

/-- Standard-model error at any positive slot in the actual principal table. -/
theorem principalTable_error (q s Q S H i j : PTm n) (e : Fin n → ℕ) (N : ℕ)
    (hq : 0 < termValue q e) (hN : 0 < N) (hNQ : N ≤ termValue Q e) (hS : 0 < termValue S e)
    (hi : termValue i e ≤ 4*termValue S e) (hj : termValue j e ≤ 2*termValue H e*termValue S e) :
    let z := vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)
    let χ : DirichletCharacter ℂ (termValue q e) := 1
    ‖readGaussian (entry (principalTable q s Q S H i j) (num N)) e-χ (N : ℕ)*(N : ℂ)^(-z)‖ ≤
      (1/2 : ℝ)^termValue s e := by
  let I : PTm n := num N
  have hread := read_eq_of_value_eq e (eval_eq_single e (read_slot e N hNQ)
    (principalTable_entry (Γ := [lt I (succ Q)]) q s Q S H i j I Prf.hyp0))
  rw [hread]
  have hp : 0 < termValue I e := by simpa only [I,eval_numeral] using hN
  simpa only [I,eval_numeral] using principalSample_error q s I S H i j e hq hp hS hi hj

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LocalEulerObservationTable
