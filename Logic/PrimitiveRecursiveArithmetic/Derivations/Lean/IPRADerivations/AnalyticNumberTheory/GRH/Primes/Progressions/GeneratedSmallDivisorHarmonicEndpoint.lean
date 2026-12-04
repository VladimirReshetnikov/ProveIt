import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.GeneratedNonprincipalReportGrids
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.SmallDivisorHarmonicGridEndpoint

/-!
# The harmonic report checker from generated grid acceptance

At fixed input numerals the bounded principal scan and the generated
nonprincipal scan supply the literal grid bits. The nonprincipal table
chosen for a character is reused at both cutoffs.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedSmallDivisorHarmonicEndpoint

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Riemann.RiemannIPRA (termValue)
open DirichletCharacter
open ComparatorHarmonicLogTransfer (reportSmallDivisorHarmonicSyntax)
open SmallDivisorHarmonicGridEndpoint (gridAt_values prove_small_divisor_harmonic_of_accepted_grids)
open GeneratedNonprincipalReportGrids (generatedBitUpTo exists_matching_accepted_packet)
open GeneratedExponentTables (tables)
open NonprincipalReportGridAcceptance (nonprincipalAt read_nonprincipalAt packetAt)
open NonprincipalExponentRightBox (GridCertified)
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentTaylorTable (computedApproximant pack)
open LiteralCharacterBounds (characterAtNumeral characterAtNumeral_apply_nat)
open OneSidedReportScale (reportL)
open OneSidedReportScaleTerms (reportLT reportJT read_reportLT read_reportJT)
open CountedGridResolutionTerm (resolutionT read_resolutionT)
open WiderBoxCountedMargin (resolution_pos)
open PrincipalRightGridFormula (read_samplingPrecisionT)
open ReportGridAcceptance (principalAt principalFamilyBitUpTo read_principalFamilyBitUpTo read_principalAt)
open StandardArithmetic (eval_inst2 eval_add eval_mul eval_two eval_shift)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped Fm

variable {k l : ℕ}

private theorem eval_pair_value (a b : PTm k) (e : Fin k → ℕ) :
    termValue (pairT a b) e =
      termValue (pairT (var 0 : PTm 2) (var 1)) ![termValue a e,termValue b e] := by
  have h : inst2 (pairT (var 0 : PTm 2) (var 1)) a b = pairT a b := by
    simp only [inst2,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [← h,eval_inst2]

private theorem eval_entry_value (a b : PTm k) (e : Fin k → ℕ) :
    termValue (entry a b) e =
      termValue (entry (var 0 : PTm 2) (var 1)) ![termValue a e,termValue b e] := by
  have h : inst2 (entry (var 0 : PTm 2) (var 1)) a b = entry a b := by
    simp only [inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [← h,eval_inst2]

private theorem grid_of_same_values (C q h J L H D : PTm k) (e : Fin k → ℕ)
    (C' q' h' J' L' H' D' : PTm l) (e' : Fin l → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e) (hD : 0 < termValue D e)
    (c : termValue C e = termValue C' e') (a : termValue q e = termValue q' e')
    (b : termValue h e = termValue h' e') (j : termValue J e = termValue J' e')
    (l₁ : termValue L e = termValue L' e') (r : termValue H e = termValue H' e')
    (d : termValue D e = termValue D' e') :
    GridCertified C q h J L H D e ↔ GridCertified C' q' h' J' L' H' D' e' := by
  have x := gridAt_values C q h J L H D e hq hL hD
  have y := gridAt_values C' q' h' J' L' H' D' e' (a ▸ hq) (l₁ ▸ hL) (d ▸ hD)
  dsimp only at x y
  rw [x,y]
  have hp : termValue (pack C q h) e = termValue (pack C' q' h') e' := by
    unfold pack
    rw [eval_pair_value C (pairT q h) e,eval_pair_value C' (pairT q' h') e',
      eval_pair_value q h e,eval_pair_value q' h' e',c,a,b]
  simp only [computedApproximant,hp,read_samplingPrecisionT,a,j,l₁,r,d]

/-- Re-express the same accepted nonprincipal grid at literal numerals. -/
theorem nonprincipalAt_acceptance_at_numerals (C q h N y : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue q e) (ha : termValue (nonprincipalAt C q h N y) e = 1) :
    termValue (nonprincipalAt (num (termValue C e)) (num (termValue q e)) (num (termValue h e))
      (num (termValue N e)) (num (termValue y e)) : PTm 0) Fin.elim0 = 1 := by
  let e' : Fin 0 → ℕ := Fin.elim0
  let C' : PTm 0 := num (termValue C e)
  let q' : PTm 0 := num (termValue q e)
  let h' : PTm 0 := num (termValue h e)
  let N' : PTm 0 := num (termValue N e)
  let y' : PTm 0 := num (termValue y e)
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  let D := resolutionT q L H
  let J' := reportJT q' y'
  let L' := reportLT N'
  let H' := J'+num 8
  let D' := resolutionT q' L' H'
  have hq' : 0 < termValue q' e' := by simpa only [q',eval_numeral] using hq
  have hL : 0 < termValue L e := by rw [show termValue L e = _ from read_reportLT N e]; exact Nat.succ_pos _
  have hD : 0 < termValue D e := by rw [show termValue D e = _ from read_resolutionT q L H e]; exact resolution_pos _ _ _
  apply (read_nonprincipalAt C' q' h' N' y' e' hq').2
  apply (grid_of_same_values C q h J L H D e C' q' h' J' L' H' D' e' hq hL hD
    (eval_numeral _ _).symm (eval_numeral _ _).symm (eval_numeral _ _).symm
    (by simp only [J,J',q',y',read_reportJT,eval_numeral])
    (by simp only [L,L',N',read_reportLT,eval_numeral])
    (by simp only [H,H',J,J',q',y',eval_add,read_reportJT,eval_numeral])
    (by simp only [D,D',H,H',L,L',J,J',q',y',N',read_resolutionT,eval_add,
      read_reportJT,read_reportLT,eval_numeral])).1
  exact (read_nonprincipalAt C q h N y e hq).1 ha

/-- Literalizing the table code and order preserves the same character interpretation. -/
theorem tableMatches_at_numerals (C q h : PTm k) (e : Fin k → ℕ)
    (χ : DirichletCharacter ℂ (termValue q e)) (ha : TableMatches C q h e χ) :
    TableMatches (num (termValue C e)) (num (termValue q e)) (num (termValue h e))
      Fin.elim0 (characterAtNumeral χ) := by
  intro i hi
  have hi' : i < termValue q e := by simpa only [eval_numeral] using hi
  have hh := ha i hi'
  change (termValue (entry (num (termValue C e)) (num i) : PTm 0) Fin.elim0 = 0 ∧ _) ∨ _
  have he : termValue (entry (num (termValue C e)) (num i) : PTm 0) Fin.elim0 =
      termValue (entry C (num i)) e := by
    rw [eval_entry_value (num (termValue C e) : PTm 0) (num i) Fin.elim0,
      eval_entry_value C (num i) e]
    simp only [eval_numeral]
  rw [he]
  simpa only [characterAtNumeral_apply_nat,eval_numeral] using hh

/-- The two actual executable scans at the small-divisor cutoff supply a closed
iPRA derivation of the report's harmonic check at the given numerals. -/
theorem prove_small_divisor_harmonic_of_generated_acceptance (d t : ℕ)
    (hp : termValue (principalFamilyBitUpTo (num (d+1)) (num ((t+100).sqrt)) (num (t+100)) : PTm 0) Fin.elim0 = 1)
    (hnp : termValue (generatedBitUpTo (num (d+1)) (num ((t+100).sqrt)) (num (t+100)) : PTm 0) Fin.elim0 = 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      (formula reportSmallDivisorHarmonicSyntax).subst (fun i => num (![t,d] i)) := by
  let e : Fin 0 → ℕ := Fin.elim0
  let m : PTm 0 := num (d+1)
  let U : PTm 0 := num ((t+100).sqrt)
  let N : PTm 0 := num (t+100)
  have hm : 0 < termValue m e := by rw [show termValue m e = d+1 from eval_numeral _ _]; omega
  refine prove_small_divisor_harmonic_of_accepted_grids d t ?_ ?_
  · intro q hq hsmall hd y hy
    have hdiv : q ∈ (termValue m e).divisors := by
      rw [show termValue m e = d+1 from eval_numeral _ _]
      exact Nat.mem_divisors.2 ⟨hd,(Nat.succ_pos _).ne'⟩
    have hs : q ≤ termValue U e := by simpa only [U,eval_numeral] using hsmall
    have hy' : y = termValue N e ∨ y = 2*termValue N e := by simpa only [N,eval_numeral] using hy
    have hg := (read_principalFamilyBitUpTo m U N e hm).1 hp q hdiv hs y hy'
    have hq' : 0 < termValue (num q : PTm 0) e := by simpa only [eval_numeral] using hq
    exact (read_principalAt (num q) N (num y) e hq').2
      (by simpa only [eval_numeral] using hg)
  · intro q hq hsmall hd χ hχ
    letI : NeZero q := ⟨hq.ne'⟩
    have hdiv : q ∈ (termValue m e).divisors := by
      rw [show termValue m e = d+1 from eval_numeral _ _]
      exact Nat.mem_divisors.2 ⟨hd,(Nat.succ_pos _).ne'⟩
    have hs : q ≤ termValue U e := by simpa only [U,eval_numeral] using hsmall
    obtain ⟨i,hi⟩ := exists_matching_accepted_packet m U N e hm hnp hdiv hs χ hχ
    let v : Fin 2 → ℕ := Fin.cases i (Fin.cases q e)
    let up := fun a : PTm 0 => Syn.shift (Syn.shift a)
    let qT : PTm 2 := var 1
    let p := packetAt (up (tables U)) qT (var 0)
    let C := sndT p
    let h := fstT p
    have hqv : termValue qT v = q := rfl
    have hNv : termValue (up N) v = t+100 := by simp only [v,up,eval_shift,N,eval_numeral]
    have hNv₂ : termValue (two*up N) v = 2*(t+100) := by rw [eval_mul,eval_two,hNv]
    change TableMatches C qT h v χ ∧ 0 < termValue h v ∧
      termValue (nonprincipalAt C qT h (up N) (up N)) v = 1 ∧
      termValue (nonprincipalAt C qT h (up N) (two*up N)) v = 1 at hi
    have hmatch := tableMatches_at_numerals C qT h v χ hi.1
    refine ⟨num (termValue C v),termValue h v,hi.2.1,?_,?_⟩
    · exact hmatch
    · intro y hy
      rcases hy with rfl | rfl
      · have hb := nonprincipalAt_acceptance_at_numerals C qT h (up N) (up N) v hq hi.2.2.1
        simpa only [hqv,hNv] using hb
      · have hb := nonprincipalAt_acceptance_at_numerals C qT h (up N) (two*up N) v hq hi.2.2.2
        simpa only [hqv,hNv,hNv₂] using hb

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedSmallDivisorHarmonicEndpoint
