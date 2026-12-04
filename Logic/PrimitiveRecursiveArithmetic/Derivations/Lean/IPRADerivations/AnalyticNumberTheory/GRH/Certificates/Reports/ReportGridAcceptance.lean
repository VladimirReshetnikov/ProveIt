import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.RightGridAcceptance
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedGridResolutionTerm
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScaleTerms
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.WiderBoxCountedGridPrecision

/-!
# A primitive-recursive family for the principal report grids

One check scans the positive divisors and both cutoffs, with the actual
height and sharp resolution computed in the object term. Reflection
identifies acceptance with the finite report certificate family.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ReportGridAcceptance

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bounded_reflection)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open DirichletCharacter
open ComplexQuarticBoxCover (InBox)
open OneSidedReportScale (reportL reportJ)
open OneSidedReportScaleTerms (reportLT reportJT read_reportLT read_reportJT)
open CountedGridResolutionTerm (resolutionT read_resolutionT)
open WiderBoxCountedMargin (resolution resolution_pos)
open WiderBoxMargin (InWiderBox)
open StandardArithmetic (eval_add eval_mul eval_zero eval_succ eval_two eval_shift eval_var eval_rem holds_lt holds_le)
open StandardGaussianFiniteFolds (eval_numeral)
open RightGridAcceptance (principalBit principal_verify read_principalBit nonprincipalBit read_nonprincipalBit)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The principal grid at one of the report cutoffs, with height and
precision computed from the three object inputs. -/
def principalAt (q N y : PTm n) : PTm n :=
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  principalBit q J L H (resolutionT q L H)

/-- The object theorem for a report cutoff uses the original rational certificate formula. -/
theorem principalAt_verify (q N y : PTm n) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    Γ ⊢[PRAAx] Fm.iff (principalAt q N y ≐ one)
      (PrincipalRightGridFormula.gridFormula q J L H (resolutionT q L H)) :=
  principal_verify _ _ _ _ _

theorem read_principalAt (q N y : PTm n) (e : Fin n → ℕ) (hq : 0 < termValue q e) :
    termValue (principalAt q N y) e = 1 ↔
      let J := reportJ (termValue q e) (termValue y e)
      let L := reportL (termValue N e)
      PrincipalRightRationalGrid.GridCertified (termValue q e) J L (J+8)
        (resolution (termValue q e) L (J+8)) := by
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  have hL : 0 < termValue L e := by rw [show termValue L e = reportL (termValue N e) from read_reportLT _ _]; exact Nat.succ_pos _
  have hD : 0 < termValue (resolutionT q L H) e := by rw [read_resolutionT]; exact resolution_pos _ _ _
  have h := read_principalBit q J L H (resolutionT q L H) e hq hL hD
  simpa only [principalAt,J,L,H,read_resolutionT,read_reportLT,read_reportJT,eval_add,eval_numeral] using h

/-- Scan one bounded body over positive divisors up to an independent limit. -/
def divisorFamilySyntaxUpTo (m U : PTm n) (B : BFm (n+1)) : BFm n :=
  let q : PTm (n+1) := var 0
  .all (succ U) (.imp (.le one q) (.imp (.eq (rem (Syn.shift m) q) zero) B))

/-- Scan one bounded body over the positive divisors of the modulus. -/
def divisorFamilySyntax (m : PTm n) (B : BFm (n+1)) : BFm n := divisorFamilySyntaxUpTo m m B

private def principalFamilyBody (N : PTm n) : BFm (n+1) :=
  let q : PTm (n+1) := var 0
  let y := Syn.shift N
  .and (.eq (principalAt q y y) one) (.eq (principalAt q y (two*y)) one)

/-- Scan both principal report cutoffs for each positive divisor up to U. -/
def principalFamilySyntaxUpTo (m U N : PTm n) : BFm n :=
  divisorFamilySyntaxUpTo m U (principalFamilyBody N)

/-- Scan both principal report cutoffs for every positive divisor. -/
def principalFamilySyntax (m N : PTm n) : BFm n := principalFamilySyntaxUpTo m m N

/-- Executable verifier for the principal report family up to U. -/
def principalFamilyBitUpTo (m U N : PTm n) : PTm n := bit (principalFamilySyntaxUpTo m U N) var

/-- Executable verifier for the full principal report family. -/
def principalFamilyBit (m N : PTm n) : PTm n := principalFamilyBitUpTo m m N

/-- Acceptance is equivalent in iPRA to the bounded principal-family specification. -/
theorem principalFamily_verify_upTo (m U N : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (principalFamilyBitUpTo m U N ≐ one) (formula (principalFamilySyntaxUpTo m U N)) := by
  simpa only [principalFamilyBitUpTo,Fm.subst_id] using
    bounded_reflection (Γ := Γ) (principalFamilySyntaxUpTo m U N) var

/-- Acceptance is equivalent in iPRA to the full principal-family specification. -/
theorem principalFamily_verify (m N : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (principalFamilyBit m N ≐ one) (formula (principalFamilySyntax m N)) :=
  principalFamily_verify_upTo m m N

theorem holds_divisorFamily_formula_upTo (m U : PTm n) (B : BFm (n+1)) (e : Fin n → ℕ) :
    naturalTerms.Holds (formula (divisorFamilySyntaxUpTo m U B)) e ↔
      ∀ q, 0 < q → q ≤ termValue U e → q ∣ termValue m e →
        naturalTerms.Holds (formula B) (Fin.cases q e) := by
  change (∀ q, naturalTerms.Holds (lt (var 0) (Syn.shift (succ U))) (Fin.cases q e) →
    naturalTerms.Holds (le one (var 0)) (Fin.cases q e) →
    termValue (rem (Syn.shift m) (var 0)) (Fin.cases q e) = 0 →
    naturalTerms.Holds (formula B) (Fin.cases q e)) ↔ _
  have hrem (q : ℕ) (hq : 0 < q) :
      termValue (rem (Syn.shift m) (var 0)) (Fin.cases q e) = termValue m e%q := by
    rw [eval_rem _ _ _ (by exact hq),eval_shift,eval_var]
    rfl
  simp only [holds_lt,holds_le,eval_shift,eval_succ,eval_var,Fin.cases_zero,Nat.lt_succ_iff]
  constructor
  · intro h q hq hqm hdiv
    exact h q hqm hq (by rw [hrem q hq,Nat.mod_eq_zero_of_dvd hdiv])
  · intro h q hqm hq hdiv
    exact h q hq hqm (Nat.dvd_of_mod_eq_zero ((hrem q hq) ▸ hdiv))

theorem holds_divisorFamily_formula (m : PTm n) (B : BFm (n+1)) (e : Fin n → ℕ) :
    naturalTerms.Holds (formula (divisorFamilySyntax m B)) e ↔
      ∀ q, 0 < q → q ≤ termValue m e → q ∣ termValue m e →
        naturalTerms.Holds (formula B) (Fin.cases q e) :=
  holds_divisorFamily_formula_upTo m m B e

private theorem holds_pair (a b u : PTm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (formula (.and (.eq a u) (.eq b u))) e ↔
      termValue a e = termValue u e ∧ termValue b e = termValue u e :=
  Iff.rfl

private theorem holds_principalFamilyBody (N : PTm n) (v : Fin (n+1) → ℕ) :
    naturalTerms.Holds (formula (principalFamilyBody N)) v ↔
      termValue (principalAt (var 0) (Syn.shift N) (Syn.shift N)) v = 1 ∧
      termValue (principalAt (var 0) (Syn.shift N) (two*Syn.shift N)) v = 1 := by
  unfold principalFamilyBody
  have hu : termValue (one : PTm (n+1)) v = 1 := rfl
  exact (holds_pair (principalAt (var 0) (Syn.shift N) (Syn.shift N))
    (principalAt (var 0) (Syn.shift N) (two*Syn.shift N)) one v).trans (by rw [hu])

private theorem holds_family_bit_upTo (m U N : PTm n) (e : Fin n → ℕ) :
    termValue (principalFamilyBitUpTo m U N) e = 1 ↔
      naturalTerms.Holds (formula (principalFamilySyntaxUpTo m U N)) e := by
  have h := naturalTerms_sound (principalFamily_verify_upTo (Γ := []) m U N) e (by simp)
  exact ⟨h.1,h.2⟩

/-- Standard-model correctness of the executable family, at every valuation. -/
theorem read_principalFamilyBitUpTo (m U N : PTm n) (e : Fin n → ℕ) (hm : 0 < termValue m e) :
    termValue (principalFamilyBitUpTo m U N) e = 1 ↔
      ∀ q ∈ (termValue m e).divisors, q ≤ termValue U e → ∀ y, y = termValue N e ∨ y = 2*termValue N e →
        let J := reportJ q y
        let L := reportL (termValue N e)
        PrincipalRightRationalGrid.GridCertified q J L (J+8) (resolution q L (J+8)) := by
  have hspec := holds_divisorFamily_formula_upTo m U (principalFamilyBody N) e
  have hread (q : ℕ) (hq : 0 < q) (cutoff : PTm (n+1)) :
      termValue (principalAt (var 0) (Syn.shift N) cutoff) (Fin.cases q e) = 1 ↔
        let J := reportJ q (termValue cutoff (Fin.cases q e))
        let L := reportL (termValue N e)
        PrincipalRightRationalGrid.GridCertified q J L (J+8) (resolution q L (J+8)) := by
    let v : Fin (n+1) → ℕ := Fin.cases q e
    have hv : termValue (var 0 : PTm (n+1)) v = q := rfl
    have hq' : 0 < termValue (var 0 : PTm (n+1)) v := by rw [hv]; exact hq
    simpa only [hv,v,eval_shift] using read_principalAt (var 0) (Syn.shift N) cutoff v hq'
  constructor
  · intro h q hq hqU y hy
    have hq₀ := Nat.pos_of_mem_divisors hq
    have hdiv := Nat.dvd_of_mem_divisors hq
    have hf := (holds_family_bit_upTo m U N e).1 h
    have hb : naturalTerms.Holds (formula (principalFamilyBody N)) (Fin.cases q e) :=
      hspec.1 hf q hq₀ hqU hdiv
    rw [holds_principalFamilyBody] at hb
    have a := hb.1
    have b := hb.2
    rcases hy with rfl | rfl
    · simpa only [eval_shift] using (hread q hq₀ (Syn.shift N)).1 a
    · simpa only [eval_mul,eval_two,eval_shift] using (hread q hq₀ (two*Syn.shift N)).1 b
  · intro h
    apply (holds_family_bit_upTo m U N e).2
    apply hspec.2
    intro q hq hqU hdiv
    apply (holds_principalFamilyBody N (Fin.cases q e)).2
    have hmemb : q ∈ (termValue m e).divisors := Nat.mem_divisors.2 ⟨hdiv,hm.ne'⟩
    refine ⟨(hread q hq (Syn.shift N)).2 ?_,(hread q hq (two*Syn.shift N)).2 ?_⟩
    · simpa only [eval_shift] using h q hmemb hqU (termValue N e) (Or.inl rfl)
    · simpa only [eval_mul,eval_two,eval_shift] using h q hmemb hqU (2*termValue N e) (Or.inr rfl)

/-- Standard-model correctness of the executable full principal family. -/
theorem read_principalFamilyBit (m N : PTm n) (e : Fin n → ℕ) (hm : 0 < termValue m e) :
    termValue (principalFamilyBit m N) e = 1 ↔
      ∀ q ∈ (termValue m e).divisors, ∀ y, y = termValue N e ∨ y = 2*termValue N e →
        let J := reportJ q y
        let L := reportL (termValue N e)
        PrincipalRightRationalGrid.GridCertified q J L (J+8) (resolution q L (J+8)) := by
  refine (read_principalFamilyBitUpTo m m N e hm).trans ⟨?_,?_⟩
  · intro h q hq
    exact h q hq (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hq))
  · intro h q hq _
    exact h q hq

/-- Wider-box zero exclusion for the chosen inputs suffices for acceptance
of the literal bounded principal family at the sharper resolution. -/
theorem principalFamily_accepts_of_wider_zero_free (m N : PTm n) (e : Fin n → ℕ)
    (hm : 0 < termValue m e)
    (hnz : ∀ q, ∀ hq : q ∈ (termValue m e).divisors,
      letI : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
      ∀ y, y = termValue N e ∨ y = 2*termValue N e →
        ∀ z, InWiderBox (reportL (termValue N e)) (reportJ q y+8) z →
          LFunctionTrivChar₁ q z ≠ 0) :
    termValue (principalFamilyBit m N) e = 1 := by
  apply (read_principalFamilyBit m N e hm).2
  intro q hq y hy
  letI : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
  exact WiderBoxCountedGridPrecision.principal_gridCertified q (reportJ q y)
    (reportL (termValue N e)) (reportJ q y+8) (Nat.succ_pos _) (Nat.le_refl _)
    (hnz q hq y hy)

/-- Acceptance of the principal family proves the analytic lower bound
throughout each of the corresponding closed report boxes. -/
theorem principal_margin_of_family_acceptance (m N : PTm n) (e : Fin n → ℕ)
    (hm : 0 < termValue m e) (ha : termValue (principalFamilyBit m N) e = 1)
    {q y : ℕ} [NeZero q] (hq : q ∈ (termValue m e).divisors)
    (hy : y = termValue N e ∨ y = 2*termValue N e)
    {z : ℂ} (hz : InBox (reportL (termValue N e)) (reportJ q y+8) z) :
    1/(2*(resolution q (reportL (termValue N e)) (reportJ q y+8) : ℝ)) ≤
      ‖LFunctionTrivChar₁ q z‖ :=
  PrincipalRightRationalGrid.principal_box_margin q (reportJ q y) (reportL (termValue N e))
    (reportJ q y+8) _ (Nat.succ_pos _) (resolution_pos _ _ _) (Nat.le_refl _)
    ((read_principalFamilyBit m N e hm).1 ha q hq y hy) hz

/-- Acceptance of an arbitrary nonprincipal grid proves its analytic
lower bound throughout the box, using the interpretation of its table. -/
theorem nonprincipal_margin_of_acceptance (C q h J L H D : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : NonprincipalExponentCoefficient.TableMatches C q h e χ)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    (ha : termValue (nonprincipalBit C q h J L H D) e = 1)
    {z : ℂ} (hz : InBox (termValue L e) (termValue H e) z) :
    1/(2*(termValue D e : ℝ)) ≤ ‖χ.LFunction z‖ :=
  NonprincipalExponentRightBox.LFunction_box_margin C q h J L H D e χ hχ hh hrows hL hD hHJ
    ((read_nonprincipalBit C q h J L H D e (Nat.pos_of_ne_zero (NeZero.ne _)) hL hD).1 ha) hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ReportGridAcceptance
