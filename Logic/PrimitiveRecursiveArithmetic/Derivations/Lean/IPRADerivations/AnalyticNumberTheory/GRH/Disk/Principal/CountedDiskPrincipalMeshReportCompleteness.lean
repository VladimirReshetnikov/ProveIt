import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalMeshCompleteness
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalGridCertificate
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalMarkedRankNumerals

/-! The exact report-wide finite principal verifier passes under the
standard-model wider-box zero exclusion at the original report scales. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalMeshReportCompleteness

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula bit)
open StandardArithmetic (eval_shift eval_add eval_mul eval_succ eval_two holds_lt holds_le)
open StandardGaussianFiniteFolds (eval_numeral)
open CountedGridResolutionTerm (resolutionT read_resolutionT)
open CountedDiskPrincipalGridCertificate (leftCertificateBit leftVertexSyntax report_accepts_of_certificate)
open CountedDiskPrincipalClearanceGrid (reportCertificateBit)
open CountedDiskPrincipalMeshCompleteness (original_vertex_bit)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open PrincipalRightGridFormula (denominatorT firstT read_denominatorT read_firstT)
open PrincipalRightBoxGrid (denominator vertex meshBase)
open RightGridAcceptance (gridSyntax verify_grid_syntax)
open RightGridVertexMargin (liftGrid)
open WiderBoxMargin (InWiderBox)
open WiderBoxCountedMargin (resolution_pos)
open DirichletCharacter

variable {n : ℕ}

private theorem holds_eq_one (t : PTm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (t ≐ one) e ↔ termValue t e = 1 := Iff.rfl

private theorem finite_scan_of_formula (q L H D : PTm n) (F : LeanProofs.IPRA.Foundations.BoundedSyntax.BFm (n+2))
    (e : Fin n → ℕ)
    (h : ∀ i j : ℕ, let ρ : Fin (n+2) → ℕ := Fin.cases j (Fin.cases i e)
      naturalTerms.Holds (lt (var 1) (liftGrid (succ (num 4*denominatorT q L H D)))) ρ →
      naturalTerms.Holds (lt (var 0) (liftGrid (succ (two*H*denominatorT q L H D)))) ρ →
      naturalTerms.Holds (le (liftGrid (firstT q L H D)) (var 1)) ρ →
      naturalTerms.Holds (formula F) ρ) :
    termValue (bit (gridSyntax q L H D F) var) e = 1 := by
  have checked := verify_grid_syntax (Γ := ([] : List (Fm PTm n))) q L H D F
  exact (holds_eq_one _ e).1 ((naturalTerms_sound checked e (by simp)).2 h)

private theorem active_vertex_bit (q J L i j : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e)
    (hnz : letI : NeZero (termValue q e) := ⟨hq.ne'⟩
      ∀ s, InWiderBox (termValue L e) (termValue J e+8) s → LFunctionTrivChar₁ (termValue q e) s ≠ 0) :
    let H := J+num 8
    let D := resolutionT q L H
    let q₀ := termValue q e
    let L₀ := termValue L e
    let H₀ := termValue H e
    let D₀ := termValue D e
    let S₀ := denominator q₀ L₀ H₀ D₀
    termValue i e ≤ 4*S₀ → termValue j e ≤ 2*H₀*S₀ →
    PrincipalRightBoxGrid.first q₀ L₀ H₀ D₀ ≤ termValue i e →
    termValue (reportCertificateBit q J L (denominatorT q L H D) H i j) e = 1 := by
  intro H D q₀ L₀ H₀ D₀ S₀ hi hj ha
  let S := denominatorT q L H D
  have hD : 0 < D₀ := by
    change 0 < termValue (resolutionT q L H) e
    rw [read_resolutionT]
    exact resolution_pos _ _ _
  have Sd : termValue S e = S₀ := read_denominatorT q L H D e
  have hS₀ : 0 < S₀ := by
    dsimp only [S₀]
    unfold denominator meshBase PrincipalApproximantBounds.derivativeCap
    have hbase : 0 < H₀+14 := Nat.lt_of_lt_of_le (by decide : 0 < 14) (Nat.le_add_left 14 H₀)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hD)
      (Nat.mul_pos (Nat.mul_pos (by decide) hq) (Nat.pow_pos hbase))) (Nat.mul_pos (by decide) hL)
  have hH : termValue H e = termValue J e+8 := by simp only [H,eval_add,eval_numeral]
  have hbox := PrincipalRightGridCompleteness.vertex_in_box q₀ L₀ H₀ D₀ hq hL hD ha hi hj
  have exactBox : ComplexQuarticBoxCover.InBox L₀ (termValue J e+8)
      (vertex (termValue S e) H₀ (termValue i e) (termValue j e)) := by
    rw [← hH,Sd]
    exact hbox
  have row : termValue j e ≤ 2*(termValue H e*termValue S e) := by
    rw [Sd,← Nat.mul_assoc]
    exact hj
  exact original_vertex_bit q J L S H i j e hq hL (Sd ▸ hS₀) hH row exactBox hnz

private theorem transport_box (q Q J H L T : ℕ) (hq : 0<q) (hQ : 0<Q)
    (eqQ : Q = q) (eqH : H = J) (eqT : T = L)
    (h : letI : NeZero q := ⟨hq.ne'⟩
      ∀ z, InWiderBox L J z → LFunctionTrivChar₁ q z ≠ 0) :
    letI : NeZero Q := ⟨hQ.ne'⟩
    ∀ z, InWiderBox T H z → LFunctionTrivChar₁ Q z ≠ 0 := by
  subst Q H T
  exact h

private theorem lifted_vertex_bit (q J L : PTm n) (e : Fin n → ℕ) (i j : ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e)
    (hnz : letI : NeZero (termValue q e) := ⟨hq.ne'⟩
      ∀ s, InWiderBox (termValue L e) (termValue J e+8) s → LFunctionTrivChar₁ (termValue q e) s ≠ 0) :
    let H := J+num 8
    let D := resolutionT q L H
    let H₀ := termValue H e
    let D₀ := termValue D e
    let q₀ := termValue q e
    let L₀ := termValue L e
    let S₀ := denominator q₀ L₀ H₀ D₀
    i ≤ 4*S₀ → j ≤ 2*H₀*S₀ → PrincipalRightBoxGrid.first q₀ L₀ H₀ D₀ ≤ i →
    let ρ : Fin (n+2) → ℕ := Fin.cases j (Fin.cases i e)
    let q' := liftGrid q
    let J' := liftGrid J
    let L' := liftGrid L
    let H' := J'+num 8
    let D' := resolutionT q' L' H'
    let S' := denominatorT q' L' H' D'
    termValue (reportCertificateBit q' J' L' S' H' (var 1) (var 0)) ρ = 1 := by
  intro H D H₀ D₀ q₀ L₀ S₀ step₁ step₂ step₃ ρ q' J' L' H' D' S'
  have vx : termValue (var (1 : Fin (n+2))) ρ = i := rfl
  have vy : termValue (var (0 : Fin (n+2))) ρ = j := rfl
  have rd (w : PTm n) : termValue (liftGrid w) ρ = termValue w e := by
    simp only [ρ,liftGrid,eval_shift]
  have Q : termValue q' ρ = q₀ := rd q
  have A : termValue J' ρ = termValue J e := rd J
  have Ld : termValue L' ρ = L₀ := rd L
  have Height : termValue H' ρ = H₀ := by simp only [H',H,H₀,eval_add,eval_numeral,A]
  have Res : termValue D' ρ = D₀ := by
    change termValue (resolutionT q' L' H') ρ = D₀
    rw [read_resolutionT,Q,Ld,Height]
    exact (read_resolutionT q L H e).symm
  have qpos : 0 < termValue q' ρ := Q ▸ hq
  have Lpos : 0 < termValue L' ρ := Ld ▸ hL
  let Q' := termValue q' ρ
  let L'' := termValue L' ρ
  let H'' := termValue H' ρ
  let D'' := termValue D' ρ
  let S'' := denominator Q' L'' H'' D''
  have hcol : termValue (var (1 : Fin (n+2))) ρ ≤ 4*S'' := by
    simpa only [S'',Q',L'',H'',D'',Q,Ld,Height,Res,vx] using step₁
  have hrow : termValue (var (0 : Fin (n+2))) ρ ≤ 2*H''*S'' := by
    simpa only [S'',Q',L'',H'',D'',Q,Ld,Height,Res,vy] using step₂
  have first : PrincipalRightBoxGrid.first Q' L'' H'' D'' ≤ termValue (var (1 : Fin (n+2))) ρ := by
    simpa only [Q',L'',H'',D'',Q,Ld,Height,Res,vx] using step₃
  have hyp := transport_box q₀ Q' (termValue J e+8) (termValue J' ρ+8) L₀ L''
    hq qpos Q (congrArg (·+8) A) Ld hnz
  exact active_vertex_bit q' J' L' (var 1) (var 0) ρ qpos Lpos hyp hcol hrow first

private theorem grid_bit (q J L : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e)
    (hnz : letI : NeZero (termValue q e) := ⟨hq.ne'⟩
      ∀ s, InWiderBox (termValue L e) (termValue J e+8) s → LFunctionTrivChar₁ (termValue q e) s ≠ 0) :
    let H := J+num 8
    let D := resolutionT q L H
    termValue (bit (gridSyntax q L H D (leftVertexSyntax q J L)) var) e = 1 := by
  intro H D
  let S := denominatorT q L H D
  change termValue (bit (gridSyntax q L H D (leftVertexSyntax q J L)) var) e = 1
  apply finite_scan_of_formula q L H D (leftVertexSyntax q J L) e
  intro i j ρ hc hr ha
  let q' := liftGrid q
  let J' := liftGrid J
  let L' := liftGrid L
  let H' := J'+num 8
  let D' := resolutionT q' L' H'
  let S' := denominatorT q' L' H' D'
  change naturalTerms.Holds
    (lt (var 1) (two*S') ⟶ (reportCertificateBit q' J' L' S' H' (var 1) (var 0) ≐ one)) ρ
  intro _
  have vx : termValue (var (1 : Fin (n+2))) ρ = i := rfl
  have vy : termValue (var (0 : Fin (n+2))) ρ = j := rfl
  have rd (w : PTm n) : termValue (liftGrid w) ρ = termValue w e := by
    simp only [ρ,liftGrid,eval_shift]
  have step₁ := (holds_lt _ _ ρ).1 hc
  have step₂ := (holds_lt _ _ ρ).1 hr
  have step₃ := (holds_le _ _ ρ).1 ha
  rw [vx,rd,eval_succ,eval_mul,eval_numeral,read_denominatorT] at step₁
  rw [vy,rd,eval_succ,eval_mul,eval_mul,eval_two,read_denominatorT] at step₂
  rw [vx,rd,read_firstT] at step₃
  exact (holds_eq_one _ ρ).2
    (lifted_vertex_bit q J L e i j hq hL hnz (Nat.le_of_lt_succ step₁) (Nat.le_of_lt_succ step₂) step₃)

/-- The exact compiled all-vertex bit passes under the principal
zero exclusion for the original wider box. -/
theorem left_bit_from_wider_box (q N y : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hN : 100 ≤ termValue N e)
    (hnz : letI : NeZero (termValue q e) := ⟨hq.ne'⟩
      ∀ s, InWiderBox (termValue (reportLT N) e) (termValue (reportJT q y) e+8) s →
        LFunctionTrivChar₁ (termValue q e) s ≠ 0) :
    termValue (leftCertificateBit q N y) e = 1 := by
  have Nsat : naturalTerms.Holds (le (num 100) N) e :=
    (holds_le _ _ e).2 (by simpa only [eval_numeral] using hN)
  have proof : [le (num 100) N] ⊢[PRAAx] le (num 8) (reportLT N) := report_length_paid N Prf.hyp0
  have sat : ∀ f ∈ [le (num 100) N], naturalTerms.Holds f e := by
    intro f hf
    rw [List.mem_singleton] at hf
    exact hf ▸ Nsat
  have yes := (holds_le _ _ e).1 (naturalTerms_sound proof e sat)
  rw [eval_numeral] at yes
  exact grid_bit q (reportJT q y) (reportLT N) e hq (Nat.lt_of_lt_of_le (by decide : 0 < 8) yes) hnz

/-- The wider-box exclusion implies acceptance of the unmodified
principal scorer at the actual report parameters in the standard model. -/
theorem original_principal_acceptance (q N y : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hN : 100 ≤ termValue N e) (hy : 100 ≤ termValue y e)
    (hnz : letI : NeZero (termValue q e) := ⟨hq.ne'⟩
      ∀ s, InWiderBox (termValue (reportLT N) e) (termValue (reportJT q y) e+8) s →
        LFunctionTrivChar₁ (termValue q e) s ≠ 0) :
    termValue (ReportGridAcceptance.principalAt q N y) e = 1 := by
  let Γ : List (Fm PTm n) := [le one q, le (num 100) N, le (num 100) y, leftCertificateBit q N y ≐ one]
  have sat : ∀ f ∈ Γ, naturalTerms.Holds f e := by
    intro f hf
    simp only [Γ,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (holds_le _ _ e).2 hq
    · exact (holds_le _ _ e).2 (by simpa only [eval_numeral] using hN)
    · exact (holds_le _ _ e).2 (by simpa only [eval_numeral] using hy)
    · exact (holds_eq_one _ e).2 (left_bit_from_wider_box q N y e hq hN hnz)
  have proof : Γ ⊢[PRAAx] ReportGridAcceptance.principalAt q N y ≐ one :=
    report_accepts_of_certificate q N y Prf.hyp0 Prf.hyp0.wk Prf.hyp0.wk.wk Prf.hyp0.wk.wk.wk
  exact (holds_eq_one _ e).1 (naturalTerms_sound proof e sat)

private theorem prove_closed_one (t : PTm 0) (h : termValue t Fin.elim0 = 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] t ≐ one := by
  have read := LeanProofs.IPRA.eval_closed t
  rw [← TerminalMarkedRankNumerals.term_value_eq_ev t Fin.elim0,h] at read
  exact read

/-- For each closed choice of report inputs the semantic completeness
theorem yields an actual iPRA derivation of its signed certificate. -/
theorem closed_left_certificate (q N y : PTm 0)
    (hq : 0 < termValue q Fin.elim0) (hN : 100 ≤ termValue N Fin.elim0)
    (hnz : letI : NeZero (termValue q Fin.elim0) := ⟨hq.ne'⟩
      ∀ s, InWiderBox (termValue (reportLT N) Fin.elim0) (termValue (reportJT q y) Fin.elim0+8) s →
        LFunctionTrivChar₁ (termValue q Fin.elim0) s ≠ 0) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] leftCertificateBit q N y ≐ one := by
  exact prove_closed_one _ (left_bit_from_wider_box q N y Fin.elim0 hq hN hnz)

/-- Under the external analytic premise for fixed closed parameters,
the unchanged principal scorer has a closed object derivation. -/
theorem closed_principal_acceptance (q N y : PTm 0)
    (hq : 0 < termValue q Fin.elim0) (hN : 100 ≤ termValue N Fin.elim0)
    (hy : 100 ≤ termValue y Fin.elim0)
    (hnz : letI : NeZero (termValue q Fin.elim0) := ⟨hq.ne'⟩
      ∀ s, InWiderBox (termValue (reportLT N) Fin.elim0) (termValue (reportJT q y) Fin.elim0+8) s →
        LFunctionTrivChar₁ (termValue q Fin.elim0) s ≠ 0) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] ReportGridAcceptance.principalAt q N y ≐ one := by
  exact prove_closed_one _ (original_principal_acceptance q N y Fin.elim0 hq hN hy hnz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalMeshReportCompleteness
