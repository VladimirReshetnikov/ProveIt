import IPRADerivations.AnalyticNumberTheory.GRH.ComplexQuarticGridCertificate
import IPRADerivations.AnalyticNumberTheory.GRH.StandardBoundedNumerals

/-!
# Compile the original center tests over the finite quartic grid

The program uses the common stage and ordinate budget. It tests the
original center guard only on the columns at or to the right of the
first real index.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticGridProgram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula formula_subst bit bounded_reflection)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms termValue naturalTerms_sound)
open StandardBoundedNumerals (prove_bounded_at_numerals)
open StandardArithmetic (eval_succ eval_add eval_mul eval_var eval_shift holds_le holds_lt)
open ComplexQuarticCauchyName (stageValue)
open ComplexQuarticNameMargin (guards cutoff marginNumerator marginDenominator)
open ComplexQuarticOrdinate (ordinateGap)
open GaussianRationalMetric (squaredTolerance qnormSq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def primeSyntax (p : PTm n) : BFm n :=
  .and (.le two p) (.all p (.imp (.le two (var 0))
    (.not (.eq (rem (Syn.shift p) (var 0)) zero))))

private theorem guard_prime (p : PTm n) : Γ ⊢[PRAAx] Fm.iff (formula (primeSyntax p)) (Primes.prime p) := by
  refine .andI (.impI ?_) (.impI ?_)
  · refine .andI Prf.hyp0.andE₁ (.allI (.impI (.impI ?_)))
    let a := formula (primeSyntax p)
    have h := (Prf.hyp0 : a :: Γ ⊢[PRAAx] a).andE₂
    have inst := h.shift.allE (var 0)
    rw [Fm.subst_up_succ_inst] at inst
    exact .impE (.impE inst.wk.wk Prf.hyp0) Prf.hyp1
  · refine .andI Prf.hyp0.andE₁ (.allI (.impI (.impI ?_)))
    let a := Primes.prime p
    have h := (Prf.hyp0 : a :: Γ ⊢[PRAAx] a).andE₂
    have inst := h.shift.allE (var 0)
    rw [Fm.subst_up_succ_inst] at inst
    exact .impE (.impE inst.wk.wk Prf.hyp0) Prf.hyp1

/-- Bounded syntax for the original unchanged center guard. -/
def centerSyntax (t m a b j y S H D : PTm n) : BFm n :=
  let ordinate := Foundations.GapDecision.zabs (⟨j,y⟩ : ZT n)
  let sample := stageValue t m a b j y S
  let A := squaredTolerance two D
  let B := qnormSq sample
  .and (.and (primeSyntax (qchP m)) (.and (.le one b) (.and (.le b (two*(a+zero)))
    (.and (.le one S) (.le ordinate (H*S))))))
    (.and (.le one D) (.and (.le zero zero) (.and (.le (ordinateGap j y j y) zero)
      (.and (.le ordinate (H*S)) (.and (.le (cutoff t m*zero) S) (.and (.le H (cutoff t m))
        (.and (.le (marginNumerator t m b zero zero S H*D) (marginDenominator t b S))
          (.le (RationalArgmin.left A B) (RationalArgmin.left B A)))))))))

/-- A successful compiled center check gives the original iPRA guard, and
the original guard implies success. -/
theorem center_syntax_iff (t m a b j y S H D : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (formula (centerSyntax t m a b j y S H D))
      (guards t m a b zero zero j y j y S H zero D) := by
  refine .andI (.impI ?_) (.impI ?_)
  · exact .andI (.andI ((guard_prime _).iffMp Prf.hyp0.andE₁.andE₁) Prf.hyp0.andE₁.andE₂) Prf.hyp0.andE₂
  · exact .andI (.andI ((guard_prime _).iffMpr Prf.hyp0.andE₁.andE₁) Prf.hyp0.andE₁.andE₂) Prf.hyp0.andE₂

private def centerTemplate : BFm 9 :=
  centerSyntax (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)

private def centerInputs (m S H D t : PTm n) : Fin 9 → PTm (n+2) :=
  ![Syn.shift (Syn.shift t), Syn.shift (Syn.shift m), var 1,
    Syn.shift (Syn.shift S), var 0, Syn.shift (Syn.shift (H*S)),
    Syn.shift (Syn.shift S), Syn.shift (Syn.shift H), Syn.shift (Syn.shift D)]

/-- Rectangle dimensions, first column, and common stage of the finite certificate. -/
def gridSyntax (m S first H D t : PTm n) : BFm n :=
  .all (succ (num 4*S)) (.all (Syn.shift (succ (two*H*S)))
    (.imp (.le (Syn.shift (Syn.shift first)) (var 1)) (centerTemplate.subst (centerInputs m S H D t))))

/-- Primitive-recursive verifier for the entire finite grid. -/
def gridBit (m S first H D t : PTm n) : PTm n :=
  bit (gridSyntax m S first H D t) var

/-- The object verifier accepts exactly when the encoded checks hold. -/
theorem grid_verify (m S first H D t : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (gridBit m S first H D t ≐ one) (formula (gridSyntax m S first H D t)) := by
  simpa only [gridBit, Fm.subst_id] using bounded_reflection (Γ := Γ) (gridSyntax m S first H D t) var

open ComplexQuarticBoxCover (GridCertified InBox scale first centerGuard)
open ComplexQuarticGridCertificate (centerStage certified_grid_of_margin)
open QuarticCharacterReading (character)

/-- The original grid test on the tuple of modulus parameter, denominator,
first column, height, margin denominator, and common stage. -/
def originalGrid : BFm 6 := gridSyntax (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)

/-- Supply the report's denominator, first column, and common stage. -/
def gridData (m L H D : ℕ) : Fin 6 → ℕ :=
  ![m, scale m L H D, first m L H D, H, D, centerStage m H D]

private theorem model_center (t m a b j y S H D : ℕ) (h : centerGuard t m a b j y S H D) :
    naturalTerms.Holds (formula centerTemplate) ![t,m,a,b,j,y,S,H,D] := by
  let g := guards (var 0 : PTm 9) (var 1) (var 2) (var 3) zero zero
    (var 4) (var 5) (var 4) (var 5) (var 6) (var 7) zero (var 8)
  have hp := center_syntax_iff (Γ := [g]) (var 0) (var 1) (var 2) (var 3)
    (var 4) (var 5) (var 6) (var 7) (var 8)
  exact naturalTerms_sound (hp.iffMpr Prf.hyp0) _ (fun φ hφ => (List.mem_singleton.mp hφ) ▸ h)

/-- Read the scheduled grid as the original bounded compiler formula. -/
theorem holds_grid_of_certificate (m L H D : ℕ)
    (h : GridCertified m L H D (fun _ _ => centerStage m H D) (fun _ _ => H)) :
    naturalTerms.Holds (formula originalGrid) (gridData m L H D) := by
  let e := gridData m L H D
  let S := scale m L H D
  let f := first m L H D
  let t := centerStage m H D
  simp only [originalGrid, gridSyntax, formula]
  intro i hi j hj hf
  have ib := (holds_lt _ _ (Fin.cases i e)).1 hi
  have jb := (holds_lt _ _ (Fin.cases j (Fin.cases i e))).1 hj
  change naturalTerms.Holds (le (Syn.shift (Syn.shift (var 2 : PTm 6))) (var 1)) (Fin.cases j (Fin.cases i e)) at hf
  have fi := (holds_le _ _ _).1 hf
  simp only [eval_shift, eval_succ, eval_mul, eval_var] at ib jb fi
  change i < 4*S+1 at ib
  change j < 2*H*S+1 at jb
  change f ≤ i at fi
  have hc := h ⟨i,ib⟩ ⟨j,jb⟩ fi
  rw [formula_subst, naturalTerms.holds_subst]
  have same : (fun k : Fin 9 => termValue
      (centerInputs (var 0 : PTm 6) (var 1) (var 3) (var 4) (var 5) k) (Fin.cases j (Fin.cases i e))) =
      ![t,m,i,S,j,H*S,S,H,D] := by
    funext k
    fin_cases k <;> try rfl
    change termValue (Syn.shift (Syn.shift ((var 3 : PTm 6)*var 1))) (Fin.cases j (Fin.cases i e)) = H*S
    rw [eval_shift, eval_shift, eval_mul, eval_var, eval_var]
    rfl
  change naturalTerms.Holds (formula centerTemplate) (fun k => termValue _ _)
  rw [same]
  exact model_center t m i S j (H*S) S H D hc

/-- A known margin on the original right box gives a closed iPRA proof
of every compiled guard at the selected numeral inputs. -/
theorem prove_grid_at_numerals (m L H D : ℕ) (hm : Nat.Prime (4*m+1)) (hL : 0 < L) (hD : 0 < D)
    (h : ∀ z, InBox L H z → (3 : ℝ)/D ≤ ‖(character m hm).LFunction z‖) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] (formula originalGrid).subst (fun i => num (gridData m L H D i)) :=
  prove_bounded_at_numerals _ _ (holds_grid_of_certificate m L H D (certified_grid_of_margin m L H D hm hL hD h))

/-- The six-argument primitive-recursive program for the checked grid. -/
def originalGridF : PR 6 := PTm.toPR (bit originalGrid var)

/-- The same numeral inputs make the literal compiled grid bit accept in iPRA. -/
theorem prove_grid_bit_at_numerals (m L H D : ℕ) (hm : Nat.Prime (4*m+1)) (hL : 0 < L) (hD : 0 < D)
    (h : ∀ z, InBox L H z → (3 : ℝ)/D ≤ ‖(character m hm).LFunction z‖) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] bit originalGrid (fun i => num (gridData m L H D i)) ≐ one :=
  (bounded_reflection originalGrid _).iffMpr (prove_grid_at_numerals m L H D hm hL hD h)

/-- A zero-free box supplies a positive denominator giving a closed iPRA
proof of acceptance for the literal verifier at the scheduled inputs. -/
theorem exists_grid_proof_of_zero_free (m L H : ℕ) (hm : Nat.Prime (4*m+1)) (hL : 0 < L)
    (h : ∀ z, InBox L H z → (character m hm).LFunction z ≠ 0) :
    ∃ D, 0 < D ∧
      (([] : List (Fm PTm 0)) ⊢[PRAAx] bit originalGrid (fun i => num (gridData m L H D i)) ≐ one) := by
  obtain ⟨D, hD, certified⟩ := (ComplexQuarticGridCertificate.exists_certified_grid_iff_zero_free m L H hm hL).2 h
  exact ⟨D, hD, (bounded_reflection originalGrid _).iffMpr
    (prove_bounded_at_numerals _ _ (holds_grid_of_certificate m L H D certified))⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticGridProgram
