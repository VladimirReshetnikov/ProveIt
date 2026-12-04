import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentGridFormula
import IPRADerivations.Foundations.BoundedSyntax

/-!
# Primitive-recursive acceptance for the literal rational contour grids

The compiled checks use the same scheduled Horner terms as the principal
and nonprincipal certificate formulas. Bounded reflection supplies the
equivalence in iPRA at arbitrary object inputs.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightGridAcceptance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bitF bounded_reflection)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open PrincipalRightGridFormula (denominatorT firstT samplingPrecisionT)
open RationalIntegerNormalization (normalize)
open QuadraticRightBoxGrid (centeredVertex normSquare)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rationalLESyntax (a b : PTm n) : BFm n :=
  .le (RationalArgmin.left a b) (RationalArgmin.left b a)

private def vertexSyntax (J D S H table i j : PTm n) : BFm n :=
  rationalLESyntax (normalize (ZT.ofNat one) (D*D))
    (normSquare (GaussianRationalHorner.evaluate table (centeredVertex J S H i j)))

def gridSyntax (q L H D : PTm n) (B : BFm (n+2)) : BFm n :=
  let S := denominatorT q L H D
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  .all (succ (num 4*S)) (.all (Syn.shift (succ (two*H*S)))
    (.imp (.le (up (firstT q L H D)) (var 1)) B))

/-- The active vertex tests on the actual principal grid. -/
def principalSyntax (q J L H D : PTm n) : BFm n :=
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  gridSyntax q L H D (vertexSyntax (up J) (up D) (up (denominatorT q L H D)) (up H)
    (ConciseIPRA.PTm.app PrincipalTaylorScheduledTable.scheduledTableF
      ![up q,up J,up (samplingPrecisionT D)]) (var 1) (var 0))

/-- The active vertex tests on the actual arbitrary nonprincipal grid. -/
def nonprincipalSyntax (C q h J L H D : PTm n) : BFm n :=
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  gridSyntax q L H D (vertexSyntax (up J) (up D) (up (denominatorT q L H D)) (up H)
    (NonprincipalExponentTaylorTable.scheduledTable (up C) (up q) (up h) (up J)
      (up (samplingPrecisionT D))) (var 1) (var 0))

/-- Run all principal rational vertex checks in a bounded primitive recursion. -/
def principalBit (q J L H D : PTm n) : PTm n := bit (principalSyntax q J L H D) var

/-- Run all nonprincipal rational vertex checks in a bounded primitive recursion. -/
def nonprincipalBit (C q h J L H D : PTm n) : PTm n := bit (nonprincipalSyntax C q h J L H D) var

private theorem move_first_bound (A : Fm PTm (n+1)) (B X : Fm PTm (n+2)) :
    Γ ⊢[PRAAx] Fm.iff (.all (A ⟶ .all (B ⟶ X))) (.all (.all (A.shift ⟶ B ⟶ X))) := by
  refine .andI (.impI (.allI (.allI (.impI (.impI ?_)))))
    (.impI (.allI (.impI (.allI (.impI ?_)))))
  · let F := Fm.all (A ⟶ .all (B ⟶ X))
    have row := (Prf.hyp0 : F :: Γ ⊢[PRAAx] F).shift.allE (var 0)
    rw [Fm.subst_up_succ_inst] at row
    have col : B :: A.shift :: List.map Fm.shift (List.map Fm.shift (F :: Γ))
        ⊢[PRAAx] (Fm.all (B ⟶ X)).shift := Prf.impE row.shift.wk.wk Prf.hyp1
    have inst := col.allE (var 0)
    rw [Fm.subst_up_succ_inst] at inst
    exact .impE inst Prf.hyp0
  · let F := Fm.all (Fm.all (A.shift ⟶ B ⟶ X))
    have row := (Prf.hyp0 : F :: Γ ⊢[PRAAx] F).shift.allE (var 0)
    rw [Fm.subst_up_succ_inst] at row
    have col := row.shift.allE (var 0)
    rw [Fm.subst_up_succ_inst] at col
    exact Prf.impE (Prf.impE col.wk.wk Prf.hyp1) Prf.hyp0

theorem verify_grid_syntax (q L H D : PTm n) (B : BFm (n+2)) :
    Γ ⊢[PRAAx] Fm.iff (bit (gridSyntax q L H D B) var ≐ one)
      (.all (.all (lt (var 1) (Syn.shift (Syn.shift (succ (num 4*denominatorT q L H D)))) ⟶
        lt (var 0) (Syn.shift (Syn.shift (succ (two*H*denominatorT q L H D)))) ⟶
        le (Syn.shift (Syn.shift (firstT q L H D))) (var 1) ⟶ formula B))) := by
  have compiled := bounded_reflection (Γ := Γ) (gridSyntax q L H D B) var
  rw [Fm.subst_id] at compiled
  have bounds := move_first_bound (Γ := Γ)
    (lt (var 0) (Syn.shift (succ (num 4*denominatorT q L H D))))
    (lt (var 0) (Syn.shift (Syn.shift (succ (two*H*denominatorT q L H D)))))
    (le (Syn.shift (Syn.shift (firstT q L H D))) (var 1) ⟶ formula B)
  simp only [Fm.shift,subst_lt,Syn.shift,Syn.subst_var,Fin.succ_zero_eq_one] at bounds
  refine .andI (.impI (bounds.wk.iffMp (compiled.wk.iffMp Prf.hyp0)))
    (.impI (compiled.wk.iffMpr (bounds.wk.iffMpr Prf.hyp0)))

/-- At arbitrary object inputs the executable principal check accepts exactly
when the original certificate formula holds, provably in iPRA. -/
theorem principal_verify (q J L H D : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (principalBit q J L H D ≐ one)
      (PrincipalRightGridFormula.gridFormula q J L H D) :=
  verify_grid_syntax q L H D _

/-- At arbitrary object inputs the executable nonprincipal check accepts
exactly when the original certificate formula holds, provably in iPRA. -/
theorem nonprincipal_verify (C q h J L H D : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (nonprincipalBit C q h J L H D ≐ one)
      (NonprincipalExponentGridFormula.gridFormula C q h J L H D) :=
  verify_grid_syntax q L H D _

private theorem holds_iff {A B : Fm PTm n} (e : Fin n → ℕ)
    (p : ([] : List (Fm PTm n)) ⊢[PRAAx] Fm.iff A B) :
    naturalTerms.Holds A e ↔ naturalTerms.Holds B e := by
  have h := naturalTerms_sound p e (by simp)
  exact ⟨h.1,h.2⟩

/-- A bit evaluated at any natural assignment reads back the finite principal certificate. -/
theorem read_principalBit (q J L H D : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e) (hD : 0 < termValue D e) :
    termValue (principalBit q J L H D) e = 1 ↔ PrincipalRightRationalGrid.GridCertified
      (termValue q e) (termValue J e) (termValue L e) (termValue H e) (termValue D e) :=
  (holds_iff e (principal_verify q J L H D)).trans
    (PrincipalRightGridFormula.holds_gridFormula_iff q J L H D e hq hL hD)

/-- A bit evaluated at any natural assignment reads back the finite nonprincipal certificate. -/
theorem read_nonprincipalBit (C q h J L H D : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e) (hD : 0 < termValue D e) :
    termValue (nonprincipalBit C q h J L H D) e = 1 ↔
      NonprincipalExponentRightBox.GridCertified C q h J L H D e :=
  (holds_iff e (nonprincipal_verify C q h J L H D)).trans
    (NonprincipalExponentGridFormula.holds_gridFormula_iff C q h J L H D e hq hL hD)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightGridAcceptance
