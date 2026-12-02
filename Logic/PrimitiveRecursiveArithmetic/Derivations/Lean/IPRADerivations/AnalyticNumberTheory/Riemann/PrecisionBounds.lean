import ConciseIPRA.Interpretation
import IPRADerivations.AnalyticNumberTheory.Riemann.CountdownTests
import IPRADerivations.AnalyticNumberTheory.Riemann.CompilerSemantics

/-! Imported from the packet `analytic-number-theory/riemann_ipra_formalization_2026-11-20`,
`PrecisionBounds.lean`: the namespace is placed under `LeanProofs.IPRA.AnalyticNumberTheory.Riemann`, the imports
are rewritten to the library, and axioms are audited in `Checks/Axioms.lean`. -/

/-! Bounded multiples and finite removal of additive precision in object iPRA. -/
namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PrecisionBounds
open LeanProofs.ConciseIPRA LeanProofs.IPRA Syn CountdownTests
open scoped Fm
open PTm (app zero succ)

variable {n m k : Nat} {Γ : List (Fm PTm n)}

private def addT (x y : PTm n) := app PacketLanguage.addR (Fin.cases x fun _ => y)

private theorem addT_eq (x y : PTm n) : addT x y = x+y :=
  congrArg (app _) (funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))

private theorem rightDrop (j : PTm n) {x y : PTm n} (h : Prf PRAAx Γ (x ≐ y)) :
    Prf PRAAx Γ (drop j x ≐ drop j y) := congrApp _ (Fin.cases (Prf.eqRefl _) (fun _ => h))

/-- Recurse on the first argument and prepend one copy of the second argument. -/
def scaleR : PR 2 := .prec PacketLanguage.zeroR
  (.comp PacketLanguage.addR (Fin.cases (.proj 2) fun _ => .proj 1))

def scale (z k : PTm n) := app scaleR (Fin.cases z fun _ => k)

private theorem scale0 (k : PTm n) : Prf PRAAx Γ (scale zero k ≐ zero) :=
  (PRA.precZero _ _ (fun _ => k)).eqTrans (zeroK_eq _)

private theorem scale_congr {x y : PTm n} (h : Prf PRAAx Γ (x ≐ y)) (k : PTm n) :
    Prf PRAAx Γ (scale x k ≐ scale y k) := congrApp _ (Fin.cases h (fun _ => Prf.eqRefl _))

private theorem scaleS (z k : PTm n) : Prf PRAAx Γ (scale (succ z) k ≐ addT k (scale z k)) := by
  let xs := (Fin.cases z (Fin.cases (scale z k) (fun _ => k)) : Fin 3 → PTm n)
  apply Prf.eqTrans (PRA.precSucc _ _ z (fun _ => k))
  apply Prf.eqTrans (PRA.comp _ _ xs)
  exact congrApp _ (Fin.cases (PRA.proj 2 xs) (fun _ => PRA.proj 1 xs))

@[simp] private theorem subScale (σ : Fin n → PTm m) (j x : PTm n) :
    subst σ (scale j x) = scale (subst σ j) (subst σ x) := by
  apply congrArg (app _); exact funext (Fin.cases rfl fun _ => rfl)

private theorem remaining (j y : PTm n) :
    Prf PRAAx Γ (drop j (addT (succ j) y) ≐ succ y) := by
  rw [drop_eq_monus, addT_eq]
  have reorder : Prf PRAAx Γ (succ j+y ≐ succ y+j) :=
    (succ_add j y).eqTrans ((congrSucc (add_comm j y)).eqTrans (succ_add y j).eqSymm)
  exact (congrMonus reorder (.eqRefl _)).eqTrans (add_monus _ _)

/-- A single multiplier J+1 detects strict positive excess against budget J. -/
theorem finite_recovery (J z : PTm n) :
    Prf PRAAx Γ ((drop J (scale z (succ J)) ≐ zero) ⟶ (z ≐ zero)) := by
  apply Prf.impI
  apply Prf.orE (zero_or_succ z)
  · exact Prf.hyp0
  · let p := LeanProofs.IPRA.PTm.pred z
    let Δ := (z ≐ succ p) :: (drop J (scale z (succ J)) ≐ zero) :: Γ
    have scaled : Prf PRAAx Δ (scale z (succ J) ≐ addT (succ J) (scale p (succ J))) :=
      (scale_congr Prf.hyp0 (succ J)).eqTrans (scaleS p (succ J))
    have left := (rightDrop J scaled).eqTrans (remaining J _)
    exact succ_ne_zero' _ (left.eqSymm.eqTrans Prf.hyp1)

private theorem within_zero (J k : PTm n) {z : PTm n} (h : Prf PRAAx Γ (z ≐ zero)) :
    Prf PRAAx Γ (drop J (scale z k) ≐ zero) :=
  (rightDrop J ((scale_congr h k).eqTrans (scale0 _))).eqTrans (drop_at_zero _)

def allMultiples (J z : PTm n) : Fm PTm n :=
  .all (drop (Syn.shift J) (scale (Syn.shift z) (var 0)) ≐ zero)

theorem fixed_budget (J z : PTm n) :
    Prf PRAAx [] (Fm.iff (z ≐ zero) (allMultiples J z)) := by
  apply Prf.iffI
  · apply Prf.impI
    apply Prf.allI
    apply within_zero
    simpa [Fm.shift,Syn.shift] using (Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := z ≐ zero)).shift
  · apply Prf.impI
    apply Prf.impE (finite_recovery J z)
    have h := Prf.allE (succ J) (Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := allMultiples J z))
    simpa [allMultiples] using h

def bounded (z : PTm n) : Fm PTm n := .ex (allMultiples (var 0) (Syn.shift z))

@[simp] private theorem substAllMultiples (σ : Fin n → PTm m) (J z : PTm n) :
    (allMultiples J z).subst σ = allMultiples (subst σ J) (subst σ z) := by
  simp only [allMultiples,Fm.subst_all,Fm.subst_eq,substDrop,subScale,PTm.subst_zero,subst_var,up_zero]
  congr 3 <;> simp [Syn.subst_shift,Syn.shift_subst]

theorem bounded_iff (z : PTm n) : Prf PRAAx [] (Fm.iff (z ≐ zero) (bounded z)) := by
  apply Prf.iffI
  · apply Prf.impI
    apply Prf.exI zero
    simpa [bounded] using Prf.iffMp (Prf.ofNil (fixed_budget zero z)) (Prf.hyp0 (Γ := []))
  · apply Prf.impI
    apply Prf.exE Prf.hyp0
    have hz := Prf.iffMpr (Prf.ofNil (fixed_budget (var 0) (Syn.shift z)))
      (Prf.hyp0 (Γ := [(bounded z).shift]))
    simpa [Fm.shift,Syn.shift,bounded] using hz

def transform : {q : Nat} → Fm PTm q → Fm PTm q
  | _, .all A => .all (transform A)
  | _, .eq z _ => bounded z
  | _, A => A

theorem equivalence {A : Fm PTm n} (ha : RHCounterexamples.UniversalZero A) :
    Prf PRAAx [] (Fm.iff A (transform A)) := by
  induction ha with
  | matrix z => exact bounded_iff z
  | binder _ ih => exact Prf.iffAll ih

theorem rh : Prf PRAAx [] (Fm.iff RiemannIPRA.RH (transform RiemannIPRA.RH)) :=
  equivalence (.binder (.matrix _))
theorem grh : Prf PRAAx [] (Fm.iff RiemannIPRA.GRH (transform RiemannIPRA.GRH)) :=
  equivalence (.binder (.binder (.matrix _)))
theorem erh : Prf PRAAx [] (Fm.iff RiemannIPRA.ERH (transform RiemannIPRA.ERH)) :=
  equivalence (.binder (.binder (.binder (.binder (.binder (.matrix _))))))

open PacketLanguage in
theorem numerical_scale (z k : Nat) : value scaleR (Fin.cases z fun _ => k) = z*k := by
  change Nat.rec (motive := fun _ => Nat) (value (zeroR (n := 1)) (fun _ => k)) (fun j y => value (.comp addR (Fin.cases (.proj (2 : Fin 3)) fun _ => .proj 1))
    (Fin.cases j (Fin.cases y (fun _ => k)))) z = _
  rw [value_zeroR]
  have hs : (fun j y : Nat => value (.comp addR (Fin.cases (.proj (2 : Fin 3)) fun _ => .proj 1))
      (Fin.cases j (Fin.cases y (fun _ => k)))) = (fun _ y => k+y) := by
    funext j y
    rw [value, value_addR]
    rfl
  rw [hs]
  induction z with
  | zero => simp
  | succ z ih => change k + _ = _; rw [ih,Nat.succ_mul,Nat.add_comm k]

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PrecisionBounds
