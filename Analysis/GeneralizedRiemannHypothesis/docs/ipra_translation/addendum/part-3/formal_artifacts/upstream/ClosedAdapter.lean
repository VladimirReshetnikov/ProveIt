import Std
notation "ℕ" => Nat

/-!
# Scoped syntax with simultaneous substitution

A term syntax is a family `T : ℕ → Type`, where `T n` is the type of terms whose
free variables are among `n` de Bruijn indices, together with variables and
capture-avoiding simultaneous substitution satisfying the three monad laws.
The class `Syn` records exactly this.  First-order formulas `Fm T n` with
equality, and their substitution calculus, are developed once for every such
syntax; the bound variable of a quantifier is index `0`.
-/

namespace LeanProofs.ConciseIPRA

/-- Case analysis on `Fin (n + 2)` at index `1`, which `simp` writes as a numeral. -/
@[simp] theorem finCases_one {α : Sort _} {n : ℕ} (a : α) (f : Fin (n + 1) → α) :
    (Fin.cases a f : Fin (n + 2) → α) 1 = f 0 := rfl

/-- A scoped term syntax: variables and simultaneous substitution with the
monad laws. -/
class Syn (T : ℕ → Type) where
  /-- The variable with a given index. -/
  var : {n : ℕ} → Fin n → T n
  /-- Simultaneous capture-avoiding substitution. -/
  subst : {n m : ℕ} → (Fin n → T m) → T n → T m
  subst_var : ∀ {n m : ℕ} (σ : Fin n → T m) (i : Fin n), subst σ (var i) = σ i
  subst_id : ∀ {n : ℕ} (t : T n), subst var t = t
  subst_subst : ∀ {n m k : ℕ} (σ : Fin n → T m) (τ : Fin m → T k) (t : T n),
    subst τ (subst σ t) = subst (fun i => subst τ (σ i)) t

attribute [simp] Syn.subst_var Syn.subst_id

namespace Syn

variable {T : ℕ → Type} [Syn T] {n m k : ℕ}

/-- Weakening by one new variable, which receives index `0`. -/
def shift (t : T n) : T (n + 1) := subst (fun i => var i.succ) t

/-- Lifting of a substitution under one binder. -/
def up (σ : Fin n → T m) : Fin (n + 1) → T (m + 1) :=
  Fin.cases (var 0) (fun i => shift (σ i))

/-- The substitution instantiating variable `0`. -/
def inst (t : T n) : Fin (n + 1) → T n := Fin.cases t var

@[simp] theorem up_zero (σ : Fin n → T m) : up σ 0 = var 0 := rfl

@[simp] theorem up_succ (σ : Fin n → T m) (i : Fin n) : up σ i.succ = shift (σ i) := by
  simp [up]

@[simp] theorem inst_zero (t : T n) : inst t 0 = t := rfl

@[simp] theorem inst_succ (t : T n) (i : Fin n) : inst t i.succ = var i := by
  simp [inst]

@[simp] theorem shift_var (i : Fin n) : shift (var i : T n) = var i.succ := by
  simp [shift]

/-- The substitution replacing variable `0` by a term that may mention it. -/
def repl (s : T (n + 1)) : Fin (n + 1) → T (n + 1) := Fin.cases s (fun i => var i.succ)

@[simp] theorem repl_zero (s : T (n + 1)) : repl s 0 = s := rfl

@[simp] theorem repl_succ (s : T (n + 1)) (i : Fin n) : repl s i.succ = var i.succ := by
  simp [repl]

@[simp] theorem up_one (σ : Fin (n + 1) → T m) : up σ 1 = shift (σ 0) := up_succ σ 0

@[simp] theorem inst_one (t : T (n + 1)) : inst t 1 = var 0 := inst_succ t 0

theorem up_var : up (var : Fin n → T n) = var := by
  refine funext (Fin.cases ?_ fun j => ?_) <;> simp

theorem subst_shift (σ : Fin (n + 1) → T m) (t : T n) :
    subst σ (shift t) = subst (fun i => σ i.succ) t := by
  simp [shift, subst_subst]

theorem shift_subst (σ : Fin n → T m) (t : T n) :
    shift (subst σ t) = subst (fun i => shift (σ i)) t :=
  subst_subst _ _ _

theorem up_comp (σ : Fin n → T m) (τ : Fin m → T k) :
    (fun i => subst (up τ) (up σ i)) = up (fun i => subst τ (σ i)) := by
  refine funext (Fin.cases ?_ fun j => ?_)
  · simp
  · simp [subst_shift, shift_subst]

@[simp] theorem subst_inst_shift (t s : T n) : subst (inst t) (shift s) = s := by
  simp [subst_shift]

theorem inst_comp_up (σ : Fin n → T m) (t : T n) :
    (fun i => subst (inst (subst σ t)) (up σ i)) = fun i => subst σ (inst t i) := by
  refine funext (Fin.cases ?_ fun j => ?_) <;> simp

end Syn

open Syn

/-- First-order formulas with equality over a scoped term syntax. -/
inductive Fm (T : ℕ → Type) : ℕ → Type
  | eq {n : ℕ} (s t : T n) : Fm T n
  | bot {n : ℕ} : Fm T n
  | and {n : ℕ} (φ ψ : Fm T n) : Fm T n
  | or {n : ℕ} (φ ψ : Fm T n) : Fm T n
  | imp {n : ℕ} (φ ψ : Fm T n) : Fm T n
  | all {n : ℕ} (φ : Fm T (n + 1)) : Fm T n
  | ex {n : ℕ} (φ : Fm T (n + 1)) : Fm T n

namespace Fm

variable {T : ℕ → Type} [Syn T] {n m k : ℕ}

scoped infix:50 " ≐ " => Fm.eq
scoped infixr:35 " ⋏ " => Fm.and
scoped infixr:30 " ⋎ " => Fm.or
scoped infixr:25 " ⟶ " => Fm.imp

/-- Simultaneous substitution in a formula. -/
def subst : {n m : ℕ} → Fm T n → (Fin n → T m) → Fm T m
  | _, _, eq s t, σ => eq (Syn.subst σ s) (Syn.subst σ t)
  | _, _, bot, _ => bot
  | _, _, and φ ψ, σ => and (φ.subst σ) (ψ.subst σ)
  | _, _, or φ ψ, σ => or (φ.subst σ) (ψ.subst σ)
  | _, _, imp φ ψ, σ => imp (φ.subst σ) (ψ.subst σ)
  | _, _, all φ, σ => all (φ.subst (up σ))
  | _, _, ex φ, σ => ex (φ.subst (up σ))

/-- Weakening of a formula by one new variable with index `0`. -/
def shift (φ : Fm T n) : Fm T (n + 1) := φ.subst (fun i => var i.succ)

/-- Biimplication. -/
def iff (φ ψ : Fm T n) : Fm T n := and (imp φ ψ) (imp ψ φ)

/-- Quantifier-free formulas. -/
def QF : {n : ℕ} → Fm T n → Prop
  | _, eq _ _ => True
  | _, bot => True
  | _, and φ ψ => φ.QF ∧ ψ.QF
  | _, or φ ψ => φ.QF ∧ ψ.QF
  | _, imp φ ψ => φ.QF ∧ ψ.QF
  | _, all _ => False
  | _, ex _ => False

@[simp] theorem subst_eq (s t : T n) (σ : Fin n → T m) :
    (eq s t).subst σ = eq (Syn.subst σ s) (Syn.subst σ t) := rfl
@[simp] theorem subst_bot (σ : Fin n → T m) : (bot : Fm T n).subst σ = bot := rfl
@[simp] theorem subst_and (φ ψ : Fm T n) (σ : Fin n → T m) :
    (and φ ψ).subst σ = and (φ.subst σ) (ψ.subst σ) := rfl
@[simp] theorem subst_or (φ ψ : Fm T n) (σ : Fin n → T m) :
    (or φ ψ).subst σ = or (φ.subst σ) (ψ.subst σ) := rfl
@[simp] theorem subst_imp (φ ψ : Fm T n) (σ : Fin n → T m) :
    (imp φ ψ).subst σ = imp (φ.subst σ) (ψ.subst σ) := rfl
@[simp] theorem subst_all (φ : Fm T (n + 1)) (σ : Fin n → T m) :
    (all φ).subst σ = all (φ.subst (up σ)) := rfl
@[simp] theorem subst_ex (φ : Fm T (n + 1)) (σ : Fin n → T m) :
    (ex φ).subst σ = ex (φ.subst (up σ)) := rfl

@[simp] theorem subst_id (φ : Fm T n) : φ.subst var = φ := by
  induction φ <;> simp_all [up_var]

theorem subst_subst (φ : Fm T n) :
    ∀ {m k : ℕ} (σ : Fin n → T m) (τ : Fin m → T k),
      (φ.subst σ).subst τ = φ.subst (fun i => Syn.subst τ (σ i)) := by
  induction φ <;> intro m k σ τ <;> simp_all [Syn.subst_subst, up_comp]

theorem shift_subst (φ : Fm T n) (σ : Fin n → T m) :
    (φ.subst σ).shift = φ.subst (fun i => Syn.shift (σ i)) := by
  simp [shift, subst_subst, Syn.shift]

theorem subst_shift (φ : Fm T n) (σ : Fin (n + 1) → T m) :
    φ.shift.subst σ = φ.subst (fun i => σ i.succ) := by
  simp [shift, subst_subst]

/-- Weakening commutes with substitution, in the form used under binders. -/
theorem shift_subst_up (φ : Fm T n) (σ : Fin n → T m) :
    φ.shift.subst (up σ) = (φ.subst σ).shift := by
  simp [subst_shift, shift_subst]

/-- Instantiation of the bound variable commutes with substitution. -/
theorem subst_inst (φ : Fm T (n + 1)) (σ : Fin n → T m) (t : T n) :
    (φ.subst (inst t)).subst σ = (φ.subst (up σ)).subst (inst (Syn.subst σ t)) := by
  simp [subst_subst, inst_comp_up]

end Fm

end LeanProofs.ConciseIPRA

/-!
# Intuitionistic natural deduction with equality

`Prf Ax Γ φ` is derivability of `φ` from the hypotheses `Γ` in intuitionistic
first-order logic with equality over the theory `Ax`.  Everything is scoped:
a sequent lives over a fixed number `n` of free variables, and the quantifier
rules move between `n` and `n + 1`.

A theory is a family of open axioms.  The axiom rule instantiates the free
variables of an axiom by arbitrary terms, so an axiom is read universally and
derivability is closed under substitution for every theory (`Prf.subst`).

Equality is governed by reflexivity and a simultaneous Leibniz rule: two
pointwise provably equal substitutions may be exchanged in any formula.
-/

namespace LeanProofs.ConciseIPRA

open Syn
open scoped Fm

variable {T : ℕ → Type} [Syn T]

/-- A theory: a family of open axioms, one set for each number of free
variables. -/
abbrev Theory (T : ℕ → Type) := (k : ℕ) → Fm T k → Prop

/-- Intuitionistic natural deduction with equality over a theory. -/
inductive Prf (Ax : Theory T) : {n : ℕ} → List (Fm T n) → Fm T n → Prop
  | hyp {n : ℕ} {Γ : List (Fm T n)} {φ : Fm T n} (h : φ ∈ Γ) : Prf Ax Γ φ
  | ax {n k : ℕ} {Γ : List (Fm T n)} {φ : Fm T k} (h : Ax k φ) (σ : Fin k → T n) :
      Prf Ax Γ (φ.subst σ)
  | botE {n : ℕ} {Γ : List (Fm T n)} (φ : Fm T n) (h : Prf Ax Γ Fm.bot) : Prf Ax Γ φ
  | andI {n : ℕ} {Γ : List (Fm T n)} {φ ψ : Fm T n}
      (h₁ : Prf Ax Γ φ) (h₂ : Prf Ax Γ ψ) : Prf Ax Γ (φ ⋏ ψ)
  | andE₁ {n : ℕ} {Γ : List (Fm T n)} {φ ψ : Fm T n} (h : Prf Ax Γ (φ ⋏ ψ)) : Prf Ax Γ φ
  | andE₂ {n : ℕ} {Γ : List (Fm T n)} {φ ψ : Fm T n} (h : Prf Ax Γ (φ ⋏ ψ)) : Prf Ax Γ ψ
  | orI₁ {n : ℕ} {Γ : List (Fm T n)} {φ ψ : Fm T n} (h : Prf Ax Γ φ) : Prf Ax Γ (φ ⋎ ψ)
  | orI₂ {n : ℕ} {Γ : List (Fm T n)} {φ ψ : Fm T n} (h : Prf Ax Γ ψ) : Prf Ax Γ (φ ⋎ ψ)
  | orE {n : ℕ} {Γ : List (Fm T n)} {φ ψ χ : Fm T n} (h : Prf Ax Γ (φ ⋎ ψ))
      (h₁ : Prf Ax (φ :: Γ) χ) (h₂ : Prf Ax (ψ :: Γ) χ) : Prf Ax Γ χ
  | impI {n : ℕ} {Γ : List (Fm T n)} {φ ψ : Fm T n} (h : Prf Ax (φ :: Γ) ψ) :
      Prf Ax Γ (φ ⟶ ψ)
  | impE {n : ℕ} {Γ : List (Fm T n)} {φ ψ : Fm T n}
      (h₁ : Prf Ax Γ (φ ⟶ ψ)) (h₂ : Prf Ax Γ φ) : Prf Ax Γ ψ
  | allI {n : ℕ} {Γ : List (Fm T n)} {φ : Fm T (n + 1)}
      (h : Prf Ax (Γ.map Fm.shift) φ) : Prf Ax Γ (Fm.all φ)
  | allE {n : ℕ} {Γ : List (Fm T n)} {φ : Fm T (n + 1)} (t : T n)
      (h : Prf Ax Γ (Fm.all φ)) : Prf Ax Γ (φ.subst (inst t))
  | exI {n : ℕ} {Γ : List (Fm T n)} {φ : Fm T (n + 1)} (t : T n)
      (h : Prf Ax Γ (φ.subst (inst t))) : Prf Ax Γ (Fm.ex φ)
  | exE {n : ℕ} {Γ : List (Fm T n)} {φ : Fm T (n + 1)} {ψ : Fm T n}
      (h₁ : Prf Ax Γ (Fm.ex φ)) (h₂ : Prf Ax (φ :: Γ.map Fm.shift) ψ.shift) : Prf Ax Γ ψ
  | eqRefl {n : ℕ} {Γ : List (Fm T n)} (t : T n) : Prf Ax Γ (t ≐ t)
  | eqSubst {n k : ℕ} {Γ : List (Fm T n)} (φ : Fm T k) (σ σ' : Fin k → T n)
      (h₁ : ∀ i, Prf Ax Γ (σ i ≐ σ' i)) (h₂ : Prf Ax Γ (φ.subst σ)) :
      Prf Ax Γ (φ.subst σ')

@[inherit_doc] scoped notation:20 Γ:21 " ⊢[" Ax "] " φ:20 => Prf Ax Γ φ

namespace Fm

variable {n m : ℕ}

theorem map_shift_subst (Γ : List (Fm T n)) (σ : Fin n → T m) :
    (Γ.map Fm.shift).map (fun φ => φ.subst (up σ))
      = (Γ.map (fun φ => φ.subst σ)).map Fm.shift := by
  induction Γ with
  | nil => rfl
  | cons φ Γ ih => simp only [List.map_cons, ih, Fm.shift_subst_up]

/-- Opening a binder and instantiating it by its own variable is the identity. -/
theorem subst_up_succ_inst (φ : Fm T (n + 1)) :
    (φ.subst (up (fun i => var i.succ))).subst (inst (var 0)) = φ := by
  have e : (fun i => Syn.subst (inst (var 0 : T (n + 1)))
      (up (fun j : Fin n => (var j.succ : T (n + 1))) i)) = var := by
    refine funext (Fin.cases ?_ fun j => ?_) <;> simp
  rw [Fm.subst_subst, e, Fm.subst_id]

end Fm

namespace Prf

variable {Ax : Theory T} {n m : ℕ} {Γ Δ : List (Fm T n)} {φ ψ χ : Fm T n}

/-- Derivability is closed under substitution of terms for free variables and
under weakening of the context, in one induction. -/
theorem substWeaken (h : Γ ⊢[Ax] φ) : ∀ {m : ℕ} (σ : Fin n → T m) {Δ : List (Fm T m)},
    Γ.map (fun ψ => ψ.subst σ) ⊆ Δ → (Δ ⊢[Ax] φ.subst σ) := by
  induction h with intro m σ Δ s
  | hyp h => exact .hyp (s (List.mem_map_of_mem h))
  | ax h ρ => rw [Fm.subst_subst]; exact .ax h _
  | botE φ _ ih => exact .botE _ (ih σ s)
  | andI _ _ ih₁ ih₂ => exact .andI (ih₁ σ s) (ih₂ σ s)
  | andE₁ _ ih => exact .andE₁ (ih σ s)
  | andE₂ _ ih => exact .andE₂ (ih σ s)
  | orI₁ _ ih => exact .orI₁ (ih σ s)
  | orI₂ _ ih => exact .orI₂ (ih σ s)
  | orE _ _ _ ih ih₁ ih₂ =>
    exact .orE (ih σ s) (ih₁ σ (List.cons_subset_cons _ s)) (ih₂ σ (List.cons_subset_cons _ s))
  | impI _ ih => exact .impI (ih σ (List.cons_subset_cons _ s))
  | impE _ _ ih₁ ih₂ => exact .impE (ih₁ σ s) (ih₂ σ s)
  | allI _ ih =>
    exact .allI (ih (up σ) (by rw [Fm.map_shift_subst]; exact List.map_subset _ s))
  | allE t _ ih => rw [Fm.subst_inst]; exact .allE _ (ih σ s)
  | exI t _ ih =>
    have h := ih σ s
    rw [Fm.subst_inst] at h
    exact .exI _ h
  | exE _ _ ih₁ ih₂ =>
    have h := ih₂ (up σ) (Δ := _ :: Δ.map Fm.shift) (by
      rw [List.map_cons, Fm.map_shift_subst]
      exact List.cons_subset_cons _ (List.map_subset _ s))
    rw [Fm.shift_subst_up] at h
    exact .exE (ih₁ σ s) h
  | eqRefl t => exact .eqRefl _
  | eqSubst φ ρ ρ' _ _ ih₁ ih₂ =>
    have h := ih₂ σ s
    rw [Fm.subst_subst] at h ⊢
    exact .eqSubst φ _ _ (fun i => ih₁ i σ s) h

/-- Weakening. -/
theorem weaken (h : Γ ⊢[Ax] φ) {Δ : List (Fm T n)} (s : Γ ⊆ Δ) : Δ ⊢[Ax] φ := by
  simpa using h.substWeaken var (Δ := Δ) (by simpa using s)

/-- Derivability is closed under substitution of terms for free variables. -/
theorem subst (h : Γ ⊢[Ax] φ) {m : ℕ} (σ : Fin n → T m) :
    Γ.map (fun ψ => ψ.subst σ) ⊢[Ax] φ.subst σ :=
  h.substWeaken σ (List.Subset.refl _)

/-- Derivability is closed under weakening by a fresh variable. -/
theorem shift (h : Γ ⊢[Ax] φ) : Γ.map Fm.shift ⊢[Ax] φ.shift :=
  h.subst _

theorem liftCons (s : ∀ ψ ∈ Γ, Δ ⊢[Ax] ψ) (χ : Fm T n) :
    ∀ ψ ∈ χ :: Γ, (χ :: Δ ⊢[Ax] ψ) :=
  List.forall_mem_cons.2 ⟨.hyp List.mem_cons_self, fun ψ hψ => (s ψ hψ).weaken (by simp)⟩

/-- Simultaneous cut: the hypotheses may be replaced by anything deriving them.
Each hypothesis is discharged by an implication and restored by modus ponens. -/
theorem trans (h : Γ ⊢[Ax] φ) {Δ : List (Fm T n)} (s : ∀ ψ ∈ Γ, Δ ⊢[Ax] ψ) : Δ ⊢[Ax] φ := by
  induction Γ generalizing φ with
  | nil => exact h.weaken (List.nil_subset _)
  | cons ψ Γ ih =>
    exact .impE (ih (.impI h) fun χ hχ => s χ (List.mem_cons_of_mem _ hχ))
      (s ψ List.mem_cons_self)

/-! ### Structural conveniences -/

theorem hyp0 : φ :: Γ ⊢[Ax] φ := .hyp List.mem_cons_self

theorem hyp1 : ψ :: φ :: Γ ⊢[Ax] φ := .hyp (List.mem_cons_of_mem _ List.mem_cons_self)

theorem wk (h : Γ ⊢[Ax] φ) : ψ :: Γ ⊢[Ax] φ := h.weaken (List.subset_cons_self _ _)

/-- A closed derivation may be used under any hypotheses. -/
theorem ofNil (h : [] ⊢[Ax] φ) : Γ ⊢[Ax] φ := h.weaken (List.nil_subset _)

theorem impTrans (h₁ : Γ ⊢[Ax] φ ⟶ ψ) (h₂ : Γ ⊢[Ax] ψ ⟶ χ) : Γ ⊢[Ax] φ ⟶ χ :=
  .impI (.impE h₂.wk (.impE h₁.wk hyp0))

/-- An axiom, used as stated. -/
theorem axm (h : Ax n φ) : Γ ⊢[Ax] φ := by
  simpa only [Fm.subst_id] using Prf.ax (Γ := Γ) h var

/-- Universal elimination onto the bound variable itself. -/
theorem allOpen {φ : Fm T (n + 1)} (h : Γ ⊢[Ax] Fm.all φ) : Γ.map Fm.shift ⊢[Ax] φ := by
  have h' := Prf.allE (var 0) h.shift
  rwa [Fm.subst_up_succ_inst] at h'

/-! ### Biimplication -/

theorem iffI (h₁ : Γ ⊢[Ax] φ ⟶ ψ) (h₂ : Γ ⊢[Ax] ψ ⟶ φ) : Γ ⊢[Ax] Fm.iff φ ψ := .andI h₁ h₂

theorem iffMp (h : Γ ⊢[Ax] Fm.iff φ ψ) (h₁ : Γ ⊢[Ax] φ) : Γ ⊢[Ax] ψ := .impE (.andE₁ h) h₁

theorem iffMpr (h : Γ ⊢[Ax] Fm.iff φ ψ) (h₁ : Γ ⊢[Ax] ψ) : Γ ⊢[Ax] φ := .impE (.andE₂ h) h₁

theorem iffRefl (φ : Fm T n) : Γ ⊢[Ax] Fm.iff φ φ := .andI (.impI hyp0) (.impI hyp0)

theorem iffSymm (h : Γ ⊢[Ax] Fm.iff φ ψ) : Γ ⊢[Ax] Fm.iff ψ φ := .andI (.andE₂ h) (.andE₁ h)

theorem iffTrans (h₁ : Γ ⊢[Ax] Fm.iff φ ψ) (h₂ : Γ ⊢[Ax] Fm.iff ψ χ) : Γ ⊢[Ax] Fm.iff φ χ :=
  .andI (impTrans (.andE₁ h₁) (.andE₁ h₂)) (impTrans (.andE₂ h₂) (.andE₂ h₁))

/-! ### Equality -/

/-- Leibniz' rule for one variable. -/
theorem eqSubst1 (φ : Fm T (n + 1)) {s t : T n} (h : Γ ⊢[Ax] s ≐ t)
    (hφ : Γ ⊢[Ax] φ.subst (inst s)) : Γ ⊢[Ax] φ.subst (inst t) :=
  .eqSubst φ (inst s) (inst t) (fun i => Fin.cases h (fun _ => .eqRefl _) i) hφ

theorem eqSymm {s t : T n} (h : Γ ⊢[Ax] s ≐ t) : Γ ⊢[Ax] t ≐ s := by
  simpa using eqSubst1 (Fm.eq (var 0) (Syn.shift s)) h (by simpa using Prf.eqRefl s)

theorem eqTrans {s t u : T n} (h₁ : Γ ⊢[Ax] s ≐ t) (h₂ : Γ ⊢[Ax] t ≐ u) : Γ ⊢[Ax] s ≐ u := by
  simpa using eqSubst1 (Fm.eq (Syn.shift s) (var 0)) h₂ (by simpa using h₁)

/-- Congruence: provably equal substitutions give provably equal instances of a
term. -/
theorem eqCongr {k : ℕ} (t : T k) {σ σ' : Fin k → T n} (h : ∀ i, Γ ⊢[Ax] σ i ≐ σ' i) :
    Γ ⊢[Ax] Syn.subst σ t ≐ Syn.subst σ' t := by
  simpa [Syn.subst_shift] using Prf.eqSubst (Fm.eq (var 0) (Syn.shift t))
    (Fin.cases (Syn.subst σ t) σ) (Fin.cases (Syn.subst σ t) σ')
    (fun i => Fin.cases (.eqRefl _) h i)
    (by simpa [Syn.subst_shift] using Prf.eqRefl (Ax := Ax) (Γ := Γ) (Syn.subst σ t))

/-- Congruence for one variable. -/
theorem eqCongr1 (u : T (n + 1)) {s t : T n} (h : Γ ⊢[Ax] s ≐ t) :
    Γ ⊢[Ax] Syn.subst (inst s) u ≐ Syn.subst (inst t) u :=
  eqCongr u fun i => Fin.cases h (fun _ => .eqRefl _) i

end Prf

end LeanProofs.ConciseIPRA

/-!
# Intuitionistic primitive recursive arithmetic

`iPRA` in its usual first-order presentation.

* `PR k` is the type of primitive recursive function symbols of arity `k`,
  generated by zero, successor, projections, composition and primitive
  recursion.  In `prec f g` the recursion argument comes first:
  `prec f g (0, x⃗) = f x⃗` and
  `prec f g (S y, x⃗) = g (y, prec f g (y, x⃗), x⃗)`.
* `PTm n` is the type of terms built from variables and function symbols.
* `PRAAx` consists of the defining equations of all symbols, `S x = 0 → ⊥`,
  injectivity of successor, and induction for quantifier-free formulas.

The logic is the intuitionistic natural deduction of `ConciseIPRA.Deduction`.
-/

namespace LeanProofs.ConciseIPRA

open Syn
open scoped Fm

/-- Primitive recursive function symbols of a given arity. -/
inductive PR : ℕ → Type
  | zero : PR 0
  | succ : PR 1
  | proj {k : ℕ} (i : Fin k) : PR k
  | comp {m k : ℕ} (f : PR m) (gs : Fin m → PR k) : PR k
  | prec {k : ℕ} (f : PR k) (g : PR (k + 2)) : PR (k + 1)

/-- Terms of primitive recursive arithmetic over `n` free variables. -/
inductive PTm (n : ℕ) : Type
  | var (i : Fin n) : PTm n
  | app {k : ℕ} (f : PR k) (ts : Fin k → PTm n) : PTm n

namespace PTm

variable {n m k : ℕ}

/-- Simultaneous substitution. -/
def sub (σ : Fin n → PTm m) : PTm n → PTm m
  | var i => σ i
  | app f ts => app f (fun i => sub σ (ts i))

theorem sub_var (t : PTm n) : sub var t = t := by
  induction t <;> simp_all [sub]

theorem sub_sub (σ : Fin n → PTm m) (τ : Fin m → PTm k) (t : PTm n) :
    sub τ (sub σ t) = sub (fun i => sub τ (σ i)) t := by
  induction t <;> simp_all [sub]

instance : Syn PTm where
  var := PTm.var
  subst := PTm.sub
  subst_var _ _ := rfl
  subst_id := sub_var
  subst_subst σ τ t := sub_sub σ τ t

/-- The generic variable `Syn.var` is the normal form for variables. -/
@[simp] theorem var_eq (i : Fin n) : (var i : PTm n) = Syn.var i := rfl

@[simp] theorem subst_app (σ : Fin n → PTm m) (f : PR k) (ts : Fin k → PTm n) :
    Syn.subst σ (app f ts) = app f (fun i => Syn.subst σ (ts i)) := rfl

/-- The numeral `0`. -/
def zero : PTm n := app .zero Fin.elim0

/-- The successor of a term. -/
def succ (t : PTm n) : PTm n := app .succ (fun _ => t)

@[simp] theorem subst_zero (σ : Fin n → PTm m) : Syn.subst σ (zero : PTm n) = zero :=
  congrArg (app PR.zero) (funext fun i => i.elim0)

@[simp] theorem subst_succ (σ : Fin n → PTm m) (t : PTm n) :
    Syn.subst σ (succ t) = succ (Syn.subst σ t) := rfl

@[simp] theorem shift_zero : Syn.shift (zero : PTm n) = zero := subst_zero _

@[simp] theorem shift_succ (t : PTm n) : Syn.shift (succ t) = succ (Syn.shift t) := rfl

end PTm

open PTm (app zero succ)

/-- The axioms of `iPRA`. -/
inductive PRAAx : Theory PTm
  | proj {k : ℕ} (i : Fin k) : PRAAx k (app (.proj i) var ≐ var i)
  | comp {m k : ℕ} (f : PR m) (gs : Fin m → PR k) :
      PRAAx k (app (.comp f gs) var ≐ app f (fun j => app (gs j) var))
  | precZero {k : ℕ} (f : PR k) (g : PR (k + 2)) :
      PRAAx k (app (.prec f g) (inst zero) ≐ app f var)
  | precSucc {k : ℕ} (f : PR k) (g : PR (k + 2)) :
      PRAAx (k + 1) (app (.prec f g) (repl (succ (var 0)))
        ≐ app g (Fin.cases (var 0) (repl (app (.prec f g) var))))
  | succNeZero : PRAAx 1 ((succ (var 0) ≐ zero) ⟶ Fm.bot)
  | succInj : PRAAx 2 ((succ (var 0) ≐ succ (var 1)) ⟶ (var 0 ≐ var 1))
  | ind {n : ℕ} (φ : Fm PTm (n + 1)) (h : φ.QF) :
      PRAAx n (φ.subst (inst zero) ⟶
        Fm.all (φ ⟶ φ.subst (repl (succ (var 0)))) ⟶ Fm.all φ)

namespace PRA

variable {n k m : ℕ} {Γ : List (Fm PTm n)}

/-- Projection, at arbitrary arguments. -/
theorem proj (i : Fin k) (ts : Fin k → PTm n) : Γ ⊢[PRAAx] app (.proj i) ts ≐ ts i := by
  simpa using Prf.ax (Γ := Γ) (PRAAx.proj i) ts

/-- Composition, at arbitrary arguments. -/
theorem comp (f : PR m) (gs : Fin m → PR k) (ts : Fin k → PTm n) :
    Γ ⊢[PRAAx] app (.comp f gs) ts ≐ app f (fun j => app (gs j) ts) := by
  simpa using Prf.ax (Γ := Γ) (PRAAx.comp f gs) ts

/-- Primitive recursion at zero, at arbitrary parameters. -/
theorem precZero (f : PR k) (g : PR (k + 2)) (xs : Fin k → PTm n) :
    Γ ⊢[PRAAx] app (.prec f g) (Fin.cases zero xs) ≐ app f xs := by
  have h := Prf.ax (Γ := Γ) (PRAAx.precZero f g) xs
  have e : (fun i => Syn.subst xs (inst (zero : PTm k) i)) = Fin.cases zero xs := by
    refine funext (Fin.cases ?_ fun j => ?_) <;> simp
  simpa [e] using h

/-- Primitive recursion at a successor, at arbitrary arguments. -/
theorem precSucc (f : PR k) (g : PR (k + 2)) (y : PTm n) (xs : Fin k → PTm n) :
    Γ ⊢[PRAAx] app (.prec f g) (Fin.cases (succ y) xs)
      ≐ app g (Fin.cases y (Fin.cases (app (.prec f g) (Fin.cases y xs)) xs)) := by
  have h := Prf.ax (Γ := Γ) (PRAAx.precSucc f g) (Fin.cases y xs)
  have e₁ : (fun i => Syn.subst (Fin.cases y xs : Fin (k + 1) → PTm n)
      (repl (succ (var 0)) i)) = Fin.cases (succ y) xs := by
    refine funext (Fin.cases ?_ fun j => ?_) <;> simp
  have e₂ : (fun i => Syn.subst (Fin.cases y xs : Fin (k + 1) → PTm n)
      ((Fin.cases (var 0) (repl (app (.prec f g) var)) : Fin (k + 2) → PTm (k + 1)) i))
      = Fin.cases y (Fin.cases (app (.prec f g) (Fin.cases y xs)) xs) := by
    refine funext (Fin.cases ?_ fun j => ?_)
    · simp
    · refine Fin.cases ?_ (fun l => ?_) j <;> simp
  simpa [e₁, e₂] using h

theorem succNeZero (t : PTm n) : Γ ⊢[PRAAx] (succ t ≐ zero) ⟶ Fm.bot := by
  simpa using Prf.ax (Γ := Γ) PRAAx.succNeZero (fun _ => t)

/-- Induction for a quantifier-free formula. -/
theorem qfInd (φ : Fm PTm (n + 1)) (hφ : φ.QF) (h0 : Γ ⊢[PRAAx] φ.subst (inst zero))
    (hS : φ :: Γ.map Fm.shift ⊢[PRAAx] φ.subst (repl (succ (var 0)))) :
    Γ ⊢[PRAAx] Fm.all φ :=
  .impE (.impE (.axm (.ind φ hφ)) h0) (.allI (.impI hS))

end PRA

end LeanProofs.ConciseIPRA
abbrev vecEntry {α : Type u} {n : Nat} (a : α) (s : Fin n → α) : Fin (n+1) → α := Fin.cases a s

/-!
# Basic arithmetic symbols of iPRA and their defining equations

This file fixes primitive recursive symbols for addition, multiplication,
predecessor and truncated subtraction, writes the corresponding term
operations as `+`, `*`, `pred` and `monus` on `PTm n`, and derives their
defining equations in `Prf PRAAx` at arbitrary argument terms.

It also packages two structural tools used throughout:

* `ind`, quantifier-free induction on variable `0` for an open formula, with
  the other free variables as parameters;
* `inst`, instantiation of the free variables of a closed derivation by
  arbitrary terms under arbitrary hypotheses.

Everything here is a derivation in the embedded calculus `Prf PRAAx` of
`ConciseIPRA`; no axiom beyond `PRAAx` is used.
-/

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm

/-! ## Symbols -/

namespace Sym

/-- The constant `0` of arity `k`. -/
def zeroK (k : ℕ) : PR k := .comp .zero Fin.elim0

/-- Addition, by recursion on the first argument: `0 + x = x`, `S y + x = S (y + x)`. -/
def add : PR 2 := .prec (.proj 0) (.comp .succ (fun _ => .proj 1))

/-- Multiplication, by recursion on the first argument:
`0 * x = 0`, `S y * x = y * x + x`. -/
def mul : PR 2 := .prec (zeroK 1) (.comp add (vecEntry (.proj 1) (vecEntry (.proj 2) Fin.elim0)))

/-- Predecessor: `pred 0 = 0`, `pred (S y) = y`. -/
def pred : PR 1 := .prec .zero (.proj 0)

/-- Truncated subtraction with the subtrahend first:
`rsub 0 x = x`, `rsub (S y) x = pred (rsub y x)`. -/
def rsub : PR 2 := .prec (.proj 0) (.comp pred (vecEntry (.proj 1) Fin.elim0))

end Sym

/-! ## Term operations -/

namespace PTm

variable {n m : ℕ}

instance : Add (PTm n) := ⟨fun a b => .app Sym.add (vecEntry (a) (vecEntry (b) Fin.elim0))⟩
instance : Mul (PTm n) := ⟨fun a b => .app Sym.mul (vecEntry (a) (vecEntry (b) Fin.elim0))⟩

/-- Predecessor of a term. -/
def pred (a : PTm n) : PTm n := .app Sym.pred (vecEntry (a) Fin.elim0)

/-- Truncated subtraction `a ∸ b`. -/
def monus (a b : PTm n) : PTm n := .app Sym.rsub (vecEntry (b) (vecEntry (a) Fin.elim0))

/-- The numeral `k`. -/
def num : ℕ → PTm n
  | 0 => ConciseIPRA.PTm.zero
  | k + 1 => ConciseIPRA.PTm.succ (num k)

theorem add_def (a b : PTm n) : a + b = .app Sym.add (vecEntry (a) (vecEntry (b) Fin.elim0)) := rfl
theorem mul_def (a b : PTm n) : a * b = .app Sym.mul (vecEntry (a) (vecEntry (b) Fin.elim0)) := rfl

@[simp] theorem subst_add (σ : Fin n → PTm m) (a b : PTm n) :
    Syn.subst σ (a + b) = Syn.subst σ a + Syn.subst σ b := by
  show ConciseIPRA.PTm.app _ _ = ConciseIPRA.PTm.app _ _
  congr 1; funext i; have Hz : i = 0 ∨ i = 1 := (by omega); rcases Hz with Hz|Hz <;> subst i <;> rfl

@[simp] theorem subst_mul (σ : Fin n → PTm m) (a b : PTm n) :
    Syn.subst σ (a * b) = Syn.subst σ a * Syn.subst σ b := by
  show ConciseIPRA.PTm.app _ _ = ConciseIPRA.PTm.app _ _
  congr 1; funext i; have Hz : i = 0 ∨ i = 1 := (by omega); rcases Hz with Hz|Hz <;> subst i <;> rfl

@[simp] theorem subst_pred (σ : Fin n → PTm m) (a : PTm n) :
    Syn.subst σ (pred a) = pred (Syn.subst σ a) := by
  show ConciseIPRA.PTm.app _ _ = ConciseIPRA.PTm.app _ _
  congr 1; funext i; have Hz : i = 0 := (by omega); subst i; rfl

@[simp] theorem subst_monus (σ : Fin n → PTm m) (a b : PTm n) :
    Syn.subst σ (monus a b) = monus (Syn.subst σ a) (Syn.subst σ b) := by
  show ConciseIPRA.PTm.app _ _ = ConciseIPRA.PTm.app _ _
  congr 1; funext i; have Hz : i = 0 ∨ i = 1 := (by omega); rcases Hz with Hz|Hz <;> subst i <;> rfl

@[simp] theorem subst_num (σ : Fin n → PTm m) (k : ℕ) :
    Syn.subst σ (num k : PTm n) = num k := by
  induction k with
  | zero => exact ConciseIPRA.PTm.subst_zero σ
  | succ k ih => simp [num, ih]

end PTm

open ConciseIPRA.PTm (app zero succ)
open PTm (pred monus num)

/-! ## Substitutions at numeral indices

`Syn.repl_succ` and `Syn.inst_succ` are stated for `Fin.succ i`; `simp` writes small
indices as numerals, so the instances at numerals are recorded here. -/

section Numerals

variable {n : ℕ}

@[simp] theorem repl_one (s : PTm (n + 2)) : repl s 1 = (var 1 : PTm (n + 2)) := repl_succ s 0
@[simp] theorem repl_two (s : PTm (n + 3)) : repl s 2 = (var 2 : PTm (n + 3)) := repl_succ s 1
@[simp] theorem repl_three (s : PTm (n + 4)) : repl s 3 = (var 3 : PTm (n + 4)) :=
  repl_succ s 2
@[simp] theorem repl_four (s : PTm (n + 5)) : repl s 4 = (var 4 : PTm (n + 5)) :=
  repl_succ s 3
@[simp] theorem inst_two (t : PTm (n + 2)) : Syn.inst t 2 = (var 1 : PTm (n + 2)) :=
  inst_succ t 1
@[simp] theorem inst_three (t : PTm (n + 3)) : Syn.inst t 3 = (var 2 : PTm (n + 3)) :=
  inst_succ t 2
@[simp] theorem inst_four (t : PTm (n + 4)) : Syn.inst t 4 = (var 3 : PTm (n + 4)) :=
  inst_succ t 3

@[simp] theorem finCases_two {α : Sort _} (a : α) (f : Fin (n + 2) → α) :
    (Fin.cases a f : Fin (n + 3) → α) 2 = f 1 := rfl
@[simp] theorem finCases_three {α : Sort _} (a : α) (f : Fin (n + 3) → α) :
    (Fin.cases a f : Fin (n + 4) → α) 3 = f 2 := rfl
@[simp] theorem finCases_four {α : Sort _} (a : α) (f : Fin (n + 4) → α) :
    (Fin.cases a f : Fin (n + 5) → α) 4 = f 3 := rfl
@[simp] theorem finCases_five {α : Sort _} (a : α) (f : Fin (n + 5) → α) :
    (Fin.cases a f : Fin (n + 6) → α) 5 = f 4 := rfl

@[simp] theorem fin_succ_two : (Fin.succ (2 : Fin (n + 3)) : Fin (n + 4)) = 3 := rfl
@[simp] theorem fin_succ_three : (Fin.succ (3 : Fin (n + 4)) : Fin (n + 5)) = 4 := rfl

end Numerals

/-! ## Structural tools -/

section Tools

variable {n k : ℕ} {Γ : List (Fm PTm n)}

/-- A closed derivation over `k` free variables, instantiated by arbitrary terms
under arbitrary hypotheses. -/
theorem inst {φ : Fm PTm k} (h : ([] : List (Fm PTm k)) ⊢[PRAAx] φ) (σ : Fin k → PTm n) :
    Γ ⊢[PRAAx] φ.subst σ := by
  have h' := h.subst σ
  simp only [List.map_nil] at h'
  exact h'.ofNil

/-- Quantifier-free induction on variable `0` of an open formula, the other free
variables being parameters. -/
theorem ind (φ : Fm PTm (k + 1)) (hφ : φ.QF)
    (h0 : ([] : List (Fm PTm k)) ⊢[PRAAx] φ.subst (Syn.inst zero))
    (hS : [φ] ⊢[PRAAx] φ.subst (repl (succ (var 0)))) :
    ([] : List (Fm PTm (k + 1))) ⊢[PRAAx] φ := by
  have h := PRA.qfInd φ hφ h0 (by simpa using hS)
  simpa using h.allOpen

/-- The third hypothesis. -/
theorem hyp2 {φ ψ χ : Fm PTm n} : (χ :: ψ :: φ :: Γ) ⊢[PRAAx] φ := .hyp (by simp)

/-- Congruence of a function symbol. -/
theorem congrApp {j : ℕ} (f : PR j) {ts us : Fin j → PTm n}
    (h : ∀ i, Γ ⊢[PRAAx] ts i ≐ us i) : Γ ⊢[PRAAx] app f ts ≐ app f us := by
  simpa using Prf.eqCongr (app f var) h

theorem congrSucc {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] succ a ≐ succ b :=
  congrApp .succ fun _ => h

theorem congrAdd {a b c d : PTm n} (h₁ : Γ ⊢[PRAAx] a ≐ b) (h₂ : Γ ⊢[PRAAx] c ≐ d) :
    Γ ⊢[PRAAx] a + c ≐ b + d :=
  congrApp Sym.add fun i => by have Hz : i = 0 ∨ i = 1 := (by omega); rcases Hz with Hz|Hz <;> subst i <;> assumption

theorem congrMul {a b c d : PTm n} (h₁ : Γ ⊢[PRAAx] a ≐ b) (h₂ : Γ ⊢[PRAAx] c ≐ d) :
    Γ ⊢[PRAAx] a * c ≐ b * d :=
  congrApp Sym.mul fun i => by have Hz : i = 0 ∨ i = 1 := (by omega); rcases Hz with Hz|Hz <;> subst i <;> assumption

theorem congrPred {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] pred a ≐ pred b :=
  congrApp Sym.pred fun i => by have Hz : i = 0 := (by omega); subst i; exact h

theorem congrMonus {a b c d : PTm n} (h₁ : Γ ⊢[PRAAx] a ≐ b) (h₂ : Γ ⊢[PRAAx] c ≐ d) :
    Γ ⊢[PRAAx] monus a c ≐ monus b d :=
  congrApp Sym.rsub fun i => by have Hz : i = 0 ∨ i = 1 := (by omega); rcases Hz with Hz|Hz <;> subst i <;> assumption

end Tools

/-! ## Defining equations -/

section Equations

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem zeroK_eq {k : ℕ} (ts : Fin k → PTm n) : Γ ⊢[PRAAx] app (Sym.zeroK k) ts ≐ zero := by
  have h := PRA.comp (Γ := Γ) PR.zero Fin.elim0 ts
  have e : (fun j : Fin 0 => app ((Fin.elim0 j : PR k)) ts) = Fin.elim0 :=
    funext fun j => j.elim0
  rw [e] at h
  exact h

theorem zero_add (b : PTm n) : Γ ⊢[PRAAx] zero + b ≐ b :=
  .eqTrans (PRA.precZero (Γ := Γ) (.proj 0) _ (vecEntry (b) Fin.elim0)) (PRA.proj (Γ := Γ) 0 (vecEntry (b) Fin.elim0))

theorem succ_add (a b : PTm n) : Γ ⊢[PRAAx] succ a + b ≐ succ (a + b) := by
  refine .eqTrans (PRA.precSucc (Γ := Γ) (.proj 0) _ a (vecEntry (b) Fin.elim0)) ?_
  refine .eqTrans (PRA.comp _ _ _) ?_
  exact congrSucc (PRA.proj _ _)

theorem zero_mul (b : PTm n) : Γ ⊢[PRAAx] zero * b ≐ zero :=
  .eqTrans (PRA.precZero (Γ := Γ) (Sym.zeroK 1) _ (vecEntry (b) Fin.elim0)) (zeroK_eq _)

theorem succ_mul (a b : PTm n) : Γ ⊢[PRAAx] succ a * b ≐ a * b + b := by
  refine .eqTrans (PRA.precSucc (Γ := Γ) (Sym.zeroK 1) _ a (vecEntry (b) Fin.elim0)) ?_
  refine .eqTrans (PRA.comp _ _ _) ?_
  exact congrApp Sym.add fun i => by
    have Hz : i = 0 ∨ i = 1 := (by omega); rcases Hz with Hz|Hz <;> subst i
    · exact PRA.proj _ _
    · exact PRA.proj _ _

theorem pred_zero : Γ ⊢[PRAAx] pred (zero : PTm n) ≐ zero :=
  PRA.precZero .zero (.proj 0) Fin.elim0

theorem pred_succ (a : PTm n) : Γ ⊢[PRAAx] pred (succ a) ≐ a :=
  (PRA.precSucc .zero (.proj 0) a Fin.elim0).eqTrans (PRA.proj _ _)

theorem monus_zero (a : PTm n) : Γ ⊢[PRAAx] monus a zero ≐ a :=
  .eqTrans (PRA.precZero (Γ := Γ) (.proj 0) _ (vecEntry (a) Fin.elim0)) (PRA.proj (Γ := Γ) 0 (vecEntry (a) Fin.elim0))

theorem monus_succ (a b : PTm n) : Γ ⊢[PRAAx] monus a (succ b) ≐ pred (monus a b) := by
  refine .eqTrans (PRA.precSucc (Γ := Γ) (.proj 0) _ b (vecEntry (a) Fin.elim0)) ?_
  refine .eqTrans (PRA.comp _ _ _) ?_
  exact congrApp Sym.pred fun i => by have Hz : i = 0 := (by omega); subst i; exact PRA.proj _ _

end Equations

end LeanProofs.IPRA

set_option linter.unusedSimpArgs false

/-!
# The commutative semiring laws in iPRA

Each law is first derived as an open theorem of `Prf PRAAx` over its own free
variables, by quantifier-free induction on variable `0` (`ind`), and then
instantiated at arbitrary terms under arbitrary hypotheses (`inst`).

The laws derived are those of a commutative semiring for `+`, `*`, `0` and
`1 = S 0`, together with additive cancellation and the injectivity and
non-vanishing of the successor, all at arbitrary terms.
-/

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open ConciseIPRA.PTm (app zero succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Successor axioms at arbitrary terms -/

theorem succ_inj {a b : PTm n} (h : Γ ⊢[PRAAx] succ a ≐ succ b) : Γ ⊢[PRAAx] a ≐ b := by
  have ax := Prf.ax (Γ := Γ) PRAAx.succInj (vecEntry (a) (vecEntry (b) Fin.elim0))
  simp only [Fm.subst_imp, Fm.subst_eq, ConciseIPRA.PTm.subst_succ, Syn.subst_var] at ax
  exact .impE ax h

theorem succ_ne_zero {a : PTm n} (h : Γ ⊢[PRAAx] succ a ≐ zero) : Γ ⊢[PRAAx] Fm.bot :=
  .impE (PRA.succNeZero a) h

/-! ## Addition -/

private theorem add_zero₀ : ([] : List (Fm PTm 1)) ⊢[PRAAx] var 0 + zero ≐ var 0 := by
  refine ind _ trivial ?_ ?_
  · simpa using zero_add (Γ := []) zero
  · simpa using (succ_add (Γ := [_]) (var 0) zero).eqTrans (congrSucc Prf.hyp0)

theorem add_zero (a : PTm n) : Γ ⊢[PRAAx] a + zero ≐ a := by
  simpa using inst (Γ := Γ) add_zero₀ (vecEntry (a) Fin.elim0)

private theorem add_succ₀ :
    ([] : List (Fm PTm 2)) ⊢[PRAAx] var 0 + succ (var 1) ≐ succ (var 0 + var 1) := by
  refine ind _ trivial ?_ ?_
  · simpa using (zero_add (Γ := []) (succ (var 0))).eqTrans
      (congrSucc (zero_add (var 0))).eqSymm
  · simp only [Fm.subst_eq, PTm.subst_add, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Syn.repl_zero, Syn.repl_succ]
    refine (succ_add _ _).eqTrans ?_
    refine (congrSucc (by simpa using Prf.hyp0)).eqTrans ?_
    exact (congrSucc (succ_add _ _)).eqSymm

theorem add_succ (a b : PTm n) : Γ ⊢[PRAAx] a + succ b ≐ succ (a + b) := by
  simpa using inst (Γ := Γ) add_succ₀ (vecEntry (a) (vecEntry (b) Fin.elim0))

private theorem add_comm₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] var 0 + var 1 ≐ var 1 + var 0 := by
  refine ind _ trivial ?_ ?_
  · simpa using (zero_add (Γ := []) (var 0)).eqTrans (add_zero (var 0)).eqSymm
  · simp only [Fm.subst_eq, PTm.subst_add, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Syn.repl_zero, Syn.repl_succ]
    refine (succ_add _ _).eqTrans ?_
    refine (congrSucc (by simpa using Prf.hyp0)).eqTrans ?_
    exact (add_succ _ _).eqSymm

theorem add_comm (a b : PTm n) : Γ ⊢[PRAAx] a + b ≐ b + a := by
  simpa using inst (Γ := Γ) add_comm₀ (vecEntry (a) (vecEntry (b) Fin.elim0))

private theorem add_assoc₀ :
    ([] : List (Fm PTm 3)) ⊢[PRAAx] var 0 + var 1 + var 2 ≐ var 0 + (var 1 + var 2) := by
  refine ind _ trivial ?_ ?_
  · simp only [Fm.subst_eq, PTm.subst_add, Syn.subst_var, Syn.inst_zero, Syn.inst_succ]
    exact (congrAdd (zero_add _) (.eqRefl _)).eqTrans (zero_add _).eqSymm
  · simp only [Fm.subst_eq, PTm.subst_add, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Syn.repl_zero, Syn.repl_succ]
    refine (congrAdd (succ_add _ _) (.eqRefl _)).eqTrans ?_
    refine (succ_add _ _).eqTrans ?_
    refine (congrSucc (by simpa using Prf.hyp0)).eqTrans ?_
    exact (succ_add _ _).eqSymm

theorem add_assoc (a b c : PTm n) : Γ ⊢[PRAAx] a + b + c ≐ a + (b + c) := by
  simpa using inst (Γ := Γ) add_assoc₀ (vecEntry (a) (vecEntry (b) (vecEntry (c) Fin.elim0)))

theorem add_right_comm (a b c : PTm n) : Γ ⊢[PRAAx] a + b + c ≐ a + c + b :=
  (add_assoc a b c).eqTrans <| (congrAdd (.eqRefl a) (add_comm b c)).eqTrans
    (add_assoc a c b).eqSymm

/-! ## Multiplication -/

private theorem mul_zero₀ : ([] : List (Fm PTm 1)) ⊢[PRAAx] var 0 * zero ≐ zero := by
  refine ind _ trivial ?_ ?_
  · simpa using zero_mul (Γ := []) zero
  · simp only [Fm.subst_eq, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Syn.repl_zero, ConciseIPRA.PTm.subst_zero]
    exact (succ_mul _ _).eqTrans <| (add_zero _).eqTrans Prf.hyp0

theorem mul_zero (a : PTm n) : Γ ⊢[PRAAx] a * zero ≐ zero := by
  simpa using inst (Γ := Γ) mul_zero₀ (vecEntry (a) Fin.elim0)

/-- A product is zero when its left factor is zero. -/
theorem mul_eq_zero_of_left {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ zero) : Γ ⊢[PRAAx] a * b ≐ zero :=
  (congrMul h (.eqRefl b)).eqTrans (zero_mul b)

/-- A product is zero when its right factor is zero. -/
theorem mul_eq_zero_of_right {a b : PTm n} (h : Γ ⊢[PRAAx] b ≐ zero) : Γ ⊢[PRAAx] a * b ≐ zero :=
  (congrMul (.eqRefl a) h).eqTrans (mul_zero a)

/-- A sum is its left summand when the right one is zero. -/
theorem add_eq_of_right_zero {a b : PTm n} (h : Γ ⊢[PRAAx] b ≐ zero) : Γ ⊢[PRAAx] a + b ≐ a :=
  (congrAdd (.eqRefl a) h).eqTrans (add_zero a)

/-- A sum is its right summand when the left one is zero. -/
theorem add_eq_of_left_zero {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ zero) : Γ ⊢[PRAAx] a + b ≐ b :=
  (congrAdd h (.eqRefl b)).eqTrans (zero_add b)

private theorem mul_succ₀ :
    ([] : List (Fm PTm 2)) ⊢[PRAAx] var 0 * succ (var 1) ≐ var 0 * var 1 + var 0 := by
  refine ind _ trivial ?_ ?_
  · simp only [Fm.subst_eq, PTm.subst_mul, PTm.subst_add, ConciseIPRA.PTm.subst_succ,
      Syn.subst_var, Syn.inst_zero, Syn.inst_succ]
    exact (zero_mul _).eqTrans <| ((add_zero _).eqTrans (zero_mul _)).eqSymm
  · simp only [Fm.subst_eq, PTm.subst_mul, PTm.subst_add, ConciseIPRA.PTm.subst_succ,
      Syn.subst_var, Syn.repl_zero, Syn.repl_succ]
    -- S v0 * S v1 = v0 * S v1 + S v1 = (v0 v1 + v0) + S v1 = S ((v0 v1 + v0) + v1)
    refine (succ_mul _ _).eqTrans ?_
    refine (congrAdd (by simpa using Prf.hyp0) (.eqRefl _)).eqTrans ?_
    refine (add_succ _ _).eqTrans ?_
    refine (congrSucc (add_right_comm _ _ _)).eqTrans ?_
    refine (add_succ _ _).eqSymm.eqTrans ?_
    exact congrAdd (succ_mul _ _).eqSymm (.eqRefl _)

theorem mul_succ (a b : PTm n) : Γ ⊢[PRAAx] a * succ b ≐ a * b + a := by
  simpa using inst (Γ := Γ) mul_succ₀ (vecEntry (a) (vecEntry (b) Fin.elim0))

private theorem mul_comm₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] var 0 * var 1 ≐ var 1 * var 0 := by
  refine ind _ trivial ?_ ?_
  · simpa using (zero_mul (Γ := []) (var 0)).eqTrans (mul_zero (var 0)).eqSymm
  · simp only [Fm.subst_eq, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Syn.repl_zero, Syn.repl_succ]
    refine (succ_mul _ _).eqTrans ?_
    refine (congrAdd (by simpa using Prf.hyp0) (.eqRefl _)).eqTrans ?_
    exact (mul_succ _ _).eqSymm

theorem mul_comm (a b : PTm n) : Γ ⊢[PRAAx] a * b ≐ b * a := by
  simpa using inst (Γ := Γ) mul_comm₀ (vecEntry (a) (vecEntry (b) Fin.elim0))

private theorem add_mul₀ :
    ([] : List (Fm PTm 3)) ⊢[PRAAx] (var 0 + var 1) * var 2 ≐ var 0 * var 2 + var 1 * var 2 := by
  refine ind _ trivial ?_ ?_
  · simp only [Fm.subst_eq, PTm.subst_mul, PTm.subst_add, Syn.subst_var, Syn.inst_zero,
      Syn.inst_succ]
    refine (congrMul (zero_add _) (.eqRefl _)).eqTrans ?_
    exact ((congrAdd (zero_mul _) (.eqRefl _)).eqTrans (zero_add _)).eqSymm
  · simp only [Fm.subst_eq, PTm.subst_mul, PTm.subst_add, ConciseIPRA.PTm.subst_succ,
      Syn.subst_var, Syn.repl_zero, Syn.repl_succ]
    refine (congrMul (succ_add _ _) (.eqRefl _)).eqTrans ?_
    refine (succ_mul _ _).eqTrans ?_
    refine (congrAdd (by simpa using Prf.hyp0) (.eqRefl _)).eqTrans ?_
    refine (add_right_comm _ _ _).eqTrans ?_
    exact congrAdd (succ_mul _ _).eqSymm (.eqRefl _)

theorem add_mul (a b c : PTm n) : Γ ⊢[PRAAx] (a + b) * c ≐ a * c + b * c := by
  simpa using inst (Γ := Γ) add_mul₀ (vecEntry (a) (vecEntry (b) (vecEntry (c) Fin.elim0)))

theorem mul_add (a b c : PTm n) : Γ ⊢[PRAAx] a * (b + c) ≐ a * b + a * c :=
  (mul_comm _ _).eqTrans <| (add_mul _ _ _).eqTrans (congrAdd (mul_comm _ _) (mul_comm _ _))

private theorem mul_assoc₀ :
    ([] : List (Fm PTm 3)) ⊢[PRAAx] var 0 * var 1 * var 2 ≐ var 0 * (var 1 * var 2) := by
  refine ind _ trivial ?_ ?_
  · simp only [Fm.subst_eq, PTm.subst_mul, Syn.subst_var, Syn.inst_zero, Syn.inst_succ]
    exact (congrMul (zero_mul _) (.eqRefl _)).eqTrans <| (zero_mul _).eqTrans (zero_mul _).eqSymm
  · simp only [Fm.subst_eq, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Syn.repl_zero, Syn.repl_succ]
    refine (congrMul (succ_mul _ _) (.eqRefl _)).eqTrans ?_
    refine (add_mul _ _ _).eqTrans ?_
    refine (congrAdd (by simpa using Prf.hyp0) (.eqRefl _)).eqTrans ?_
    exact (succ_mul _ _).eqSymm

theorem mul_assoc (a b c : PTm n) : Γ ⊢[PRAAx] a * b * c ≐ a * (b * c) := by
  simpa using inst (Γ := Γ) mul_assoc₀ (vecEntry (a) (vecEntry (b) (vecEntry (c) Fin.elim0)))

theorem one_mul (a : PTm n) : Γ ⊢[PRAAx] succ zero * a ≐ a :=
  (succ_mul _ _).eqTrans <| (congrAdd (zero_mul _) (.eqRefl _)).eqTrans (zero_add _)

/-- A product is its right factor when the left one is one. -/
theorem mul_eq_of_left_one {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ zero) : Γ ⊢[PRAAx] a * b ≐ b :=
  (congrMul h (.eqRefl b)).eqTrans (one_mul b)

theorem succ_eq_add_one (a : PTm n) : Γ ⊢[PRAAx] succ a ≐ a + succ zero :=
  (congrSucc (add_zero a)).eqSymm.eqTrans (add_succ _ _).eqSymm

/-! ## Additive cancellation -/

private theorem add_left_cancel₀ : ([] : List (Fm PTm 3)) ⊢[PRAAx]
    (var 0 + var 1 ≐ var 0 + var 2) ⟶ (var 1 ≐ var 2) := by
  refine ind _ ⟨trivial, trivial⟩ ?_ ?_
  · simp only [Fm.subst_imp, Fm.subst_eq, PTm.subst_add, Syn.subst_var, Syn.inst_zero,
      Syn.inst_succ]
    exact .impI <| (zero_add _).eqSymm.eqTrans <| Prf.hyp0.eqTrans (zero_add _)
  · simp only [Fm.subst_imp, Fm.subst_eq, PTm.subst_add, ConciseIPRA.PTm.subst_succ,
      Syn.subst_var, Syn.repl_zero, Syn.repl_succ]
    refine .impI (.impE (by simpa using Prf.hyp1) (succ_inj ?_))
    exact (succ_add _ _).eqSymm.eqTrans <| Prf.hyp0.eqTrans (succ_add _ _)

theorem add_left_cancel {a b c : PTm n} (h : Γ ⊢[PRAAx] a + b ≐ a + c) : Γ ⊢[PRAAx] b ≐ c := by
  have ax := inst (Γ := Γ) add_left_cancel₀ (vecEntry (a) (vecEntry (b) (vecEntry (c) Fin.elim0)))
  simp at ax
  exact .impE ax h

theorem add_right_cancel {a b c : PTm n} (h : Γ ⊢[PRAAx] a + c ≐ b + c) : Γ ⊢[PRAAx] a ≐ b :=
  add_left_cancel ((add_comm _ _).eqTrans (h.eqTrans (add_comm _ _)))

end LeanProofs.IPRA

/-!
# Truncated subtraction in iPRA

The laws of `a ∸ b` (`PTm.monus`), each derived by quantifier-free induction:

* `zero_or_succ`: `a = 0 ∨ a = S (pred a)`;
* `zero_monus`: `0 ∸ b = 0`; `succ_monus_succ`: `S a ∸ S b = a ∸ b`; `monus_self`: `a ∸ a = 0`;
* `add_monus`: `(a + b) ∸ b = a`; `monus_add`: `a ∸ (a + c) = 0`;
* the key pair, proved by one joint induction:
  `monus_max`: `(a ∸ b) + b = (b ∸ a) + a` and `monus_mul`: `(a ∸ b)(b ∸ a) = 0`.

They are the base of the order relation `a ≤ b :⇔ a ∸ b = 0` in `Core.Order`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open ConciseIPRA.PTm (app zero succ)
open PTm (pred monus)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Substitution normal forms for formulas of `+`, `*`, `S`, `pred` and `∸`. -/
macro "ipra_subst'" : tactic =>
  `(tactic| simp only [Fm.subst_eq, Fm.subst_imp, Fm.subst_and, Fm.subst_or, Fm.subst_bot,
      PTm.subst_add, PTm.subst_mul, PTm.subst_pred, PTm.subst_monus, Syn.subst_var,
      Syn.inst_zero, Syn.inst_succ, Syn.repl_zero, Syn.repl_succ, ConciseIPRA.PTm.subst_zero,
      ConciseIPRA.PTm.subst_succ, inst_two, repl_one, repl_two])

/-! ## Zero or successor -/

private abbrev zosF : Fm PTm 1 := (var 0 ≐ zero) ⋎ (var 0 ≐ succ (pred (var 0)))

private theorem zero_or_succ₀ : ([] : List (Fm PTm 1)) ⊢[PRAAx] zosF := by
  refine ind _ ⟨trivial, trivial⟩ ?_ ?_
  · ipra_subst'; exact .orI₁ (.eqRefl _)
  · ipra_subst'; exact .orI₂ (congrSucc (pred_succ _).eqSymm)

theorem zero_or_succ (a : PTm n) : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ succ (pred a)) := by
  simpa using inst (Γ := Γ) zero_or_succ₀ (vecEntry (a) Fin.elim0)

/-- A successor is not zero, as an elimination rule. -/
theorem succ_ne_zero' {a : PTm n} (φ : Fm PTm n) (h : Γ ⊢[PRAAx] succ a ≐ zero) : Γ ⊢[PRAAx] φ :=
  .botE φ (succ_ne_zero h)

/-! ## Basic laws -/

private abbrev zmF : Fm PTm 1 := monus zero (var 0) ≐ zero

private theorem zero_monus₀ : ([] : List (Fm PTm 1)) ⊢[PRAAx] zmF := by
  refine ind _ trivial ?_ ?_
  · ipra_subst'; exact monus_zero _
  · ipra_subst'
    exact (monus_succ _ _).eqTrans ((congrPred Prf.hyp0).eqTrans pred_zero)

theorem zero_monus (b : PTm n) : Γ ⊢[PRAAx] monus zero b ≐ zero := by
  simpa using inst (Γ := Γ) zero_monus₀ (vecEntry (b) Fin.elim0)

/-- Variables: `0 = b` (induction), `1 = a`. -/
private abbrev smsF : Fm PTm 2 := monus (succ (var 1)) (succ (var 0)) ≐ monus (var 1) (var 0)

private theorem succ_monus_succ₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] smsF := by
  refine ind _ trivial ?_ ?_
  · ipra_subst'
    exact (monus_succ _ _).eqTrans <| (congrPred (monus_zero _)).eqTrans <|
      (pred_succ _).eqTrans (monus_zero _).eqSymm
  · ipra_subst'
    exact (monus_succ _ _).eqTrans <| (congrPred Prf.hyp0).eqTrans (monus_succ _ _).eqSymm

theorem succ_monus_succ (a b : PTm n) : Γ ⊢[PRAAx] monus (succ a) (succ b) ≐ monus a b := by
  simpa using inst (Γ := Γ) succ_monus_succ₀ (vecEntry (b) (vecEntry (a) Fin.elim0))

private abbrev mselfF : Fm PTm 1 := monus (var 0) (var 0) ≐ zero

private theorem monus_self₀ : ([] : List (Fm PTm 1)) ⊢[PRAAx] mselfF := by
  refine ind _ trivial ?_ ?_
  · ipra_subst'; exact monus_zero _
  · ipra_subst'; exact (succ_monus_succ _ _).eqTrans Prf.hyp0

theorem monus_self (a : PTm n) : Γ ⊢[PRAAx] monus a a ≐ zero := by
  simpa using inst (Γ := Γ) monus_self₀ (vecEntry (a) Fin.elim0)

/-- Subtracting zero changes nothing. -/
theorem monus_eq_of_right_zero {a b : PTm n} (h : Γ ⊢[PRAAx] b ≐ zero) : Γ ⊢[PRAAx] monus a b ≐ a :=
  (congrMonus (.eqRefl a) h).eqTrans (monus_zero a)

/-- `a ∸ b = 0` when `b = a`. -/
theorem monus_eq_zero_of_eq {a b : PTm n} (h : Γ ⊢[PRAAx] b ≐ a) : Γ ⊢[PRAAx] monus a b ≐ zero :=
  (congrMonus (.eqRefl a) h).eqTrans (monus_self a)

/-- `a ∸ b = 0` when `a = 0`. -/
theorem monus_eq_zero_of_left_zero {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ zero) : Γ ⊢[PRAAx] monus a b ≐ zero :=
  (congrMonus h (.eqRefl b)).eqTrans (zero_monus b)

/-- Variables: `0 = b` (induction), `1 = a`. -/
private abbrev amF : Fm PTm 2 := monus (var 1 + var 0) (var 0) ≐ var 1

private theorem add_monus₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] amF := by
  refine ind _ trivial ?_ ?_
  · ipra_subst'; exact (monus_zero _).eqTrans (add_zero _)
  · ipra_subst'
    exact (congrMonus (add_succ _ _) (.eqRefl _)).eqTrans <|
      (succ_monus_succ _ _).eqTrans Prf.hyp0

theorem add_monus (a b : PTm n) : Γ ⊢[PRAAx] monus (a + b) b ≐ a := by
  simpa using inst (Γ := Γ) add_monus₀ (vecEntry (b) (vecEntry (a) Fin.elim0))

theorem add_monus' (a b : PTm n) : Γ ⊢[PRAAx] monus (b + a) b ≐ a :=
  (congrMonus (add_comm _ _) (.eqRefl _)).eqTrans (add_monus a b)

/-- Variables: `0 = a` (induction), `1 = c`. -/
private abbrev maF : Fm PTm 2 := monus (var 0) (var 0 + var 1) ≐ zero

private theorem monus_add₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] maF := by
  refine ind _ trivial ?_ ?_
  · ipra_subst'; exact zero_monus _
  · ipra_subst'
    exact (congrMonus (.eqRefl _) (succ_add _ _)).eqTrans <|
      (succ_monus_succ _ _).eqTrans Prf.hyp0

theorem monus_add (a c : PTm n) : Γ ⊢[PRAAx] monus a (a + c) ≐ zero := by
  simpa using inst (Γ := Γ) monus_add₀ (vecEntry (a) (vecEntry (c) Fin.elim0))

/-! ## The joint induction -/

/-- `(a ∸ b) + b = (b ∸ a) + a ∧ (a ∸ b)(b ∸ a) = 0`; variables `0 = b`, `1 = a`. -/
private abbrev mmF : Fm PTm 2 :=
  (monus (var 1) (var 0) + var 0 ≐ monus (var 0) (var 1) + var 1) ⋏
    (monus (var 1) (var 0) * monus (var 0) (var 1) ≐ zero)

/-- If `S c · d = 0` then `d = 0`. -/
theorem eq_zero_of_succ_mul {c d : PTm n} (h : Γ ⊢[PRAAx] succ c * d ≐ zero) :
    Γ ⊢[PRAAx] d ≐ zero := by
  refine .orE (zero_or_succ d) Prf.hyp0 ?_
  have e : (d ≐ succ (pred d)) :: Γ ⊢[PRAAx] succ (succ c * pred d + c) ≐ zero :=
    ((add_succ _ _).eqSymm.eqTrans (mul_succ _ _).eqSymm).eqTrans
      ((congrMul (.eqRefl _) Prf.hyp0).eqSymm.eqTrans h.wk)
  exact succ_ne_zero' _ e

/-- The contexts of the two cases of the induction step. -/
private abbrev ΔA : List (Fm PTm 2) := (monus (var 1) (var 0) ≐ zero) :: [mmF]
private abbrev ΔB : List (Fm PTm 2) :=
  (monus (var 1) (var 0) ≐ succ (pred (monus (var 1) (var 0)))) :: [mmF]

private theorem monus_maxmul₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] mmF := by
  refine ind _ ⟨trivial, trivial⟩ ?_ ?_
  · ipra_subst'
    refine .andI ?_ ?_
    · exact (add_zero _).eqTrans <| (monus_zero _).eqTrans <|
        ((congrAdd (zero_monus _) (.eqRefl _)).eqTrans (zero_add _)).eqSymm
    · exact mul_eq_zero_of_right (zero_monus _)
  · ipra_subst'
    -- context: [mmF]; write X = a ∸ b, Y = b ∸ a
    have hM : [mmF] ⊢[PRAAx] monus (var 1) (var 0) + var 0 ≐ monus (var 0) (var 1) + var 1 :=
      .andE₁ Prf.hyp0
    have hP : [mmF] ⊢[PRAAx] monus (var 1) (var 0) * monus (var 0) (var 1) ≐ zero :=
      .andE₂ Prf.hyp0
    refine .orE (zero_or_succ (monus (var 1) (var 0))) ?_ ?_
    · -- Case X = 0.
      have hX : (ΔA : List (Fm PTm 2)) ⊢[PRAAx] monus (var 1) (var 0) ≐ zero := Prf.hyp0
      have hX' : (ΔA : List (Fm PTm 2)) ⊢[PRAAx] monus (var 1) (succ (var 0)) ≐ zero :=
        (monus_succ _ _).eqTrans ((congrPred hX).eqTrans pred_zero)
      -- b = Y + a
      have hb : (ΔA : List (Fm PTm 2)) ⊢[PRAAx] var 0 ≐ monus (var 0) (var 1) + var 1 :=
        (zero_add _).eqSymm.eqTrans ((congrAdd hX (.eqRefl _)).eqSymm.eqTrans hM.wk)
      -- S b ∸ a = S Y
      have hY' : (ΔA : List (Fm PTm 2)) ⊢[PRAAx] monus (succ (var 0)) (var 1) ≐ succ (monus (var 0) (var 1)) :=
        (congrMonus ((congrSucc hb).eqTrans (succ_add _ _).eqSymm) (.eqRefl _)).eqTrans
          (add_monus _ _)
      refine .andI ?_ ?_
      · refine (congrAdd hX' (.eqRefl _)).eqTrans <| (zero_add _).eqTrans ?_
        refine .eqTrans ?_ (congrAdd hY' (.eqRefl _)).eqSymm
        exact (congrSucc hb).eqTrans (succ_add _ _).eqSymm
      · exact mul_eq_zero_of_left hX'
    · -- Case X = S c with c = pred X.
      have hX : (ΔB : List (Fm PTm 2)) ⊢[PRAAx] monus (var 1) (var 0) ≐ succ (pred (monus (var 1) (var 0))) := Prf.hyp0
      have hX' : (ΔB : List (Fm PTm 2)) ⊢[PRAAx] monus (var 1) (succ (var 0)) ≐ pred (monus (var 1) (var 0)) :=
        (monus_succ _ _).eqTrans ((congrPred hX).eqTrans (pred_succ _))
      -- Y = 0 from S c · Y = 0
      have hY : (ΔB : List (Fm PTm 2)) ⊢[PRAAx] monus (var 0) (var 1) ≐ zero :=
        eq_zero_of_succ_mul ((congrMul hX (.eqRefl _)).eqSymm.eqTrans hP.wk)
      -- a = S (c + b)
      have ha : (ΔB : List (Fm PTm 2)) ⊢[PRAAx] var 1 ≐ succ (pred (monus (var 1) (var 0)) + var 0) := by
        refine (zero_add _).eqSymm.eqTrans ?_
        refine (congrAdd hY (.eqRefl _)).eqSymm.eqTrans ?_
        refine hM.wk.eqSymm.eqTrans ?_
        exact (congrAdd hX (.eqRefl _)).eqTrans (succ_add _ _)
      -- S b ∸ a = 0
      have hY' : (ΔB : List (Fm PTm 2)) ⊢[PRAAx] monus (succ (var 0)) (var 1) ≐ zero := by
        refine (congrMonus (.eqRefl _) ha).eqTrans ?_
        refine (succ_monus_succ _ _).eqTrans ?_
        exact (congrMonus (.eqRefl _) (add_comm _ _)).eqTrans (monus_add _ _)
      refine .andI ?_ ?_
      · refine (congrAdd hX' (.eqRefl _)).eqTrans <| (add_succ _ _).eqTrans ?_
        refine .eqTrans ?_ ((congrAdd hY' (.eqRefl _)).eqTrans (zero_add _)).eqSymm
        exact ha.eqSymm
      · exact mul_eq_zero_of_right hY'

theorem monus_max (a b : PTm n) : Γ ⊢[PRAAx] monus a b + b ≐ monus b a + a := by
  have h := inst (Γ := Γ) monus_maxmul₀ ((vecEntry (b) (vecEntry (a) Fin.elim0)) : Fin 2 → PTm n)
  simp at h
  exact .andE₁ h

theorem monus_mul (a b : PTm n) : Γ ⊢[PRAAx] monus a b * monus b a ≐ zero := by
  have h := inst (Γ := Γ) monus_maxmul₀ ((vecEntry (b) (vecEntry (a) Fin.elim0)) : Fin 2 → PTm n)
  simp at h
  exact .andE₂ h

end LeanProofs.IPRA
namespace LeanProofs.IPRA
open LeanProofs.ConciseIPRA
open scoped Fm
open ConciseIPRA.PTm (zero)
open PTm (monus)
variable {n : Nat} {Γ : List (Fm PTm n)}
def neg (φ : Fm PTm n) : Fm PTm n := φ ⟶ Fm.bot

private theorem zeroDecision (a : PTm n) :
    Prf PRAAx Γ ((a ≐ zero) ⋎ neg (a ≐ zero)) := by
  refine .orE (zero_or_succ a) (.orI₁ Prf.hyp0) (.orI₂ (.impI ?_))
  exact succ_ne_zero (Prf.hyp1.eqSymm.eqTrans Prf.hyp0)

theorem eq_or_ne (a b : PTm n) : Prf PRAAx Γ ((a ≐ b) ⋎ neg (a ≐ b)) := by
  refine .orE (zeroDecision (monus a b)) ?_ ?_
  · refine .orE (zeroDecision (monus b a)) ?_ ?_
    · refine .orI₁ ((zero_add a).eqSymm.eqTrans ?_)
      refine (congrAdd Prf.hyp0 (.eqRefl a)).eqSymm.eqTrans ?_
      exact (monus_max a b).eqSymm.eqTrans ((congrAdd Prf.hyp1 (.eqRefl b)).eqTrans (zero_add b))
    · refine .orI₂ (.impI (.impE Prf.hyp1 ?_))
      exact (congrMonus (.eqRefl b) Prf.hyp0).eqTrans (monus_self b)
  · refine .orI₂ (.impI (.impE Prf.hyp1 ?_))
    exact (congrMonus Prf.hyp0 (.eqRefl b)).eqTrans (monus_self b)
end LeanProofs.IPRA
namespace LeanProofs.IPRA.Foundations.NegativeTranslation

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open scoped Fm

/-- The atom-preserving negative translation. -/
def trN : {n : ℕ} → Fm PTm n → Fm PTm n
  | _, .eq s t => .eq s t
  | _, .bot => .bot
  | _, .and φ ψ => .and (trN φ) (trN ψ)
  | _, .or φ ψ => neg (.and (neg (trN φ)) (neg (trN ψ)))
  | _, .imp φ ψ => .imp (trN φ) (trN ψ)
  | _, .all φ => .all (trN φ)
  | _, .ex φ => neg (.all (neg (trN φ)))

theorem neg_subst {n m : ℕ} (φ : Fm PTm n) (σ : Fin n → PTm m) : (neg φ).subst σ = neg (φ.subst σ) := rfl

theorem trN_subst : {n m : ℕ} → (φ : Fm PTm n) → (σ : Fin n → PTm m) → trN (φ.subst σ) = (trN φ).subst σ
  | _, _, .eq s t, σ => rfl
  | _, _, .bot, σ => rfl
  | _, _, .and φ ψ, σ => by simp only [Fm.subst_and, trN, trN_subst φ σ, trN_subst ψ σ]
  | _, _, .or φ ψ, σ => by simp only [Fm.subst_or, trN, neg_subst, Fm.subst_and, trN_subst φ σ, trN_subst ψ σ]
  | _, _, .imp φ ψ, σ => by simp only [Fm.subst_imp, trN, trN_subst φ σ, trN_subst ψ σ]
  | _, _, .all φ, σ => by simp only [Fm.subst_all, trN, trN_subst φ (Syn.up σ)]
  | _, _, .ex φ, σ => by simp only [Fm.subst_ex, trN, neg_subst, Fm.subst_all, trN_subst φ (Syn.up σ)]

theorem trN_shift {n : ℕ} (φ : Fm PTm n) : trN φ.shift = (trN φ).shift := trN_subst φ _

theorem map_trN_shift {n : ℕ} (Γ : List (Fm PTm n)) :
    (Γ.map Fm.shift).map trN = (Γ.map trN).map Fm.shift := by
  simp only [List.map_map]
  congr 1
  funext φ
  exact trN_shift φ

theorem trN_QF : {n : ℕ} → (φ : Fm PTm n) → φ.QF → (trN φ).QF
  | _, .eq _ _, _ => trivial
  | _, .bot, _ => trivial
  | _, .and φ ψ, h => ⟨trN_QF φ h.1, trN_QF ψ h.2⟩
  | _, .or φ ψ, h => ⟨⟨⟨trN_QF φ h.1, trivial⟩, ⟨trN_QF ψ h.2, trivial⟩⟩, trivial⟩
  | _, .imp φ ψ, h => ⟨trN_QF φ h.1, trN_QF ψ h.2⟩
  | _, .all _, h => h.elim
  | _, .ex _, h => h.elim

/-! ## Stability -/

theorem hyp2 {n : ℕ} {Γ : List (Fm PTm n)} {φ ψ χ : Fm PTm n} : (χ :: ψ :: φ :: Γ) ⊢[PRAAx] φ :=
  .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem hyp3 {n : ℕ} {Γ : List (Fm PTm n)} {φ ψ χ ω : Fm PTm n} : (ω :: χ :: ψ :: φ :: Γ) ⊢[PRAAx] φ :=
  .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- Instantiating the bound variable of a shifted body at the new variable gives the body back. -/
theorem shift_up_inst {n : ℕ} (φ : Fm PTm (n + 1)) :
    (φ.subst (Syn.up (fun i => Syn.var i.succ))).subst (Syn.inst (Syn.var 0)) = φ := by
  rw [Fm.subst_subst]
  conv => rhs; rw [← Fm.subst_id φ]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Syn.shift]

/-- Negations are stable: `¬¬¬X → ¬X`. -/
theorem neg_stable {n : ℕ} {Γ : List (Fm PTm n)} (X : Fm PTm n) :
    Γ ⊢[PRAAx] neg (neg (neg X)) ⟶ neg X :=
  .impI (.impI (.impE Prf.hyp1 (.impI (.impE Prf.hyp0 Prf.hyp1))))

/-- `thm:negative-stability`: `¬¬A^N → A^N` for every formula `A`. -/
theorem stable : {n : ℕ} → (φ : Fm PTm n) → {Γ : List (Fm PTm n)} → Γ ⊢[PRAAx] neg (neg (trN φ)) ⟶ trN φ
  | _, .eq s t, Γ => by
    refine .impI (.orE (eq_or_ne s t) Prf.hyp0 (.botE _ (.impE Prf.hyp1 Prf.hyp0)))
  | _, .bot, Γ => .impI (.impE Prf.hyp0 (.impI Prf.hyp0))
  | _, .and φ ψ, Γ => by
    refine .impI (.andI (.impE (stable φ) (.impI ?_)) (.impE (stable ψ) (.impI ?_)))
    · exact .impE Prf.hyp1 (.impI (.impE Prf.hyp1 (.andE₁ Prf.hyp0)))
    · exact .impE Prf.hyp1 (.impI (.impE Prf.hyp1 (.andE₂ Prf.hyp0)))
  | _, .or φ ψ, Γ => neg_stable _
  | _, .imp φ ψ, Γ => by
    refine .impI (.impI (.impE (stable ψ) (.impI ?_)))
    exact .impE hyp2 (.impI (.impE Prf.hyp1 (.impE Prf.hyp0 hyp2)))
  | _, .all φ, Γ => by
    refine .impI (.allI (.impE (stable φ) (.impI ?_)))
    have nn : (neg (trN φ) :: (neg (neg (Fm.all (trN φ))) :: Γ).map Fm.shift) ⊢[PRAAx]
        (neg (neg (Fm.all (trN φ)))).shift := .hyp (by simp)
    refine .impE nn (.impI ?_)
    have f : (Fm.all ((trN φ).subst (Syn.up (fun i => Syn.var i.succ))) ::
        neg (trN φ) :: (neg (neg (Fm.all (trN φ))) :: Γ).map Fm.shift) ⊢[PRAAx]
        Fm.all ((trN φ).subst (Syn.up (fun i => Syn.var i.succ))) := Prf.hyp0
    have g := Prf.allE (Syn.var 0) f
    rw [shift_up_inst] at g
    exact .impE Prf.hyp1 g
  | _, .ex φ, Γ => neg_stable _

/-! ## Translation of classical derivations -/

/-- Classical PRA: the axioms of iPRA and every instance of excluded middle. -/
def CPRAAx : Theory PTm := fun k φ => PRAAx k φ ∨ ∃ ψ : Fm PTm k, φ = (ψ ⋎ neg ψ)

theorem trN_axiom {k : ℕ} {φ : Fm PTm k} (h : PRAAx k φ) : PRAAx k (trN φ) := by
  cases h with
  | proj i => exact .proj i
  | comp f gs => exact .comp f gs
  | precZero f g => exact .precZero f g
  | precSucc f g => exact .precSucc f g
  | succNeZero => exact .succNeZero
  | succInj => exact .succInj
  | ind φ hφ =>
    have e : trN (φ.subst (Syn.inst ConciseIPRA.PTm.zero) ⟶
        Fm.all (φ ⟶ φ.subst (Syn.repl (ConciseIPRA.PTm.succ (Syn.var 0)))) ⟶ Fm.all φ) =
        ((trN φ).subst (Syn.inst ConciseIPRA.PTm.zero) ⟶
        Fm.all (trN φ ⟶ (trN φ).subst (Syn.repl (ConciseIPRA.PTm.succ (Syn.var 0)))) ⟶ Fm.all (trN φ)) := by
      simp only [trN, trN_subst]
    rw [e]
    exact .ind (trN φ) (trN_QF φ hφ)

/-- `thm:proof-translation`: a classical derivation translates into an iPRA derivation. -/
theorem proof_translation {n : ℕ} {Γ : List (Fm PTm n)} {φ : Fm PTm n} (h : Γ ⊢[CPRAAx] φ) :
    Γ.map trN ⊢[PRAAx] trN φ := by
  induction h with
  | hyp h => exact .hyp (List.mem_map_of_mem h)
  | ax h σ =>
    rw [trN_subst]
    rcases h with h | ⟨ψ, rfl⟩
    · exact .ax (trN_axiom h) σ
    · simp only [trN, neg_subst, Fm.subst_and]
      exact .impI (.impE (.andE₂ Prf.hyp0) (.andE₁ Prf.hyp0))
  | botE φ _ ih => exact .botE _ ih
  | andI _ _ ih₁ ih₂ => exact .andI ih₁ ih₂
  | andE₁ _ ih => exact .andE₁ ih
  | andE₂ _ ih => exact .andE₂ ih
  | orI₁ _ ih => exact .impI (.impE (.andE₁ Prf.hyp0) ih.wk)
  | orI₂ _ ih => exact .impI (.impE (.andE₂ Prf.hyp0) ih.wk)
  | @orE n Γ φ ψ χ _ _ _ ih ih₁ ih₂ =>
    refine .impE (stable χ) (.impI (.impE ih.wk (.andI (.impI ?_) (.impI ?_))))
    · exact .impE Prf.hyp1 (ih₁.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _)))
    · exact .impE Prf.hyp1 (ih₂.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _)))
  | impI _ ih => exact .impI ih
  | impE _ _ ih₁ ih₂ => exact .impE ih₁ ih₂
  | allI _ ih =>
    rw [map_trN_shift] at ih
    exact .allI ih
  | allE t _ ih =>
    rw [trN_subst]
    exact .allE t ih
  | exI t _ ih =>
    rw [trN_subst] at ih
    exact .impI (.impE (.allE t Prf.hyp0) ih.wk)
  | @exE n Γ φ ψ _ _ ih₁ ih₂ =>
    simp only [List.map_cons, map_trN_shift, trN_shift] at ih₂
    refine .impE (stable ψ) (.impI (.impE ih₁.wk (.allI (.impI ?_))))
    have nψ : (trN φ :: (neg (trN ψ) :: Γ.map trN).map Fm.shift) ⊢[PRAAx] (neg (trN ψ)).shift := .hyp (by simp)
    exact .impE nψ (ih₂.weaken (List.cons_subset_cons _ (by simp)))
  | eqRefl t => exact .eqRefl t
  | eqSubst φ σ σ' _ _ ih₁ ih₂ =>
    rw [trN_subst] at ih₂ ⊢
    exact .eqSubst (trN φ) σ σ' ih₁ ih₂

end LeanProofs.IPRA.Foundations.NegativeTranslation

/-! Imported from the packet `analytic-number-theory/riemann_hypotheses_ipra_2026-11-20`,
`PacketLanguage.lean`: the namespace is placed under `LeanProofs.IPRA.AnalyticNumberTheory.Riemann`, the imports
are rewritten to the library, and axioms are audited in `Checks/Axioms.lean`. -/

/-! A small front end for constructing the repository's actual PR symbols.
Names below are checked against their finite scope at elaboration. A bounded
aggregate adds a counter to the scope; compilation supplies the accumulator
separately, so nested ranges can read every outer parameter. -/
namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage
open LeanProofs.ConciseIPRA

abbrev R := PR
def zeroR {n : Nat} : R n := .comp .zero Fin.elim0
def sucR {n : Nat} (f : R n) : R n := .comp .succ (fun _ => f)
def numeral {n : Nat} : Nat → R n
  | 0 => zeroR
  | k+1 => sucR (numeral k)
def binary {n : Nat} (f : R 2) (x y : R n) : R n :=
  .comp f (Fin.cases x (fun _ => y))
def addR : R 2 := .prec (.proj 0) (sucR (.proj 1))
def mulR : R 2 := .prec zeroR (binary addR (.proj 1) (.proj 2))
def predR : R 1 := .prec .zero (.proj 0)
def reversedSub : R 2 := .prec (.proj 0) (.comp predR (fun _ => .proj 1))
def subR : R 2 := binary reversedSub (.proj 1) (.proj 0)
def powR : R 2 := binary
  (.prec (numeral 1) (binary mulR (.proj 1) (.proj 2))) (.proj 1) (.proj 0)
def isZeroR : R 1 := .prec (numeral 1) zeroR
def clipR : R 1 := .prec .zero (numeral 1)
def maxR : R 2 := binary addR (.proj 0) (binary subR (.proj 1) (.proj 0))

inductive Aggregate where
  | total | product | maximum | someBit | everyBit

inductive E : List String → Type where
  | var {ctx : List String} (i : Fin ctx.length) : E ctx
  | num {ctx : List String} (k : Nat) : E ctx
  | app {ctx : List String} {k : Nat} (f : PR k) (args : Fin k → E ctx) : E ctx
  | agg {ctx : List String} (kind : Aggregate) (name : String) (bound : E ctx) (body : E (name :: ctx)) : E ctx

def program (ctx : List String) : E ctx → R ctx.length
  | .var i => .proj i
  | .num k => numeral k
  | .app f args => .comp f (fun i => program ctx (args i))
  | .agg kind name bound body =>
    let b := program (name :: ctx) body
    let atStep : R (ctx.length + 2) :=
      .comp b (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
    let acc : R (ctx.length + 2) := .proj 1
    let init : R ctx.length := match kind with
      | .product | .everyBit => numeral 1
      | _ => zeroR
    let step := match kind with
      | .total => binary addR acc atStep
      | .product => binary mulR acc atStep
      | .maximum => binary maxR acc atStep
      | .someBit => .comp clipR (fun _ => binary addR acc atStep)
      | .everyBit => binary mulR acc (.comp clipR (fun _ => atStep))
    .comp (.prec init step) (Fin.cases (program ctx bound) (fun i => .proj i))

variable {ctx : List String}
def v (name : String) (h : ctx.idxOf name < ctx.length := by decide) : E ctx :=
  .var ⟨ctx.idxOf name, h⟩
def call {k : Nat} (f : R k) (args : List (E ctx)) (h : args.length = k := by rfl) : E ctx :=
  .app f (fun i => args[i.val]'(h ▸ i.isLt))

instance {k : Nat} : OfNat (E ctx) k := ⟨.num k⟩
instance : Add (E ctx) := ⟨fun a b => call addR [a,b]⟩
instance : Sub (E ctx) := ⟨fun a b => call subR [a,b]⟩
instance : Mul (E ctx) := ⟨fun a b => call mulR [a,b]⟩
def powE (a b : E ctx) := call powR [a,b]
instance : HPow (E ctx) (E ctx) (E ctx) := ⟨fun a b => call powR [a,b]⟩
def leB (a b : E ctx) : E ctx := call isZeroR [a-b]
def eqB (a b : E ctx) : E ctx := leB a b * leB b a
def iteE (test yes no : E ctx) : E ctx := call clipR [test] * yes + call isZeroR [test] * no

def sumTo (j : String) (b : E ctx) (s : E (j::ctx)) := E.agg .total j b s
def prodTo (j : String) (b : E ctx) (s : E (j::ctx)) := E.agg .product j b s
def maxTo (j : String) (b : E ctx) (s : E (j::ctx)) := E.agg .maximum j b s
def anyTo (j : String) (b : E ctx) (s : E (j::ctx)) := E.agg .someBit j b s
def allTo (j : String) (b : E ctx) (s : E (j::ctx)) := E.agg .everyBit j b s

/-- Quotient by positive b is the largest candidate i ≤ a with i*b ≤ a.
Division by zero gives zero; the residual a - (a / 0) * 0 equals a. -/
def quotientR := program ["a","b"] <|
  iteE (v "b") (maxTo "i" (v "a"+1) (v "i" * leB (v "i"*v "b") (v "a"))) 0
def divE (a b : E ctx) := call quotientR [a,b]
def modE (a b : E ctx) := a - divE a b * b
def digitE (word base index : E ctx) := modE (divE word (base ^ index)) base

/-- Floor of the binary logarithm on positive integers, totalized at zero. -/
def logCode := program ["x"] <|
  maxTo "i" (v "x" + 1) (v "i" * leB (powE 2 (v "i")) (v "x"))
def primeCode := program ["p"] <|
  leB 2 (v "p") * allTo "i" (v "p" - 2)
    (eqB (eqB (modE (v "p") (v "i"+2)) 0) 0)
end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage

/-! Imported from the packet `analytic-number-theory/riemann_hypotheses_ipra_2026-11-20`,
`PolynomialCode.lean`: the namespace is placed under `LeanProofs.IPRA.AnalyticNumberTheory.Riemann`, the imports
are rewritten to the library, and axioms are audited in `Checks/Axioms.lean`. -/

/-!
The primitive-recursive symbols compiled here use the five constructors of
ProveIt's PR syntax. A degree-e monic polynomial over F_p is represented by
a base-p word for the e coefficients below the leading 1.
-/
namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketPolynomial

open LeanProofs.ConciseIPRA PacketLanguage

/-- Base-p encoding of the reduction of the lower coefficients. The leading
monomial is implicit. H+2 is the base of the two input words. -/
def residueWord : PR 5 := program ["d","H","u","v","p"] <|
  sumTo "i" (v "d") <|
    (modE
      (digitE (v "u") (v "H"+2) (v "i") +
        v "p" - modE (digitE (v "v") (v "H"+2) (v "i")) (v "p"))
      (v "p")) * powE (v "p") (v "i")

/-- Read coefficient j of the monic polynomial (d,w) at base p. -/
def monicAt : PR 4 := program ["p","d","w","j"] <|
  iteE (eqB (v "j") (v "d")) 1
    (iteE (leB (v "j"+1) (v "d")) (digitE (v "w") (v "p") (v "j")) 0)

/-- Compare (e,a)(h,b) with (e+h,w) coefficient by coefficient. -/
def productEquals : PR 6 := program ["p","e","a","h","b","w"] <|
  allTo "j" (v "e"+v "h"+1) <|
    eqB
      (modE
        (sumTo "i" (v "j"+1) <|
          call monicAt [v "p",v "e",v "a",v "i"] *
          call monicAt [v "p",v "h",v "b",v "j"-v "i"])
        (v "p"))
      (call monicAt [v "p",v "e"+v "h",v "w",v "j"])

/-- Test if the monic (e,a) divides the monic (d,w), by enumerating
the p^(d−e) possible monic quotients. -/
def divides : PR 5 := program ["p","e","a","d","w"] <|
  leB (v "e") (v "d") *
    (anyTo "b" (powE (v "p") (v "d"-v "e")) <|
      call productEquals [v "p",v "e",v "a",v "d"-v "e",v "b",v "w"])

/-- A positive-degree monic polynomial is irreducible iff it has no proper
monic divisor of positive degree. -/
def irred : PR 3 := program ["p","e","a"] <|
  leB 1 (v "e") *
    (allTo "t" (v "e"-1) <|
      allTo "b" (powE (v "p") (v "t"+1)) <|
        eqB (call divides [v "p",v "t"+1,v "b",v "e",v "a"]) 0)

/-- Sum the degrees of the distinct factors of F of degree dividing k. -/
def factorSum : PR 4 := program ["p","k","d","w"] <|
  sumTo "t" (v "d") <|
    eqB (modE (v "k") (v "t"+1)) 0 * (v "t"+1) *
      (sumTo "a" (powE (v "p") (v "t"+1)) <|
        call irred [v "p",v "t"+1,v "a"] *
        call divides [v "p",v "t"+1,v "a",v "d",v "w"])

/-- At a prime p and k>0 this is deg gcd(F, X^(p^k)-X). For k=0 it is
deg gcd(F,0)=d. Values at p<2 are totalized to zero. -/
def rootDegree : PR 6 := program ["d","H","u","v","p","k"] <|
  iteE (leB 2 (v "p"))
    (iteE (eqB (v "k") 0) (v "d")
      (call factorSum [v "p",v "k",v "d",
        call residueWord [v "d",v "H",v "u",v "v",v "p"]]))
    0

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketPolynomial

/-! Imported from the packet `analytic-number-theory/riemann_hypotheses_ipra_2026-11-20`,
`Hierarchy.lean`: the namespace is placed under `LeanProofs.IPRA.AnalyticNumberTheory.Riemann`, the imports
are rewritten to the library, and axioms are audited in `Checks/Axioms.lean`. -/

/-! The three closed sentences and their specialization inside iPRA.
    The function symbol's arguments are (degree parameter, H, u, v, cutoff). -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RHHierarchy

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm

/-- An atomic equality of scoped iPRA terms. -/
def atom {n : Nat} (f : PR 5) (d H u v t : PTm n) : Fm PTm n :=
  Fm.eq (PTm.app f (Fin.cases d (Fin.cases H (Fin.cases u (Fin.cases v (fun _ => t)))))) PTm.zero

def ERHOf (f : PR 5) : Fm PTm 0 :=
  Fm.all (Fm.all (Fm.all (Fm.all (Fm.all
    (atom f (var 4) (var 3) (var 2) (var 1) (var 0))))))

def GRHOf (f : PR 5) : Fm PTm 0 :=
  Fm.all (Fm.all (atom f (var 1) PTm.zero PTm.zero (PTm.succ PTm.zero) (var 0)))

def RHOf (f : PR 5) : Fm PTm 0 :=
  Fm.all (atom f PTm.zero PTm.zero PTm.zero (PTm.succ PTm.zero) (var 0))

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RHHierarchy

/-! Imported from the packet `analytic-number-theory/riemann_hypotheses_ipra_2026-11-20`,
`Hypotheses.lean`: the namespace is placed under `LeanProofs.IPRA.AnalyticNumberTheory.Riemann`, the imports
are rewritten to the library, and axioms are audited in `Checks/Axioms.lean`. -/

/-! The three primary statements. The bit tested by each closed equality is a
truncated excess (zero precisely when the requested inequality holds). -/
namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
open LeanProofs.ConciseIPRA
open PacketLanguage

/-- Integer whose logarithm is the polynomial Chebyshev sum. -/
def primeProduct : PR 5 := program ["d","H","u","v","x"] <|
  prodTo "p" (v "x"+1) (iteE (call primeCode [v "p"])
    (prodTo "j" (call logCode [v "x"]) (iteE
      (leB (powE (v "p") (v "j"+1)) (v "x"))
      (powE (v "p") (call PacketPolynomial.rootDegree
        [v "d",v "H",v "u",v "v",v "p",v "j"+1])) 1)) 1)

def logProduct : PR 5 := program ["d","H","u","v","x"] <|
  call logCode [call primeProduct [v "d",v "H",v "u",v "v",v "x"]]

def dyadicGap : PR 5 := program ["d","H","u","v","n"] <|
  let a := call logProduct [v "d",v "H",v "u",v "v",2*v "n"]
  let b := 2*call logProduct [v "d",v "H",v "u",v "v",v "n"]
  (a-b)+(b-a)

def allowance : PR 3 := program ["d","H","n"] <|
  1000 * powE (v "d"+1) 4 * powE (v "H"+2) 2 *
    powE (1 + call logCode [2*v "n"]) 2

/-- Ordered external arguments d−1, H, u, v, n−100. Every variable ranges
over all naturals. The zero-test is the arithmetic matrix of all three sentences. -/
def excess : PR 5 := program ["degreeOffset","H","u","v","start"] <|
  let d := v "degreeOffset" + 1
  let n := v "start" + 100
  powE (call dyadicGap [d,v "H",v "u",v "v",n]) 2 -
    n * powE (call allowance [d,v "H",n]) 2

def RH : Fm PTm 0 := RHHierarchy.RHOf excess
def GRH : Fm PTm 0 := RHHierarchy.GRHOf excess
def ERH : Fm PTm 0 := RHHierarchy.ERHOf excess
end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA

namespace GRHPort
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.NegativeTranslation
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
theorem matrix_unchanged : trN RiemannIPRA.GRH = RiemannIPRA.GRH := rfl
theorem classicalPRA_to_iPRA
    (h : Prf CPRAAx [] RiemannIPRA.GRH) : Prf PRAAx [] RiemannIPRA.GRH :=
  proof_translation h
#print axioms matrix_unchanged
#print axioms classicalPRA_to_iPRA
end GRHPort
