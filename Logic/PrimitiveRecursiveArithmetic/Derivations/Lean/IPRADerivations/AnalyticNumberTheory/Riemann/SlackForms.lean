import IPRADerivations.Core.Order
import IPRADerivations.AnalyticNumberTheory.Riemann.Hypotheses
import IPRADerivations.AnalyticNumberTheory.Riemann.RHCounterexamples

/-! Imported from the packet `analytic-number-theory/riemann_ipra_equivalences_2026-11-20`,
`SlackForms.lean`: the namespace is placed under `LeanProofs.IPRA.AnalyticNumberTheory.Riemann`, the imports
are rewritten to the library, and axioms are audited in `Checks/Axioms.lean`. -/

/-! Object-level arithmetic proof that a monus comparison admits a positive
additive slack, with a fixed PR term computing the witness. -/
namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketSlack
open LeanProofs.ConciseIPRA Syn PacketLanguage
open PTm (app zero succ)
open scoped Fm
variable {n m : Nat} {Γ : List (Fm PTm n)}
private abbrev Eql (Γ : List (Fm PTm n)) (a b : PTm n) := Prf PRAAx Γ (a ≐ b)

private def args {α : Type} (a b : α) : Fin 2 → α := Fin.cases a (fun _ => b)
private def bin (f : PR 2) (a b : PTm n) := app f (args a b)
@[simp] private theorem subBin (σ : Fin n → PTm m) (f : PR 2) (a b : PTm n) :
    subst σ (bin f a b) = bin f (subst σ a) (subst σ b) := by
  apply congrArg (app _)
  exact funext (Fin.cases rfl (fun _ => rfl))
@[simp] private theorem replShift (u : PTm (n+1)) (t : PTm n) :
    subst (repl u) (Syn.shift t) = Syn.shift t := by rw [Syn.subst_shift]; rfl

local notation:65 a:66 " +ᵒ " b:66 => bin addR a b
local notation:65 a:66 " ⊖ " b:66 => bin reversedSub b a
private theorem packetAdd_eq (a b : PTm n) : a +ᵒ b = a + b := by
  rw [LeanProofs.IPRA.PTm.add_def]
  change app LeanProofs.IPRA.Sym.add (args a b) = app LeanProofs.IPRA.Sym.add ![a, b]
  apply congrArg (app _)
  funext i
  fin_cases i <;> rfl

private theorem reversedSub_eq : reversedSub = LeanProofs.IPRA.Sym.rsub := by
  have h : (fun _ : Fin 1 => (PR.proj 1 : PR 3)) = ![.proj 1] := by
    funext i
    fin_cases i
    rfl
  exact congrArg (fun f : Fin 1 → PR 3 => PR.prec (.proj 0) (.comp predR f)) h

private theorem packetMonus_eq (a b : PTm n) : a ⊖ b = LeanProofs.IPRA.PTm.monus a b := by
  change app reversedSub (args b a) = app LeanProofs.IPRA.Sym.rsub ![b, a]
  rw [reversedSub_eq]
  apply congrArg (app _)
  funext i
  fin_cases i <;> rfl

private def select₃ : PR 3 := .prec (.proj 0) (.proj 3)
private def tern {α} (a b c : α) : Fin 3 → α := Fin.cases a (Fin.cases b (fun _ => c))
private def pick (x a b : PTm n) := app select₃ (tern x a b)
private theorem pick0 (a b : PTm n) : Eql Γ (pick zero a b) a :=
  Prf.eqTrans (PRA.precZero _ _ (args a b)) (PRA.proj 0 _)
private theorem pickS (z a b : PTm n) : Eql Γ (pick (succ z) a b) b :=
  Prf.eqTrans (PRA.precSucc _ _ z (args a b)) (PRA.proj 3 _)
private theorem pickCongr {u v : PTm n} (a b : PTm n) (h : Eql Γ u v) :
    Eql Γ (pick u a b) (pick v a b) := congrApp _ (Fin.cases h (fun _ => Prf.eqRefl _))

private def residual : PR 3 := .comp reversedSub (args (.proj 0) (.proj 2))
private def update : PR 3 := .comp select₃ (tern residual (sucR (.proj 1)) (.proj 1))

/-- Counts steps after the residual has reached zero, with b first, a second. -/
def slack : PR 2 := .prec zeroR update

private theorem slack0 (a : PTm n) : Eql Γ (bin slack zero a) zero := by
  apply Prf.eqTrans (PRA.precZero _ _ (fun _ => a))
  exact zeroK_eq _

private theorem slackS (b a : PTm n) : Eql Γ (bin slack (succ b) a)
    (pick (a ⊖ b) (succ (bin slack b a)) (bin slack b a)) := by
  let xs := tern b (bin slack b a) a
  apply Prf.eqTrans (PRA.precSucc _ _ b (fun _ => a))
  apply Prf.eqTrans (PRA.comp _ _ xs)
  apply congrApp _
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun _ => ?_) i)
  · exact Prf.eqTrans (PRA.comp _ _ xs) (congrApp reversedSub (Fin.cases (PRA.proj 0 xs) (fun _ => PRA.proj 2 xs)))
  · exact Prf.eqTrans (PRA.comp _ _ xs) (congrSucc (PRA.proj 1 xs))
  · exact PRA.proj 1 xs

private theorem invariantStep (b a : PTm n)
    (ih : Eql Γ ((a ⊖ b) +ᵒ b) (bin slack b a +ᵒ a)) :
    Eql Γ ((a ⊖ succ b) +ᵒ succ b) (bin slack (succ b) a +ᵒ a) := by
  simp only [packetAdd_eq, packetMonus_eq] at ih ⊢
  let r := LeanProofs.IPRA.PTm.monus a b
  let w := bin slack b a
  have next := slackS (Γ := Γ) b a
  simp only [packetMonus_eq] at next
  apply Prf.orE (zero_or_succ r)
  · have h := Prf.hyp0 (Ax := PRAAx) (Γ := Γ) (φ := r ≐ zero)
    have hrem := (monus_succ a b).eqTrans ((congrPred h).eqTrans (pred_zero.eqTrans h.eqSymm))
    have hw := next.wk.eqTrans ((pickCongr _ _ h).eqTrans (pick0 _ _))
    exact (congrAdd hrem (Prf.eqRefl _)).eqTrans ((add_succ r b).eqTrans
      ((congrSucc ih.wk).eqTrans ((congrAdd hw (Prf.eqRefl _)).eqTrans (succ_add w a)).eqSymm))
  · have h := Prf.hyp0 (Ax := PRAAx) (Γ := Γ) (φ := r ≐ succ (LeanProofs.IPRA.PTm.pred r))
    have hw := next.wk.eqTrans ((pickCongr _ _ h).eqTrans (pickS _ _ _))
    have left := (congrAdd (monus_succ a b) (Prf.eqRefl (succ b))).eqTrans
      ((add_succ _ _).eqTrans ((congrAdd h (Prf.eqRefl b)).eqTrans (succ_add _ _)).eqSymm)
    exact left.eqTrans (ih.wk.eqTrans (congrAdd hw (Prf.eqRefl a)).eqSymm)

private theorem invariant (b a : PTm n) : Eql Γ ((a ⊖ b) +ᵒ b) (bin slack b a +ᵒ a) := by
  let P := ((Syn.shift a ⊖ (var 0 : PTm (n+1))) +ᵒ var 0) ≐
    (bin slack (var 0) (Syn.shift a) +ᵒ Syn.shift a)
  have h : Prf PRAAx Γ (.all P) := by
    apply PRA.qfInd P trivial
    · simp only [P, Fm.subst_eq, subBin, subst_var, inst_zero, subst_inst_shift,
        packetAdd_eq, packetMonus_eq, LeanProofs.IPRA.PTm.subst_add,
        LeanProofs.IPRA.PTm.subst_monus]
      exact (add_zero _).eqTrans ((monus_zero a).eqTrans
        ((congrAdd (slack0 a) (Prf.eqRefl a)).eqTrans (zero_add a)).eqSymm)
    · simp only [P,Fm.subst_eq,subBin,subst_var,repl_zero,replShift]
      exact invariantStep _ _ Prf.hyp0
  simpa [P] using Prf.allE b h

private theorem swapSub (a b : PTm n) : Eql Γ (bin subR a b) (a ⊖ b) :=
  Prf.eqTrans (PRA.comp _ _ (args a b))
    (congrApp reversedSub (Fin.cases (PRA.proj 1 (args a b)) (fun _ => PRA.proj 0 (args a b))))

private theorem writeCanonical (a b : PTm n) (h : Eql Γ (bin subR a b) zero) :
    Eql Γ (bin slack b a +ᵒ a) b := by
  have balance := invariant (Γ := Γ) b a
  have residualZero := (swapSub a b).eqSymm.eqTrans h
  simp only [packetAdd_eq, packetMonus_eq] at balance residualZero ⊢
  exact balance.eqSymm.eqTrans ((congrAdd residualZero (Prf.eqRefl b)).eqTrans (zero_add b))

/-- Primitive-recursive subtraction vanishes iff there is a positive-form
additive certificate. Zero is allowed as the slack. -/
theorem monus_iff_slack (a b : PTm n) :
    Prf PRAAx Γ (Fm.iff (bin subR a b ≐ zero)
      (.ex (bin addR (var 0) (Syn.shift a) ≐ Syn.shift b))) := by
  apply Prf.iffI
  · apply Prf.impI
    apply Prf.exI (bin slack b a)
    simp only [Fm.subst_eq,subBin,subst_var,inst_zero,subst_inst_shift]
    exact writeCanonical a b Prf.hyp0
  · apply Prf.impI
    apply Prf.exE Prf.hyp0
    simp only [Fm.shift, Fm.subst_eq, subBin, PTm.subst_zero]
    apply Prf.eqTrans (swapSub _ _)
    simp only [packetMonus_eq]
    apply le_of_eq_add
    refine Prf.eqTrans ?_ (add_comm (var 0) (Syn.shift a))
    simpa only [packetAdd_eq, Syn.shift] using
      (Prf.hyp0 (Ax := PRAAx) (φ := (var 0 +ᵒ Syn.shift a) ≐ Syn.shift b)).eqSymm


private abbrev inputCtx := ["degreeOffset","H","u","v","start"]
private def components : E inputCtx × E inputCtx :=
  let d := v "degreeOffset"+1
  let n := v "start"+100
  (powE (call RiemannIPRA.dyadicGap [d,v "H",v "u",v "v",n]) 2,
    n * powE (call RiemannIPRA.allowance [d,v "H",n]) 2)

/-- The two sides of the square discrepancy first-order packet from Hypotheses. -/
def leftCode : PR 5 := program inputCtx components.1
def rightCode : PR 5 := program inputCtx components.2

private theorem readExcess (xs : Fin 5 → PTm n) : Eql Γ (app RiemannIPRA.excess xs)
    (bin subR (app leftCode xs) (app rightCode xs)) := by
  apply Prf.eqTrans (PRA.comp _ _ xs)
  exact congrApp subR (Fin.cases (Prf.eqRefl _) (fun i =>
    Fin.cases (Prf.eqRefl _) (fun j => j.elim0) i))

private def fields (d H u v t : PTm n) : Fin 5 → PTm n :=
  Fin.cases d (Fin.cases H (Fin.cases u (Fin.cases v (fun _ => t))))

def witnessAtom (d H u v t : PTm n) : Fm PTm n :=
  let xs := fields d H u v t
  .ex (bin addR (var 0) (Syn.shift (app leftCode xs)) ≐ Syn.shift (app rightCode xs))

theorem atom_iff_slack (d H u v t : PTm n) :
    Prf PRAAx Γ (Fm.iff (RHHierarchy.atom RiemannIPRA.excess d H u v t) (witnessAtom d H u v t)) := by
  let xs := fields d H u v t
  have he := readExcess (Γ := Γ) xs
  have hs := monus_iff_slack (Γ := Γ) (app leftCode xs) (app rightCode xs)
  exact Prf.iffI (Prf.impI (Prf.iffMp hs.wk (Prf.eqTrans (Prf.eqSymm he.wk) Prf.hyp0)))
    (Prf.impI (Prf.eqTrans he.wk (Prf.iffMpr hs.wk Prf.hyp0)))

private theorem allCongr {A B : Fm PTm (n+1)} (h : Prf PRAAx [] (Fm.iff A B)) :
    Prf PRAAx [] (Fm.iff (.all A) (.all B)) :=
  Prf.iffI (Prf.impI (Prf.allI (Prf.iffMp (Prf.ofNil h) (Prf.allOpen Prf.hyp0))))
    (Prf.impI (Prf.allI (Prf.iffMpr (Prf.ofNil h) (Prf.allOpen Prf.hyp0))))

def RH : Fm PTm 0 := .all (witnessAtom zero zero zero (succ zero) (var 0))
def GRH : Fm PTm 0 := .all (.all (witnessAtom (var 1) zero zero (succ zero) (var 0)))
def ERH : Fm PTm 0 := .all (.all (.all (.all (.all
  (witnessAtom (var 4) (var 3) (var 2) (var 1) (var 0))))))

theorem rh_iff : Prf PRAAx [] (Fm.iff RiemannIPRA.RH RH) :=
  allCongr (atom_iff_slack _ _ _ _ _)
theorem grh_iff : Prf PRAAx [] (Fm.iff RiemannIPRA.GRH GRH) :=
  allCongr (allCongr (atom_iff_slack _ _ _ _ _))
theorem erh_iff : Prf PRAAx [] (Fm.iff RiemannIPRA.ERH ERH) :=
  allCongr (allCongr (allCongr (allCongr (allCongr (atom_iff_slack _ _ _ _ _)))))


inductive Certificate where
  | calculated | unique

private def uniqueFor (a b w : PTm n) : Fm PTm n := .all
  (((var 0 +ᵒ Syn.shift a) ≐ Syn.shift b) ⟶ (var 0 ≐ Syn.shift w))

private theorem uniqueness (a b w : PTm n) (h : Eql Γ (w +ᵒ a) b) : Prf PRAAx Γ (uniqueFor a b w) := by
  apply Prf.allI
  apply Prf.impI
  have hw := Prf.shift h
  simp only [Fm.shift, Fm.subst_eq, subBin] at hw
  apply add_right_cancel (c := Syn.shift a)
  simpa only [packetAdd_eq, Syn.shift] using
    (Prf.hyp0 (φ := (var 0 +ᵒ Syn.shift a) ≐ Syn.shift b)).eqTrans hw.wk.eqSymm

def claim (style : Certificate) (a b : PTm n) : Fm PTm n := match style with
  | .calculated => (bin slack b a +ᵒ a) ≐ b
  | .unique => .ex (((var 0 +ᵒ Syn.shift a) ≐ Syn.shift b) ⋏
      uniqueFor (Syn.shift a) (Syn.shift b) (var 0))

private theorem withUnique (a b w : PTm n) (h : Eql Γ (w +ᵒ a) b) : Prf PRAAx Γ (claim .unique a b) := by
  apply Prf.exI w
  apply Prf.andI
  · simpa only [Fm.subst_eq,subBin,subst_var,inst_zero,subst_inst_shift] using h
  · have sh (s : PTm n) : subst (up (Syn.inst w)) (Syn.shift (Syn.shift s)) = Syn.shift s := by
      simp [Syn.subst_shift]
      rfl
    simpa only [uniqueFor,Fm.subst_all,Fm.subst_imp,Fm.subst_eq,subBin,subst_var,
      Syn.up_zero,sh,Syn.shift_var,up_succ,inst_zero] using uniqueness a b w h

theorem monus_iff_certificate (style : Certificate) (a b : PTm n) :
    Prf PRAAx Γ (Fm.iff (bin subR a b ≐ zero) (claim style a b)) := by
  apply Prf.iffI
  · apply Prf.impI
    have h := writeCanonical a b (Prf.hyp0 (Ax := PRAAx) (Γ := Γ) (φ := bin subR a b ≐ zero))
    cases style with
    | calculated => exact h
    | unique => exact withUnique a b _ h
  · apply Prf.impI
    apply Prf.iffMpr (monus_iff_slack a b)
    cases style with
    | calculated =>
      apply Prf.exI (bin slack b a)
      simp only [Fm.subst_eq,subBin,subst_var,inst_zero,subst_inst_shift]
      exact Prf.hyp0
    | unique =>
      apply Prf.exE Prf.hyp0
      apply Prf.exI (var 0)
      simp only [Fm.subst_up_succ_inst]
      exact Prf.andE₁ Prf.hyp0

def certAtom (style : Certificate) (d H u v t : PTm n) : Fm PTm n :=
  let xs := fields d H u v t
  claim style (app leftCode xs) (app rightCode xs)

private theorem atom_iff_cert (style : Certificate) (d H u v t : PTm n) :
    Prf PRAAx Γ (Fm.iff (RHHierarchy.atom RiemannIPRA.excess d H u v t) (certAtom style d H u v t)) := by
  let xs := fields d H u v t
  have he := readExcess (Γ := Γ) xs
  have hs := monus_iff_certificate (Γ := Γ) style (app leftCode xs) (app rightCode xs)
  exact Prf.iffI (Prf.impI (Prf.iffMp hs.wk (Prf.eqTrans (Prf.eqSymm he.wk) Prf.hyp0)))
    (Prf.impI (Prf.eqTrans he.wk (Prf.iffMpr hs.wk Prf.hyp0)))

def certRH (style : Certificate) : Fm PTm 0 := .all (certAtom style zero zero zero (succ zero) (var 0))
def certGRH (style : Certificate) : Fm PTm 0 := .all (.all (certAtom style (var 1) zero zero (succ zero) (var 0)))
def certERH (style : Certificate) : Fm PTm 0 := .all (.all (.all (.all (.all
  (certAtom style (var 4) (var 3) (var 2) (var 1) (var 0))))))

theorem rh_iff_cert (style : Certificate) : Prf PRAAx [] (Fm.iff RiemannIPRA.RH (certRH style)) :=
  allCongr (atom_iff_cert _ _ _ _ _ _)
theorem grh_iff_cert (style : Certificate) : Prf PRAAx [] (Fm.iff RiemannIPRA.GRH (certGRH style)) :=
  allCongr (allCongr (atom_iff_cert _ _ _ _ _ _))
theorem erh_iff_cert (style : Certificate) : Prf PRAAx [] (Fm.iff RiemannIPRA.ERH (certERH style)) :=
  allCongr (allCongr (allCongr (allCongr (allCongr (atom_iff_cert _ _ _ _ _ _)))))

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketSlack
