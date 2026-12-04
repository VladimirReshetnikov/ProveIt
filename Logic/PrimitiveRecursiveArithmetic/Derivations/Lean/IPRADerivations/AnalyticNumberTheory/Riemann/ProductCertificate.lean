import ConciseIPRA.Interpretation
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.ExcessReading
import IPRADerivations.AnalyticNumberTheory.Riemann.ObjectForms

/-! Imported from the packet `analytic-number-theory/riemann_ipra_prime_criteria_2026-11-20`,
`ProductCertificate.lean`: the namespace is placed under `LeanProofs.IPRA.AnalyticNumberTheory.Riemann`, the imports
are rewritten to the library, and axioms are audited in `Checks/Axioms.lean`. -/

/-! A multiplicative certificate: the shifted excesses have product one
on every initial interval.  The equivalences are object-level derivations. -/
namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA.ProductCertificate
open LeanProofs.ConciseIPRA Syn PacketLanguage
open PTm (app zero succ)
open scoped Fm
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketAudit renaming upShiftTerm → upShift
variable {n m k : Nat} {Γ : List (Fm PTm n)}

private def pair {α : Type} (x y : α) : Fin 2 → α := Fin.cases x (fun _ => y)
private def four {α : Type} (a b c d : α) : Fin 4 → α :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))
private def one : PTm n := succ zero
private theorem cOne (xs : Fin k → PTm n) : Prf PRAAx Γ (app (sucR zeroR) xs ≐ one) :=
  (PRA.comp _ _ xs).eqTrans (congrSucc (zeroK_eq xs))

private def update (f : PR 5) : PR 6 :=
  .comp mulR (pair (.proj 1) (sucR (PacketAudit.atStep f)))

/-- Cutoff first, with the polynomial parameters following it. -/
def prefixCode (f : PR 5) : PR 5 := .prec (sucR zeroR) (update f)
def prefixAt (f : PR 5) (p : Fin 4 → PTm n) (t : PTm n) := app (prefixCode f) (Fin.cases t p)

private theorem atZero (f : PR 5) (p : Fin 4 → PTm n) :
    Prf PRAAx Γ (prefixAt f p zero ≐ one) := Prf.eqTrans (PRA.precZero _ _ p) (cOne p)
private theorem atSucc (f : PR 5) (p : Fin 4 → PTm n) (t : PTm n) :
    Prf PRAAx Γ (prefixAt f p (succ t) ≐ prefixAt f p t * succ (PacketAudit.sample f p t)) := by
  let xs : Fin 6 → PTm n := Fin.cases t (Fin.cases (prefixAt f p t) p)
  have readSample : Prf PRAAx Γ
      (app (sucR (PacketAudit.atStep f)) xs ≐ succ (PacketAudit.sample f p t)) :=
    (PRA.comp _ _ xs).eqTrans (congrSucc (PacketAudit.atStep_eq f p t (prefixAt f p t)))
  refine (PRA.precSucc _ _ t p).eqTrans ((PRA.comp _ _ xs).eqTrans ?_)
  exact (congrApp mulR (Fin.cases (PRA.proj 1 xs) (fun _ => readSample))).eqTrans
    (GRH.mulCore (pair (prefixAt f p t) (succ (PacketAudit.sample f p t))))

private def raised (p : Fin 4 → PTm n) : Fin 4 → PTm (n+1) := fun i => Syn.shift (p i)
@[simp] private theorem subPrefix (f : PR 5) (p : Fin 4 → PTm n) (t : PTm n)
    (σ : Fin n → PTm m) : subst σ (prefixAt f p t) =
      prefixAt f (fun i => subst σ (p i)) (subst σ t) := by
  apply congrArg (app _); exact funext (Fin.cases rfl (fun _ => rfl))
@[simp] private theorem subOne (σ : Fin n → PTm m) : subst σ (one : PTm n) = one := by
  simp [one]
private theorem replShift (t : PTm (n+1)) (a : PTm n) :
    subst (repl t) (Syn.shift a) = Syn.shift a := by rw [Syn.subst_shift]; rfl

private def point (f : PR 5) (p : Fin 4 → PTm n) : Fm PTm n :=
  PacketAudit.tests f .pointwise p
def criterion (f : PR 5) (p : Fin 4 → PTm n) : Fm PTm n :=
  .all (prefixAt f (raised p) (var 0) ≐ one)

theorem equivalence (f : PR 5) (p : Fin 4 → PTm n) :
    Prf PRAAx [] (Fm.iff (point f p) (criterion f p)) := by
  apply Prf.iffI
  · apply Prf.impI
    let P : Fm PTm (n+1) := prefixAt f (raised p) (var 0) ≐ one
    apply PRA.qfInd P trivial
    · simpa [P,raised] using atZero (Γ := [point f p]) f p
    · have h := (Prf.allOpen (Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := point f p))).wk (ψ := P)
      simp only [P,Fm.subst_eq,subPrefix,subOne,subst_var,repl_zero,raised,replShift]
      exact (atSucc f (raised p) (var 0)).eqTrans
        ((congrMul (Prf.hyp0 (φ := P)) (congrSucc h)).eqTrans (one_mul one))
  · apply Prf.impI
    apply Prf.allI
    have h := (Prf.hyp0 (Ax := PRAAx) (Γ := []) (φ := criterion f p)).shift
    have hs : (criterion f p).shift = criterion f (raised p) := by
      unfold Fm.shift criterion raised
      simp only [Fm.subst_all,Fm.subst_eq,subPrefix,subOne,subst_var,up_zero,upShift]
      rfl
    rw [hs] at h
    have atTerm (t : PTm (n+1)) : Prf PRAAx [(criterion f p).shift] (prefixAt f (raised p) t ≐ one) := by
      have hh := Prf.allE t h
      simp only [criterion,Fm.subst_eq,subPrefix,subOne,subst_var,inst_zero,raised,subst_inst_shift] at hh
      exact hh
    have hstep := (atSucc f (raised p) (var 0)).eqTrans
      (mul_eq_of_left_one (atTerm (var 0)))
    exact succ_inj (hstep.eqSymm.eqTrans (atTerm (succ (var 0))))

def RH := criterion excess (four (zero : PTm 0) zero zero (succ zero))
def GRH : Fm PTm 0 := .all (criterion excess (four (var 0) zero zero (succ zero)))
def ERH : Fm PTm 0 := .all (.all (.all (.all
    (criterion excess (four (var 3) (var 2) (var 1) (var 0))))))

theorem rh_iff : Prf PRAAx [] (Fm.iff RiemannIPRA.RH RH) := by
  rw [← PacketAudit.pointRH]
  exact equivalence _ _

theorem grh_iff : Prf PRAAx [] (Fm.iff RiemannIPRA.GRH GRH) := by
  rw [← PacketAudit.pointGRH]
  exact Prf.iffAll (equivalence _ _)

theorem erh_iff : Prf PRAAx [] (Fm.iff RiemannIPRA.ERH ERH) :=
  Prf.iffAll (Prf.iffAll (Prf.iffAll (Prf.iffAll (equivalence excess (four (var 3) (var 2) (var 1) (var 0))))))

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA.ProductCertificate
