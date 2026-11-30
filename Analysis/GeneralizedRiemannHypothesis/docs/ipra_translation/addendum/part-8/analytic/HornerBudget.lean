import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Integers

/-! One complex Horner perturbation step as a derivation in object iPRA.
A pair of (unreduced) signed integer terms witnesses the real and imaginary
parts of an error.  Their total component mass bounds the complex 1-norm. -/
namespace GRHPort.HornerBudget
open_ipra exports
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev Gaussian (n : ℕ) := ZT n × ZT n
def plus (x y : Gaussian n) : Gaussian n := (x.1+y.1, x.2+y.2)
def times (x y : Gaussian n) : Gaussian n :=
  (x.1*y.1 - x.2*y.2, x.1*y.2+x.2*y.1)
def mass (x : Gaussian n) : PTm n := x.1.pos + x.1.neg + (x.2.pos+x.2.neg)
def delta (z h d e u : Gaussian n) : Gaussian n :=
  plus (plus (times z e) (times d (plus h e))) u
def actual (z h d e u : Gaussian n) : Gaussian n := plus (times (plus z d) (plus h e)) u

theorem real_update (z h d e u : Gaussian n) : Γ ⊢[PRAAx]
    ZT.eq (actual z h d e u).1 ((plus (times z h) (delta z h d e u)).1) := by
  dsimp only [actual,delta,plus,times]
  ipra_lc

theorem imag_update (z h d e u : Gaussian n) : Γ ⊢[PRAAx]
    ZT.eq (actual z h d e u).2 ((plus (times z h) (delta z h d e u)).2) := by
  dsimp only [actual,delta,plus,times]
  ipra_lc

theorem mass_plus (x y : Gaussian n) : Γ ⊢[PRAAx]
    mass (plus x y) ≐ mass x + mass y := by
  change Γ ⊢[PRAAx] (x.1.pos+y.1.pos)+(x.1.neg+y.1.neg)+
    ((x.2.pos+y.2.pos)+(x.2.neg+y.2.neg)) ≐ _
  dsimp only [mass]
  ipra_ring

theorem mass_times (x y : Gaussian n) : Γ ⊢[PRAAx]
    mass (times x y) ≐ mass x * mass y := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases y with ⟨⟨f,g⟩,⟨h,i⟩⟩
  change Γ ⊢[PRAAx] ((a*f+b*g)+(c*i+d*h))+((a*g+b*f)+(c*h+d*i))+
     (((a*h+b*i)+(c*f+d*g))+((a*i+b*h)+(c*g+d*f))) ≐
     (a+b+(c+d))*(f+g+(h+i))
  ipra_ring

/-- The output error witness itself, with the budget used by complex Horner.
Positive common denominators may be cleared before instantiating this rule. -/
theorem perturbation_budget (z h d e u : Gaussian n) (r E U : PTm n)
    (hd : Γ ⊢[PRAAx] le (mass d) r)
    (he : Γ ⊢[PRAAx] le (mass e) E)
    (hu : Γ ⊢[PRAAx] le (mass u) U) : Γ ⊢[PRAAx]
    le (mass (delta z h d e u)) (((mass z+r)*E+r*mass h)+U) := by
  have a := Common.mul_le_mul (le_refl (Γ := Γ) (mass z)) he
  have b := Common.mul_le_mul hd (Common.add_le_add (le_refl (mass h)) he)
  have c := Common.add_le_add (Common.add_le_add a b) hu
  have m : Γ ⊢[PRAAx] mass (delta z h d e u) ≐
      mass z*mass e+mass d*(mass h+mass e)+mass u := by
    refine (mass_plus _ _).eqTrans (congrAdd ?_ (.eqRefl _))
    refine (mass_plus _ _).eqTrans (congrAdd (mass_times _ _) ?_)
    exact (mass_times _ _).eqTrans (congrMul (.eqRefl _) (mass_plus _ _))
  exact le_congr m.eqSymm (by ipra_ring) c

def normDiff (x : ZT n) : ZT n := ⟨monus x.pos x.neg, monus x.neg x.pos⟩
def normalize (w : Gaussian n) : Gaussian n := (normDiff w.1, normDiff w.2)

theorem normalize_signed (x : ZT n) : Γ ⊢[PRAAx] ZT.eq (normDiff x) x :=
  (monus_max x.pos x.neg).eqTrans (add_comm _ _)

theorem normalize_disjoint (x : ZT n) : Γ ⊢[PRAAx]
    (normDiff x).pos * (normDiff x).neg ≐ zero := monus_mul _ _

theorem normalize_mass (w : Gaussian n) : Γ ⊢[PRAAx] le (mass (normalize w)) (mass w) :=
  Common.add_le_add
    (Common.add_le_add (Common.monus_le_self _ _) (Common.monus_le_self _ _))
    (Common.add_le_add (Common.monus_le_self _ _) (Common.monus_le_self _ _))

theorem canonical_budget (z h d e u : Gaussian n) (r E U : PTm n)
    (hd : Γ ⊢[PRAAx] le (mass d) r)
    (he : Γ ⊢[PRAAx] le (mass e) E)
    (hu : Γ ⊢[PRAAx] le (mass u) U) : Γ ⊢[PRAAx]
    le (mass (normalize (delta z h d e u))) (((mass z+r)*E+r*mass h)+U) :=
  le_trans (normalize_mass _) (perturbation_budget z h d e u r E U hd he hu)

#print axioms canonical_budget
#print axioms normalize_signed
#print axioms normalize_disjoint
#print axioms real_update
#print axioms imag_update
#print axioms mass_times
#print axioms perturbation_budget
end GRHPort.HornerBudget
