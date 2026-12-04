import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthIrreducibleSearch
import IPRADerivations.Foundations.NumeralPrimes

/-!
# Accept a monic word from its proper-degree tests in iPRA

The original packet already reads each individual test of an
accepted word. The converse packages the tests back into the
acceptance bit without using a standard-model field argument.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthIrreducibleCertificate

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open HeckeColengthIrreducibleSearch (monicIrreducibleBit)

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- A proof that every bounded proper-degree divisor test is zero
makes the actual packet accept the monic word. The innermost
variable is the candidate lower word and the earlier variable
is the candidate degree minus one. -/
theorem monic_irreducible_word_of_no_proper_divisor (p d W : PTm k)
    (hd : Γ ⊢[PRAAx] le one d)
    (tests :
      let Δ := lt (var 0) (Syn.shift (monus d one)) :: Γ.map Fm.shift
      let p' := Syn.shift (Syn.shift p)
      let d' := Syn.shift (Syn.shift d)
      let W' := Syn.shift (Syn.shift W)
      let a := Syn.shift (var 0 : PTm (k+1)) + num 1
      (lt (var 0) (pw p' a) :: Δ.map Fm.shift) ⊢[PRAAx]
        app PacketPolynomial.divides (five p' a (var 0) d' W') ≐ zero) :
    Γ ⊢[PRAAx] monicIrreducibleBit p d W ≐ one := by
  let args := three p d W
  let Δ := lt (var 0) (Syn.shift (monus d one)) :: Γ.map Fm.shift
  let args' : Fin 3 → PTm (k+1) := fun i ↦ Syn.shift (args i)
  let row : Fin 4 → PTm (k+1) := Fin.cases (var 0) args'
  have inner : Δ ⊢[PRAAx]
      aggAt .everyBit irrInner (pw (Syn.shift p) (var 0+num 1)) row ≐ one := by
    apply all_intro irrInner row (pw (Syn.shift p) (var 0+num 1))
    have bit := eqBit_of_eq tests
    let Ξ := lt (var 0) (Syn.shift (pw (Syn.shift p) (var 0+num 1))) :: Δ.map Fm.shift
    have read := readIrrInner (Γ := Ξ) (var 0) (Syn.shift (var 0 : PTm (k+1)))
      (fun i ↦ Syn.shift (args' i))
    have shiftedRow : (fun i ↦ Syn.shift (row i)) =
        Fin.cases (Syn.shift (var 0 : PTm (k+1))) (fun i ↦ Syn.shift (args' i)) := by
      funext i
      refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl
    have positive : Ξ ⊢[PRAAx] le one
        (bodyAt irrInner (var 0) (Fin.cases (Syn.shift (var 0 : PTm (k+1))) (fun i ↦ Syn.shift (args' i)))) := by
      refine le_congr (.eqRefl _) read.eqSymm (one_le_of_eq_one ?_)
      simpa only [args, args', Ξ, Δ, pw, zbit, Syn.shift, subst_ap2, PTm.subst_add,
        LeanProofs.IPRA.Foundations.NumeralPrimes.subst_num,
        show three p d W 0 = p from rfl, show three p d W 1 = d from rfl,
        show three p d W 2 = W from rfl, show (num 0 : PTm (k+1+1)) = zero from rfl] using bit
    exact cast (congrArg (fun w : Fin 4 → PTm (k+1+1) ↦
      Ξ ⊢[PRAAx] le one (bodyAt irrInner (var 0) w)) shiftedRow.symm) positive
  have outer : Γ ⊢[PRAAx] aggAt .everyBit irrOuter (monus d one) args ≐ one := by
    apply all_intro irrOuter args (monus d one)
    have read := readIrrOuter (Γ := Δ) (var 0) args'
    exact le_congr (.eqRefl _) read.eqSymm (one_le_of_eq_one inner)
  exact (readIrred args).eqTrans ((congrMul (leBit_of_le hd) outer).eqTrans (one_mul one))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthIrreducibleCertificate
