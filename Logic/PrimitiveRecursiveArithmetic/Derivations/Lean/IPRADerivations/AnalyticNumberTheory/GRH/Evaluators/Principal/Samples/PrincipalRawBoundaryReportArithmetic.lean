import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedGridResolutionTerm
import IPRADerivations.Core.Division

/-! # The aligned initial cutoff and the original principal boundary budget -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawBoundaryReportArithmetic

open_ipra
open CountedGridResolutionTerm (majorantT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def initialBlocks (q H : PTm n) : PTm n := succ (quo (num 10*(H+num 3)) q)
ipra_subst initialBlocks

/-- The starting prefix is a positive whole number of periods, at most one
period beyond the ten-radius cutoff used in the literal pole estimate. -/
theorem initial_alignment (q H : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let V := initialBlocks q H
    Γ ⊢[PRAAx] le one V ⋏ le (num 10*(H+num 3)) (q*V) ⋏
      le (q*V) (num 10*(H+num 3)+q) := by
  let X := num 10*(H+num 3)
  let Q := quo X q
  let r := rem X q
  let V := initialBlocks q H
  have div := div_mod_at (Γ := Γ) (x := X) (Common.pos_of_one_le hq)
  have lower : Γ ⊢[PRAAx] le X (q*V) := by
    have ub : Γ ⊢[PRAAx] le r q := le_trans (le_succ_self r) div.andE₂
    exact le_congr div.andE₁.eqSymm (by dsimp only [V,initialBlocks,Q,X]; ipra_ring)
      (add_le_add_left (q*Q) ub)
  have upper : Γ ⊢[PRAAx] le (q*V) (X+q) := by
    have p : Γ ⊢[PRAAx] le (q*Q) X := le_congr (.eqRefl _) div.andE₁.eqSymm (le_add_right _ _)
    exact le_congr (by dsimp only [V,initialBlocks,Q,X]; ipra_ring) (.eqRefl _)
      (add_le_add_right q p)
  exact .andI (Common.one_le_succ Q) (.andI lower upper)

/-- The period count itself is within the unscaled start budget. -/
theorem initial_blocks_le (q H : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (initialBlocks q H) (succ (num 10*(H+num 3))) := by
  let X := num 10*(H+num 3)
  let Q := quo X q
  have div := div_mod_at (Γ := Γ) (x := X) (Common.pos_of_one_le hq)
  have product : Γ ⊢[PRAAx] le (q*Q) X :=
    le_congr (.eqRefl _) div.andE₁.eqSymm (le_add_right _ _)
  have embed : Γ ⊢[PRAAx] le Q (q*Q) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right Q hq)
  exact le_congr (succ_eq_add_one _).eqSymm (succ_eq_add_one _).eqSymm
    (add_le_add_right one (le_trans embed product))

/-- The sharp pole tail and the exact aligned starting prefix fit the
original report majorant, with three units left for retiming, rounding and splitting. -/
theorem report_budget (q H V E : PTm n) (hH : Γ ⊢[PRAAx] le (num 8) H)
    (hV : Γ ⊢[PRAAx] le (q*V) (num 10*(H+num 3)+q))
    (hE : Γ ⊢[PRAAx] le E (num 16*(num 5*((H+num 3)*(H+num 3))+one))) :
    Γ ⊢[PRAAx] le
      ((H+two)*(num 16*(q*(num 9*(H+two)+num 5)))+E+two*(q*V)*(H+num 3)+num 3)
      (num 256*succ q*(H*H)) := by
  let T := H+num 3
  let C := H+two
  let B := num 16*(num 5*(T*T)+one)
  let A := C*(num 16*(q*(num 9*C+num 5)))
  let P := A+B+two*(num 10*T+q)*T+num 3
  let D := monus H (num 8)
  let slack := q*(num 112*(D*D)+num 1134*D+num 1162)+
    (num 156*(D*D)+num 1896*D+num 4265)
  have U : Γ ⊢[PRAAx] le (two*(q*V)*T) (two*(num 10*T+q)*T) :=
    mul_le_mul_right T (mul_le_mul_left two hV)
  have pre : Γ ⊢[PRAAx] le (A+E+two*(q*V)*T+num 3) P := by
    dsimp only [P,B,T] at *
    ipra_le sl hE + sl U
  have balance : Γ ⊢[PRAAx] P+slack ≐ num 256*succ q*(H*H) := by
    have h := natEq (eq_add_of_le hH)
    change Groth.ι (Q.mk Γ H) = Groth.ι (Q.mk Γ (num 8+D)) at h
    dsimp only [P,A,B,C,T,slack]
    apply deriveNat
    ipra_simps
    rw [h]
    try ipra_simps
    ring
  exact le_trans pre (le_congr (.eqRefl _) balance (le_add_right _ _))

theorem report_majorant (q J : PTm n) :
    Γ ⊢[PRAAx] majorantT q J ≐ num 256*succ q*((J+num 8)*(J+num 8)) :=
  congrMul (.eqRefl _) (Common.pw_two _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawBoundaryReportArithmetic
