import IPRADerivations.Combinatorics.BinomialTheorem

/-! Integer coefficients in the beta law for the U(1,1) Bessel average.
The statements produce derivations in the underlying object calculus. -/
namespace GRHPort.BesselBeta
open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden pos_mul)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq mul_cancel)
set_option maxRecDepth 16000
variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- A binomial factor with its two branch degrees supplied, avoiding subtraction at endpoints. -/
theorem split_factorial (a b : PTm k) : Γ ⊢[PRAAx]
    fact (a+b) ≐ (fact a*fact b)*binom (a+b) a := by
  have raw := binom_eq (Γ := Γ) (le_add_right a b)
  have rest : Γ ⊢[PRAAx] fact (monus (a+b) a) ≐ fact b :=
    congrAp2 factF (add_monus' b a) (.eqRefl zero)
  exact raw.eqTrans (congrMul (congrMul (.eqRefl _) rest) (.eqRefl _))

/-- After writing d=n-2 this is precisely total squared norm one. -/
theorem beta_mass (m d : PTm k) : Γ ⊢[PRAAx]
    (succ d * binom (m+succ d) m) * (fact m * fact d) ≐ fact (m+succ d) := by
  have raw := (split_factorial (Γ := Γ) m (succ d)).eqSymm
  have hf := fact_succ (Γ := Γ) d zero
  refine (by ipra_ring : Γ ⊢[PRAAx] _ ≐
    (fact m * (fact d * succ d))*binom (m+succ d) m).eqTrans ?_
  exact (congrMul (congrMul (.eqRefl _) hf.eqSymm) (.eqRefl _)).eqTrans raw

/-- All inner terms cancel in the derivative of the binomial tail.
Here M=m+1+d and the two neighboring column numbers are m and m+1. -/
theorem adjacent (m d : PTm k) : Γ ⊢[PRAAx]
    succ m * binom (m+succ d) (succ m) ≐ succ d * binom (m+succ d) m := by
  have args : Γ ⊢[PRAAx] succ m+d ≐ m+succ d := (succ_add _ _).eqTrans (add_succ _ _).eqSymm
  have left := split_factorial (Γ := Γ) (succ m) d
  have right := split_factorial (Γ := Γ) m (succ d)
  have cb : Γ ⊢[PRAAx] binom (succ m+d) (succ m) ≐ binom (m+succ d) (succ m) :=
    LeanProofs.IPRA.Combinatorics.BinomialTheorem.congrBinom args (.eqRefl _)
  have hfl := congrAp2 (Γ := Γ) factF args (.eqRefl zero)
  refine mul_cancel (D := fact m*fact d) (pos_mul (fact_pos m) (fact_pos d)) ?_
  refine withEq left fun l => withEq right fun r => withEq cb fun h => withEq hfl fun f => ?_
  refine withEq (fact_succ (Γ := Γ) m zero) fun fm => withEq (fact_succ (Γ := Γ) d zero) fun fd => ?_
  apply deriveNat
  ipra_simps
  rw [fm,h] at l
  rw [fd] at r
  rw [f,r] at l
  linear_combination -l

abbrev normFm : Fm PTm 2 := (succ (var 1) * binom (var 0+succ (var 1)) (var 0)) *
  (fact (var 0)*fact (var 1)) ≐ fact (var 0+succ (var 1))
abbrev adjacentFm : Fm PTm 2 := succ (var 0) * binom (var 0+succ (var 1)) (succ (var 0)) ≐
  succ (var 1) * binom (var 0+succ (var 1)) (var 0)

theorem mass_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2 normFm :=
  closeUniv 2 (beta_mass _ _)
theorem cancellation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2 adjacentFm :=
  closeUniv 2 (adjacent _ _)
variable {n : ℕ} {Δ : List (Fm PTm n)}
/-- Rank of the marked source shape. -/
abbrev rankT (r k : PTm n) := two*r+k+one
abbrev dimT (r k : PTm n) := two*r*r+r+two*r*k
abbrev volumeDegree (r k : PTm n) := (r+num 3)*dimT r k

theorem degree_budget (r k : PTm n) : Δ ⊢[PRAAx] le (volumeDegree r k + two)
    (num 5 * rankT r k * rankT r k * rankT r k) := by
  let R := rankT r k
  refine le_of_eq_add (d := (r+num 3)*(two*r*r+two*r*k+num 3*r+(k+one)*(k+one))
      + (num 9*r+num 5*k)*R*R + two*(two*r+k)*(R+one)) ?_
  dsimp only [R, rankT, dimT, volumeDegree]
  ipra_ring

abbrev degreeFm : Fm PTm 2 := le (volumeDegree (var 0) (var 1)+two)
  (num 5 * rankT (var 0) (var 1) * rankT (var 0) (var 1) * rankT (var 0) (var 1))
theorem degree_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2 degreeFm :=
  closeUniv 2 (degree_budget _ _)

/-- Combined exponent inequality for the full Poincare sum. Here rho=s+3;
all actual admissible fillings satisfy this lower bound on rho. -/
abbrev spare (s : PTm n) := s + num 3
abbrev RR (s k : PTm n) := rankT (spare s) k
abbrev graphD (s k : PTm n) := volumeDegree (spare s) k
abbrev required (s k f : PTm n) :=
  (f+one)*graphD s k + (RR s k*RR s k*RR s k+num 4*RR s k*RR s k)*f+two
abbrev available (s k f : PTm n) :=
  (num 500 + num 3*f) * RR s k * RR s k * RR s k

theorem global_budget (s k f : PTm n) : Δ ⊢[PRAAx] le (required s k f) (available s k f) := by
  let r := RR s k
  let rho := spare s
  let diff := two*rho*rho+two*rho*k+num 3*rho+(k+one)*(k+one)
  let rankDiff := r*r*(s+k+one)+(rho+num 3)*diff
  refine le_of_eq_add (d := (f+one)*rankDiff + num 497*r*r*r +
    two*(two*rho+k)*(r*r+r+one) + f*r*r*(two*s+k+num 3)) ?_
  dsimp only [required,available,graphD,RR,spare,rankT,dimT,volumeDegree,r,rho,diff,rankDiff]
  ipra_ring

abbrev globalFm : Fm PTm 3 := le (required (var 0) (var 1) (var 2)) (available (var 0) (var 1) (var 2))
theorem global_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3 globalFm :=
  closeUniv 3 (global_budget _ _ _)

abbrev fourPowerRow : PTm 2 := pw (num 4) (var 0)
abbrev shellsFm : Fm PTm 1 := num 3 * ap2 (sumF fourPowerRow) (var 0) zero + one ≐
  pw (num 4) (var 0)

/-- Clears the denominator in the finite geometric shell sum of ratio 1/4. -/
theorem shell_open : ([] : List (Fm PTm 1)) ⊢[PRAAx] shellsFm := by
  unfold shellsFm
  ipra_ind [subst_ap2] 
  · have empty := sum_zero (Γ := ([] : List (Fm PTm 0))) fourPowerRow zero
    have a := pow_zero' (Γ := ([] : List (Fm PTm 0))) (num 4)
    ipra_lc natEq a * (-1) + 3 * natEq empty
  · have step := sum_succ' (Γ := [shellsFm]) fourPowerRow (var 0 : PTm 1) zero
    have s : inst2 fourPowerRow (var 0 : PTm 1) zero = pw (num 4) (var 0) := by simp [inst2,fourPowerRow]
    rw [s] at step
    have p := pow_succ' (Γ := [shellsFm]) (var 0 : PTm 1) (num 4)
    ipra_lc natEq (show [shellsFm] ⊢[PRAAx] shellsFm from Prf.hyp0) + 3 * natEq step - natEq p

theorem shell_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1 shellsFm :=
  closeUniv 1 shell_open
#print axioms global_closed
#print axioms degree_closed
#print axioms shell_closed
#print axioms mass_closed
#print axioms cancellation_closed
end GRHPort.BesselBeta
