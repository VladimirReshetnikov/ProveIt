import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.LiteralRatioAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.PrimePowerComparatorTailBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.SieveConductor

/-!
# Pay the two higher-layer errors at the report's original allowance

All inequalities in this file are object-level derivations. To use the
closed transfer, provide comparator envelopes and raw bounds as open
iPRA derivations on the original two inputs.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LiteralRatioBudget

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.PTm (pred)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LiteralRatioAlgebra
open PrimePowerCutoffTable (cutoffTable retainedCount)
open PrimePowerComparator (comparatorProduct)
open PrimePowerComparatorSplit (cutoff_comparator_split comparator_ge_first_layer)
open PrimePowerComparatorTailBounds (comparator_higher_le_dyadic)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def packetTailCost (m y : PTm k) : PTm k := succ (blog y)*m*blog y*succ (isqrt y)

def comparatorPrice (d t : PTm k) : PTm k :=
  let n := cutoffTm t
  let L := succ (blog (num 2*n))
  num 45501 * degreeTm d * succ (isqrt n) * (L*L)  + num 2

private theorem fourth_price {m : PTm k} (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le (num 16*m) ((m+num 1)*(m+num 1)*(m+num 1)*(m+num 1)) := by
  let p := pred m
  have e : Γ ⊢[PRAAx] m ≐ p + num 1 :=
    (Common.pos_of_one_le hm).eqTrans (succ_eq_add_one p)
  have e' : Γ ⊢[PRAAx] m+num 1 ≐ p+num 2 :=
    (congrAdd e (.eqRefl _)).eqTrans (by ipra_ring)
  have h : Γ ⊢[PRAAx] le (num 16*(p+num 1))
      ((p+num 2)*(p+num 2)*(p+num 2)*(p+num 2)) := by
    ipra_le 𝔞 p ^ 4 + 8 * 𝔞 p ^ 3 + 24 * 𝔞 p ^ 2 + 16 * 𝔞 p
  exact le_congr (congrMul (.eqRefl _) e).eqSymm
    (congrMul (congrMul (congrMul e' e') e') e').eqSymm h

private theorem tail_bound {m y X r : PTm k}
    (hy : Γ ⊢[PRAAx] le y X) (hr : Γ ⊢[PRAAx] le (succ (isqrt y)) r) :
    let L := succ (blog X)
    Γ ⊢[PRAAx] le (packetTailCost m y) ((m*(L*L))*r) := by
  let L := succ (blog X)
  have lb := blog_mono hy
  have a : Γ ⊢[PRAAx] le (succ (blog y)) L := Order.succ_le_succ lb
  have b : Γ ⊢[PRAAx] le (blog y) L := le_trans lb (le_succ_self _)
  have h := Common.mul_le_mul (Common.mul_le_mul (mul_le_mul_right m a) b) hr
  have swap : Γ ⊢[PRAAx] L*m*L*r ≐ (m*(L*L))*r := by ipra_ring
  exact le_congr (.eqRefl _) swap h

/-- The comparator's raw allowance and both higher-layer charges fit the
price in the compiled GRH sentence at the original cutoffs. -/
theorem comparator_and_tail_price (d t : PTm k) :
    let n := cutoffTm t
    let L := packetTailCost (degreeTm d) n
    let H := packetTailCost (degreeTm d) (num 2*n)
    Γ ⊢[PRAAx] le (comparatorPrice d t+(L+L)+H) (isqrt n * budgetTm d t) := by
  let m := degreeTm d
  let n := cutoffTm t
  let X := num 2*n
  let s := isqrt n
  let b := succ (blog X)
  let W := m*(b*b)
  let L := packetTailCost m n
  let H := packetTailCost m X
  have hs : Γ ⊢[PRAAx] le (num 10) s := by
    refine Isqrt.le_of_sq_le ?_
    change Γ ⊢[PRAAx] le (num 10*num 10) (t+num 100)
    ipra_le 𝔞 t
  have hm : Γ ⊢[PRAAx] le one m := degree_one_le d
  have hW : Γ ⊢[PRAAx] le one W :=
    Common.one_le_mul _ _ hm (Common.one_le_mul _ _ (Common.one_le_succ _) (Common.one_le_succ _))
  have nx : Γ ⊢[PRAAx] le n X := by
    dsimp only [X]
    ipra_le 𝔞 n
  have lo : Γ ⊢[PRAAx] le L (W*succ s) := tail_bound nx (le_refl _)
  have hh : Γ ⊢[PRAAx] le (succ (isqrt X)) (num 2*succ s) := by
    dsimp only [X,s]
    ipra_le sl (root_double_le (Γ := Γ) n)
  have hi : Γ ⊢[PRAAx] le H (W*(num 2*succ s)) := tail_bound (le_refl _) hh
  have sum : Γ ⊢[PRAAx] le (comparatorPrice d t+(L+L)+H)
      ((num 45505*succ s+num 2)*W) := by
    have form : Γ ⊢[PRAAx] comparatorPrice d t ≐ num 45501*succ s*W+num 2 := by
      dsimp only [comparatorPrice,W,s,m,n,b,X]
      ipra_ring
    have h : Γ ⊢[PRAAx] le ((num 45501*succ s*W+num 2)+(L+L)+H)
        ((num 45505*succ s+num 2)*W) := by
      ipra_le sl lo + sl lo + sl hi + 2 * sl hW
    exact le_congr (congrAdd (congrAdd form.eqSymm (.eqRefl _)) (.eqRefl _)) (.eqRefl _) h
  have scale : Γ ⊢[PRAAx] le (num 45505*succ s+num 2) (num 64000*s) := by
    ipra_le 18495 * sl hs + 139443
  have scaled := le_trans sum (mul_le_mul_right W scale)
  have price := Common.mul_le_mul
    (mul_le_mul_left (num 4000*s) (fourth_price hm)) (le_refl (b*b))
  have readPrice : Γ ⊢[PRAAx] s*budgetTm d t ≐
      (num 4000*s*((m+num 1)*(m+num 1)*(m+num 1)*(m+num 1)))*(b*b) := by
    refine (congrMul (.eqRefl s) (allowance_poly _ _)).eqTrans ?_
    dsimp only [allowPoly,n,m,b,X,s]
    ipra_ring
  exact le_trans scaled (le_congr (by dsimp only [W]; ipra_ring) readPrice.eqSymm price)

/-- The literal cutoff comparator, with its genuine bounded table. -/
abbrev comparatorAt (m y : PTm k) : PTm k :=
  comparatorProduct (cutoffTable y) m (retainedCount y)

/-- State the comparator envelope at a given cutoff in the object language. -/
abbrev comparatorEnvelope (m y : PTm k) : Fm PTm k :=
  le (firstLayer' m y) (comparatorAt m y) ⋏
    le (comparatorAt m y) (firstLayer' m y * pw (num 2) (packetTailCost m y))

/-- The two envelope inequalities for the actual comparator are derivable inside iPRA. -/
theorem comparator_envelope (m y : PTm k) (hm : Γ ⊢[PRAAx] le one m)
    (hy : Γ ⊢[PRAAx] le (num 2) y) : Γ ⊢[PRAAx] comparatorEnvelope m y := by
  have top := comparator_higher_le_dyadic m y hm (le_trans le_one_two hy)
  exact .andI (comparator_ge_first_layer m y hy)
    (le_congr (cutoff_comparator_split m y hy).eqSymm (.eqRefl _) (mul_le_mul_left _ top))

/-- The forward raw ratio for the actual comparator at the two report cutoffs. -/
abbrev comparatorForward : Fm PTm 2 :=
  let m := degreeTm (var 1)
  let y := cutoffTm (var 0)
  let A := comparatorAt m y
  let B := comparatorAt m (num 2*y)
  le (num 2*B) ((A*A)*pw (num 2) (comparatorPrice (var 1) (var 0)))

/-- The backward raw ratio for the actual comparator at the two report cutoffs. -/
abbrev comparatorBackward : Fm PTm 2 :=
  let m := degreeTm (var 1)
  let y := cutoffTm (var 0)
  let A := comparatorAt m y
  let B := comparatorAt m (num 2*y)
  le (A*A) (B*pw (num 2) (comparatorPrice (var 1) (var 0)))

/-- Transfer the comparator bounds inside any object context on the two report inputs. -/
theorem ratios_of_comparator_proofs {Δ : List (Fm PTm 2)}
    (lo : Δ ⊢[PRAAx] comparatorEnvelope (degreeTm (var 1)) (cutoffTm (var 0)))
    (hi : Δ ⊢[PRAAx] comparatorEnvelope (degreeTm (var 1)) (num 2*cutoffTm (var 0)))
    (fwd : Δ ⊢[PRAAx] comparatorForward) (bwd : Δ ⊢[PRAAx] comparatorBackward) :
    Δ ⊢[PRAAx] ratioForward ⋏ ratioBackward := by
  let m := degreeTm (var 1 : PTm 2)
  let y := cutoffTm (var 0 : PTm 2)
  have hm : Δ ⊢[PRAAx] le one m := degree_one_le _
  have a := compare_envelopes (packet_product_envelope m y hm (cutoff_two_le _)) lo
  have b := compare_envelopes (packet_product_envelope m (num 2*y) hm (double_cutoff_two_le _)) hi
  have ratios := transfer_raw_ratios a b fwd bwd
  have cap := pw_le_pw_exp (le_one_two (Γ := Δ))
    (comparator_and_tail_price (var 1) (var 0))
  exact .andI
    (le_trans ratios.andE₁ (mul_le_mul_left _ cap)) (le_trans ratios.andE₂ (mul_le_mul_left _ cap))

/-- Transfer uniform object comparator estimates and envelopes to the
closed GRH judgment. The hypotheses use the actual compiled table. -/
theorem grh_of_comparator_proofs
    (lo : ([] : List (Fm PTm 2)) ⊢[PRAAx]
      comparatorEnvelope (degreeTm (var 1)) (cutoffTm (var 0)))
    (hi : ([] : List (Fm PTm 2)) ⊢[PRAAx]
      comparatorEnvelope (degreeTm (var 1)) (num 2*cutoffTm (var 0)))
    (fwd : ([] : List (Fm PTm 2)) ⊢[PRAAx] comparatorForward)
    (bwd : ([] : List (Fm PTm 2)) ⊢[PRAAx] comparatorBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  let ratios := ratios_of_comparator_proofs lo hi fwd bwd
  grh_of_ratio_bounds ratios.andE₁ ratios.andE₂

/-- Only the two signed raw comparator ratios above both elementary
cutoffs are required for the closed GRH judgment. The comparator
envelopes and the complementary ranges are discharged in iPRA. -/
theorem grh_of_large_comparator_ratios
    (fwd : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶ comparatorForward)
    (bwd : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶ comparatorBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH := by
  let Δ := [largeRange ⋏ sieveLargeRange]
  let m := degreeTm (var 1 : PTm 2)
  let y := cutoffTm (var 0 : PTm 2)
  have hm : Δ ⊢[PRAAx] le one m := degree_one_le _
  have lo := comparator_envelope m y hm (cutoff_two_le _)
  have hi := comparator_envelope m (num 2*y) hm (double_cutoff_two_le _)
  have ranges : Δ ⊢[PRAAx] largeRange ⋏ sieveLargeRange := Prf.hyp0
  have h := ratios_of_comparator_proofs lo hi (.impE fwd.wk ranges) (.impE bwd.wk ranges)
  exact grh_of_sieve_conductor_ratio_bounds (.impI h.andE₁) (.impI h.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LiteralRatioBudget
