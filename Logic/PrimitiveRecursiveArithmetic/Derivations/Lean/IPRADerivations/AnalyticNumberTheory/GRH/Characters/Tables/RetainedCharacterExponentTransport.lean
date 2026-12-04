import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterExponentScan

/-! The stored unit update preserves old exponents and transports the
character law to every member stored by the subgroup scan. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterExponentTransport

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_right_congr)
open RawExponentTableProgram (totientT)
open RetainedCyclicCharacter (unitPower)
open RetainedCharacterSubgroupReturn (member firstReturn)
open RetainedCharacterEnlargedSubgroup (enlarged_body_at enlarged_member_iff accepted_reconstruct unit_supported_at)
open RetainedCharacterEnlargementClosure (subgroup)
open RetainedCharacterSubgroupScan (tableBody next)
open RetainedCharacterSubgroupScanInvariant (next_member_iff)
open RetainedCharacterCoset (translate index representative)
open RetainedCharacterCosetExtension (generatorExponent extendedExponent extended_exponent_at_translate
  extended_exponent_mul_at_translates extended_exponent_congr)
open RetainedCharacterSubgroupLift (exponentLaw)
open RetainedCharacterExponentScan (nextExponents next_exp_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The stored updated exponent agrees with the old one at every
old subgroup member. -/
theorem next_exp_preserves (q u H W a : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hg : Γ ⊢[PRAAx] subgroup tableBody q H)
    (hz : Γ ⊢[PRAAx] inst2 tableBody (rem one q) W ≐ zero)
    (hl : Γ ⊢[PRAAx] exponentLaw tableBody tableBody q H W)
    (hb : Γ ⊢[PRAAx] lt (inst2 tableBody (unitPower q u (firstReturn tableBody q u H)) W) (totientT q))
    (ha : Γ ⊢[PRAAx] member tableBody H a)
    (hr : Γ ⊢[PRAAx] lt (inst2 tableBody a W) (totientT q)) :
    Γ ⊢[PRAAx] inst2 tableBody a (nextExponents q u H W) ≐ inst2 tableBody a W := by
  have hql := (unit_supported_at tableBody q H a hg.andE₂.andE₁ ha).andE₁
  have root : Γ ⊢[PRAAx] rem (unitPower q u zero) q ≐ rem one q :=
    (Division.rem_idempotent (x := pw u zero) hq).eqTrans (congrAp2 remF (pw_zero u) (.eqRefl q))
  have atZero : Γ ⊢[PRAAx] translate q u a zero ≐ a :=
    (congrAp2 remF (mul_comm a (unitPower q u zero)) (.eqRefl q)).eqTrans
      ((rem_mul_right_congr a hq root).eqTrans
        ((congrAp2 remF (one_mul a) (.eqRefl q)).eqTrans (rem_small hq hql)))
  have read := extended_exponent_at_translate tableBody tableBody q u H W a zero hq hu
    hg.andE₁ hg.andE₂.andE₂.andE₁ hg.andE₂.andE₂.andE₂ hz hl hb ha
  have remove : Γ ⊢[PRAAx] rem (inst2 tableBody a W+zero*generatorExponent tableBody tableBody q u H W)
      (totientT q) ≐ inst2 tableBody a W :=
    (congrAp2 remF ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans (add_zero _)) (.eqRefl _)).eqTrans
      (rem_small (phi_pos hq) hr)
  exact (next_exp_at q u H W a hql).eqTrans
    ((extended_exponent_congr tableBody tableBody q u H W atZero.eqSymm).eqTrans (read.eqTrans remove))

/-- The stored update obeys the original-order character law for any
two members of the actual newly stored subgroup. -/
theorem next_exp_product (q u H W a b : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hg : Γ ⊢[PRAAx] subgroup tableBody q H)
    (hz : Γ ⊢[PRAAx] inst2 tableBody (rem one q) W ≐ zero)
    (hl : Γ ⊢[PRAAx] exponentLaw tableBody tableBody q H W)
    (hb : Γ ⊢[PRAAx] lt (inst2 tableBody (unitPower q u (firstReturn tableBody q u H)) W) (totientT q))
    (ha : Γ ⊢[PRAAx] member tableBody (next q u H) a)
    (hd : Γ ⊢[PRAAx] member tableBody (next q u H) b) :
    let V := nextExponents q u H W
    Γ ⊢[PRAAx] inst2 tableBody (rem (a*b) q) V ≐
      rem (inst2 tableBody a V+inst2 tableBody b V) (totientT q) := by
  let V := nextExponents q u H W
  let h := totientT q
  let i := index tableBody q u H a
  let j := index tableBody q u H b
  let x := representative q u a i
  let y := representative q u b j
  let X := translate q u x i
  let Y := translate q u y j
  let expr := extendedExponent tableBody tableBody q u H W
  have aa := (enlarged_member_iff tableBody q u H a).iffMp ((next_member_iff q u H a).iffMp ha)
  have ab := (enlarged_member_iff tableBody q u H b).iffMp ((next_member_iff q u H b).iffMp hd)
  have ra := accepted_reconstruct tableBody q u H a hq hu hg.andE₁ hg.andE₂.andE₂.andE₁ hg.andE₂.andE₂.andE₂ aa
  have rb := accepted_reconstruct tableBody q u H b hq hu hg.andE₁ hg.andE₂.andE₂.andE₁ hg.andE₂.andE₂.andE₂ ab
  have ax : Γ ⊢[PRAAx] X ≐ a := ra.andE₂
  have by' : Γ ⊢[PRAAx] Y ≐ b := rb.andE₂
  have product : Γ ⊢[PRAAx] expr (rem (X*Y) q) ≐ rem (expr X+expr Y) h :=
    extended_exponent_mul_at_translates tableBody tableBody q u H W x y i j hq hu
      hg.andE₁ hg.andE₂.andE₂.andE₁ hg.andE₂.andE₂.andE₂ hz hl hb ra.andE₁ rb.andE₁
  have lhs : Γ ⊢[PRAAx] expr (rem (a*b) q) ≐ expr (rem (X*Y) q) :=
    extended_exponent_congr tableBody tableBody q u H W
      (congrAp2 remF (congrMul ax.eqSymm by'.eqSymm) (.eqRefl q))
  have xa : Γ ⊢[PRAAx] expr X ≐ inst2 tableBody a V :=
    (extended_exponent_congr tableBody tableBody q u H W ax).eqTrans (next_exp_at q u H W a aa.andE₁).eqSymm
  have yb : Γ ⊢[PRAAx] expr Y ≐ inst2 tableBody b V :=
    (extended_exponent_congr tableBody tableBody q u H W by').eqTrans (next_exp_at q u H W b ab.andE₁).eqSymm
  exact (next_exp_at q u H W (rem (a*b) q) (rem_lt' hq (a*b))).eqTrans
    (lhs.eqTrans (product.eqTrans (congrAp2 remF (congrAdd xa yb) (.eqRefl h))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterExponentTransport
