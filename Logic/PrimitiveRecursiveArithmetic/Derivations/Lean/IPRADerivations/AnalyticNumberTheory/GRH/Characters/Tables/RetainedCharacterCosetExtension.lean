import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterSubgroupLift
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterCoset

/-! Extend the old exponent table to the translated subgroup using
the computed canonical coset representatives. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterCosetExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open RawExponentTableProgram (totientT subst_totientT)
open RetainedCyclicCharacter (unitPower subst_unitPower)
open RetainedCharacterSubgroupReturn (member productClosed quotientClosed product_at member_multiples
  power_add firstReturn subst_firstReturn first_return_member)
open RetainedCharacterSubgroupLift (exponentLaw exponent_at_product exponent_at_multiples first_return_exponent_lift)
open RetainedCharacterCoset (translate representative subst_representative index subst_index index_congr index_at_translate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def generatorExponent (f t : PTm 2) (q u H W : PTm n) : PTm n :=
  let k := firstReturn f q u H
  quo (inst2 t (unitPower q u k) W) k

ipra_subst generatorExponent [quo,subst_firstReturn,subst_unitPower,subst_inst2]

/-- The literal new exponent reads the old table at the computed
representative, then adds the contribution of the adjoining unit. -/
def extendedExponent (f t : PTm 2) (q u H W x : PTm n) : PTm n :=
  let i := index f q u H x
  rem (inst2 t (representative q u x i) W+i*generatorExponent f t q u H W) (totientT q)

ipra_subst extendedExponent [rem,subst_index,subst_representative,subst_inst2,subst_generatorExponent,subst_totientT]

/-- The computed extension evaluates any translate with its original
exponent, even when that exponent exceeds the canonical range. -/
theorem extended_exponent_at_translate (f t : PTm 2) (q u H W a i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hid : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hc : Γ ⊢[PRAAx] quotientClosed f q H)
    (hz : Γ ⊢[PRAAx] inst2 t (rem one q) W ≐ zero) (hl : Γ ⊢[PRAAx] exponentLaw f t q H W)
    (hb : Γ ⊢[PRAAx] lt (inst2 t (unitPower q u (firstReturn f q u H)) W) (totientT q))
    (ha : Γ ⊢[PRAAx] member f H a) :
    Γ ⊢[PRAAx] extendedExponent f t q u H W (translate q u a i) ≐
      rem (inst2 t a W+i*generatorExponent f t q u H W) (totientT q) := by
  let h := totientT q
  let k := firstReturn f q u H
  let x := translate q u a i
  let j := rem i k
  let b := quo i k
  let d := k*b
  let w := generatorExponent f t q u H W
  let A := inst2 t a W
  have hpos := phi_pos hq
  have read := index_at_translate f q u H a i hq hu hid hp hc ha
  have indexRead : Γ ⊢[PRAAx] index f q u H x ≐ j := read.andE₁
  have rep : Γ ⊢[PRAAx] representative q u x (index f q u H x) ≐ representative q u x j := by
    ipra_congr (representative (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl q,.eqRefl u,.eqRefl x,indexRead] using [subst_representative]
  have start : Γ ⊢[PRAAx] extendedExponent f t q u H W x ≐ rem (inst2 t (translate q u a d) W+j*w) h :=
    congrAp2 remF (congrAdd (congrInst2 t (rep.eqTrans read.andE₂.andE₁) (.eqRefl W))
      (congrMul indexRead (.eqRefl w))) (.eqRefl h)
  have hk := first_return_member f q u H hq hu hid
  have hd : Γ ⊢[PRAAx] member f H (unitPower q u d) := member_multiples f q u H k b hq hid hp hk
  have lift : Γ ⊢[PRAAx] k*w ≐ inst2 t (unitPower q u k) W :=
    (first_return_exponent_lift f t q u H W hq hu hid hp hc hz hl hb).andE₂
  have along : Γ ⊢[PRAAx] inst2 t (unitPower q u d) W ≐ rem (b*inst2 t (unitPower q u k) W) h :=
    exponent_at_multiples f t q u H W k b hq hid hp hk hz hl
  have scaled : Γ ⊢[PRAAx] rem (inst2 t (unitPower q u d) W) h ≐ rem (d*w) h :=
    ((congrAp2 remF along (.eqRefl h)).eqTrans (Division.rem_idempotent (x := b*inst2 t (unitPower q u k) W) hpos)).eqTrans
      (congrAp2 remF (by
        have ew : Γ ⊢[PRAAx] b*(k*w) ≐ b*inst2 t (unitPower q u k) W := congrMul (.eqRefl b) lift
        dsimp only [d]
        ipra_lc - natEq ew) (.eqRefl h))
  have oldRead : Γ ⊢[PRAAx] inst2 t (translate q u a d) W ≐ rem (A+d*w) h :=
    (exponent_at_product f t q H W a (unitPower q u d) hl ha hd).eqTrans
      (rem_add_congr hpos (.eqRefl (rem A h)) scaled)
  have kpos : Γ ⊢[PRAAx] k ≐ succ (pred k) := Common.succ_pos _
  have divided : Γ ⊢[PRAAx] i ≐ d+j := (div_mod_at (x := i) kpos).andE₁
  have total : Γ ⊢[PRAAx] A+d*w+j*w ≐ A+i*w := by
    ipra_lc - 𝔞 w * natEq divided
  exact start.eqTrans ((rem_add_congr hpos
    ((congrAp2 remF oldRead (.eqRefl h)).eqTrans (Division.rem_idempotent (x := A+d*w) hpos))
    (.eqRefl (rem (j*w) h))).eqTrans (congrAp2 remF total (.eqRefl h)))

theorem extended_exponent_congr (f t : PTm 2) (q u H W : PTm n) {x y : PTm n}
    (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] extendedExponent f t q u H W x ≐ extendedExponent f t q u H W y := by
  have i := index_congr f q u H h
  have r : Γ ⊢[PRAAx] representative q u x (index f q u H x) ≐ representative q u y (index f q u H y) := by
    ipra_congr (representative (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl q,.eqRefl u,h,i] using [subst_representative]
  exact congrAp2 remF (congrAdd (congrInst2 t r (.eqRefl W)) (congrMul i (.eqRefl _))) (.eqRefl _)

/-- Multiplying residues given by two translates combines their old
subgroup factors and adds their translating exponents. -/
theorem translate_product (q u a b i j : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] rem (translate q u a i*translate q u b j) q ≐ translate q u (rem (a*b) q) (i+j) := by
  let A := unitPower q u i
  let B := unitPower q u j
  have old : Γ ⊢[PRAAx] rem (a*b) q ≐ rem (rem (a*b) q) q :=
    (Division.rem_idempotent (x := a*b) hq).eqSymm
  have exponents : Γ ⊢[PRAAx] rem (A*B) q ≐ rem (unitPower q u (i+j)) q :=
    (power_add q u i j hq).eqSymm.eqTrans (Division.rem_idempotent (x := pw u (i+j)) hq).eqSymm
  exact (rem_mul_congr_both hq (Division.rem_idempotent (x := a*A) hq) (Division.rem_idempotent (x := b*B) hq)).eqTrans
    ((congrAp2 remF (by ipra_ring) (.eqRefl q)).eqTrans (rem_mul_congr_both hq old exponents))

/-- The actual computed extended exponent respects multiplication on
the entire translated subgroup. -/
theorem extended_exponent_mul_at_translates (f t : PTm 2) (q u H W a b i j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hid : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hc : Γ ⊢[PRAAx] quotientClosed f q H)
    (hz : Γ ⊢[PRAAx] inst2 t (rem one q) W ≐ zero) (hl : Γ ⊢[PRAAx] exponentLaw f t q H W)
    (hf : Γ ⊢[PRAAx] lt (inst2 t (unitPower q u (firstReturn f q u H)) W) (totientT q))
    (ha : Γ ⊢[PRAAx] member f H a) (hb : Γ ⊢[PRAAx] member f H b) :
    let x := translate q u a i
    let y := translate q u b j
    Γ ⊢[PRAAx] extendedExponent f t q u H W (rem (x*y) q) ≐
      rem (extendedExponent f t q u H W x+extendedExponent f t q u H W y) (totientT q) := by
  let x := translate q u a i
  let y := translate q u b j
  let h := totientT q
  let w := generatorExponent f t q u H W
  let A := inst2 t a W
  let B := inst2 t b W
  let c := rem (a*b) q
  let z := translate q u c (i+j)
  have hpos := phi_pos hq
  have xRead := extended_exponent_at_translate f t q u H W a i hq hu hid hp hc hz hl hf ha
  have yRead := extended_exponent_at_translate f t q u H W b j hq hu hid hp hc hz hl hf hb
  have zRead := extended_exponent_at_translate f t q u H W c (i+j) hq hu hid hp hc hz hl hf
    (product_at f q H a b hp ha hb)
  have mulRead : Γ ⊢[PRAAx] rem (x*y) q ≐ z := translate_product q u a b i j hq
  have bodyRead := extended_exponent_congr f t q u H W mulRead
  have middle : Γ ⊢[PRAAx] rem (inst2 t c W) h ≐ rem (A+B) h :=
    (congrAp2 remF (exponent_at_product f t q H W a b hl ha hb) (.eqRefl h)).eqTrans
      (Division.rem_idempotent (x := A+B) hpos)
  have balance : Γ ⊢[PRAAx] (A+B)+(i+j)*w ≐ (A+i*w)+(B+j*w) := by ipra_ring
  have xRem : Γ ⊢[PRAAx] rem (A+i*w) h ≐ rem (extendedExponent f t q u H W x) h :=
    (Division.rem_idempotent (x := A+i*w) hpos).eqSymm.eqTrans (congrAp2 remF xRead.eqSymm (.eqRefl h))
  have yRem : Γ ⊢[PRAAx] rem (B+j*w) h ≐ rem (extendedExponent f t q u H W y) h :=
    (Division.rem_idempotent (x := B+j*w) hpos).eqSymm.eqTrans (congrAp2 remF yRead.eqSymm (.eqRefl h))
  exact bodyRead.eqTrans (zRead.eqTrans ((rem_add_congr hpos middle (.eqRefl _)).eqTrans
    ((congrAp2 remF balance (.eqRefl h)).eqTrans (rem_add_congr hpos xRem yRem))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterCosetExtension
