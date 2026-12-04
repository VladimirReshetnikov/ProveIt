import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterSubgroupReturn

/-! Canonical coset coordinates for adjoining a modular unit to a
represented subgroup. The index uses a bounded object search. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (euler_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both rem_mul_right_congr)
open RawExponentTableProgram (totientT subst_totientT)
open RetainedCyclicCharacter (unitPower subst_unitPower)
open RetainedCharacterSubgroupReturn (member subst_firstReturn member_congr productClosed quotientClosed
  product_at quotient_at power_add member_multiples firstReturn first_return_member
  first_return_divides_totient member_power_iff_first_return_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def translate (q u x j : PTm n) : PTm n := rem (x*unitPower q u j) q

ipra_subst translate [rem,subst_unitPower]

theorem translate_congr (q u : PTm n) {a b j k : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ b) (hj : Γ ⊢[PRAAx] j ≐ k) :
    Γ ⊢[PRAAx] translate q u a j ≐ translate q u b k := by
  ipra_congr (translate (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl q,.eqRefl u,ha,hj] using [subst_translate]

theorem translate_add (q u x j k : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] translate q u (translate q u x j) k ≐ translate q u x (j+k) := by
  let a := unitPower q u j
  let b := unitPower q u k
  have out : Γ ⊢[PRAAx] rem (a*b) q ≐ rem (unitPower q u (j+k)) q :=
    (power_add q u j k hq).eqSymm.eqTrans (Division.rem_idempotent (x := pw u (j+k)) hq).eqSymm
  exact (rem_mul_right_congr b hq (Division.rem_idempotent (x := x*a) hq)).eqTrans
    ((congrAp2 remF (mul_assoc x a b) (.eqRefl q)).eqTrans (rem_mul_congr_both hq (.eqRefl _) out))

theorem translate_full_order (q u x : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] translate q u x (totientT q) ≐ rem x q :=
  (rem_mul_congr_both hq (.eqRefl _)
    ((Division.rem_idempotent (x := pw u (totientT q)) hq).eqTrans (euler_at hu hq))).eqTrans
    (congrAp2 remF (Common.mul_one_right x) (.eqRefl q))

/-- Remove the indicated generator power from the given residue. -/
def representative (q u x j : PTm n) : PTm n := translate q u x (monus (totientT q) j)

ipra_subst representative [subst_translate,subst_totientT]

/-- The representative and the indicated power reconstruct that residue. -/
theorem translate_representative (q u x j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hj : Γ ⊢[PRAAx] le j (totientT q)) :
    Γ ⊢[PRAAx] translate q u (representative q u x j) j ≐ rem x q :=
  (translate_add q u x (monus (totientT q) j) j hq).eqTrans
    ((translate_congr q u (.eqRefl x) ((add_comm _ _).eqTrans (eq_add_of_le hj).eqSymm)).eqTrans
      (translate_full_order q u x hq hu))

private theorem representative_difference (q u x i j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hij : Γ ⊢[PRAAx] le i j) (hj : Γ ⊢[PRAAx] le j (totientT q)) :
    Γ ⊢[PRAAx] translate q u (representative q u x j) (monus j i) ≐ representative q u x i := by
  let h := totientT q
  have ei := eq_add_of_le (le_trans hij hj)
  have ej := eq_add_of_le hj
  have eij := eq_add_of_le hij
  have e : Γ ⊢[PRAAx] monus h j + monus j i ≐ monus h i := by
    ipra_lc natEq ei - natEq ej - natEq eij
  exact (translate_add q u x _ _ hq).eqTrans (translate_congr q u (.eqRefl x) e)

theorem k_le_totient (f : PTm 2) (q u H : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hi : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hc : Γ ⊢[PRAAx] quotientClosed f q H) :
    Γ ⊢[PRAAx] le (firstReturn f q u H) (totientT q) :=
  dvd_le' (Common.succ_pos _) (first_return_divides_totient f q u H hq hu hi hp hc) (phi_pos hq)

private theorem no_two_indices (f : PTm 2) (q u H x i j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hid : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hc : Γ ⊢[PRAAx] quotientClosed f q H)
    (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j (firstReturn f q u H))
    (hai : Γ ⊢[PRAAx] member f H (representative q u x i))
    (haj : Γ ⊢[PRAAx] member f H (representative q u x j)) : Γ ⊢[PRAAx] Fm.bot := by
  let k := firstReturn f q u H
  let r := monus j i
  have e := representative_difference q u x i j hq (le_of_lt hij)
    (le_trans (le_of_lt hj) (k_le_totient f q u H hq hu hid hp hc))
  have hr : Γ ⊢[PRAAx] member f H (unitPower q u r) :=
    quotient_at f q H _ _ hc (rem_lt' hq (pw u r)) haj (member_congr f H e.eqSymm hai)
  have hd := (member_power_iff_first_return_dvd f q u H r hq hu hid hp hc).iffMp hr
  exact le_lt_absurd _ (dvd_le' (Common.succ_pos _) hd (Common.pos_of_one_le (Common.one_le_monus_of_lt i j hij)))
    (lt_of_le_of_lt (Common.monus_le_self _ _) hj)

/-- The representative in the old subgroup has at most one index
below the first positive return. -/
theorem unique_index (f : PTm 2) (q u H x i j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hid : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hc : Γ ⊢[PRAAx] quotientClosed f q H)
    (hi : Γ ⊢[PRAAx] lt i (firstReturn f q u H)) (hj : Γ ⊢[PRAAx] lt j (firstReturn f q u H))
    (hai : Γ ⊢[PRAAx] member f H (representative q u x i))
    (haj : Γ ⊢[PRAAx] member f H (representative q u x j)) : Γ ⊢[PRAAx] i ≐ j := by
  refine .orE (lt_or_le i j) ?_ (.orE (lt_or_le j i).wk ?_ (le_antisymm Prf.hyp0 Prf.hyp1))
  · exact .botE _ (no_two_indices f q u H x i j hq.wk hu.wk hid.wk hp.wk hc.wk Prf.hyp0 hj.wk hai.wk haj.wk)
  · exact .botE _ (no_two_indices f q u H x j i hq.wk.wk hu.wk.wk hid.wk.wk hp.wk.wk hc.wk.wk
      Prf.hyp0 hi.wk.wk haj.wk.wk hai.wk.wk)

private def indexData (q u H x : PTm n) : PTm n := pairT (pairT q u) (pairT H x)

private def indexBody (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  monus one (eqb (inst2 f (representative (fstT a) (sndT a) (sndT b) (var 0)) (fstT b)) one)

/-- Compute the coset index by testing only the bounded canonical indices. -/
def index (f : PTm 2) (q u H x : PTm n) : PTm n :=
  Search.mu (indexBody f) (firstReturn f q u H) (indexData q u H x)
ipra_subst index [Search.mu,subst_ap2,indexData,subst_firstReturn]

theorem index_congr (f : PTm 2) (q u H : PTm n) {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] index f q u H x ≐ index f q u H y :=
  congrAp2 (Search.muF (indexBody f)) (.eqRefl (firstReturn f q u H))
    (congrPairT (.eqRefl _) (congrPairT (.eqRefl H) h))

private theorem index_body_at (f : PTm 2) (q u H x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (indexBody f) j (indexData q u H x) ≐
      monus one (eqb (inst2 f (representative q u x j) H) one) := by
  let a := fstT (indexData q u H x)
  let b := sndT (indexData q u H x)
  have ea : Γ ⊢[PRAAx] a ≐ pairT q u := fst_pair _ _
  have eb : Γ ⊢[PRAAx] b ≐ pairT H x := snd_pair _ _
  have eq : Γ ⊢[PRAAx] fstT a ≐ q := (congrFst ea).eqTrans (fst_pair _ _)
  have eu : Γ ⊢[PRAAx] sndT a ≐ u := (congrSnd ea).eqTrans (snd_pair _ _)
  have ex : Γ ⊢[PRAAx] sndT b ≐ x := (congrSnd eb).eqTrans (snd_pair _ _)
  have eH : Γ ⊢[PRAAx] fstT b ≐ H := (congrFst eb).eqTrans (fst_pair _ _)
  have rep : Γ ⊢[PRAAx] representative (fstT a) (sndT a) (sndT b) j ≐ representative q u x j := by
    ipra_congr (representative (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [eq,eu,ex,.eqRefl j] using [subst_representative]
  change Γ ⊢[PRAAx] Syn.subst ![j,indexData q u H x] (indexBody f) ≐ _
  simp only [indexBody,subst_inst2,subst_representative,subst_fstT,subst_sndT,PTm.subst_monus,subst_eqb,
    ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrMonus (.eqRefl _) (Common.congrEqb (congrInst2 f rep eH) (.eqRefl _))

theorem index_live_member (f : PTm 2) (q u H x : PTm n)
    (hi : Γ ⊢[PRAAx] lt (index f q u H x) (firstReturn f q u H)) :
    Γ ⊢[PRAAx] member f H (representative q u x (index f q u H x)) := by
  have spec := Search.search_spec (Γ := Γ) (f := indexBody f) (firstReturn f q u H) zero (indexData q u H x)
  exact Common.eq_of_eqb_compl_zero ((index_body_at f q u H x _).eqSymm.eqTrans (.impE spec.andE₂.andE₁ hi))

/-- The bounded search returns the supplied representative whenever
its index is in range and its residue belongs to the old subgroup. -/
theorem index_at_member (f : PTm 2) (q u H x j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hid : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hc : Γ ⊢[PRAAx] quotientClosed f q H)
    (hj : Γ ⊢[PRAAx] lt j (firstReturn f q u H))
    (hm : Γ ⊢[PRAAx] member f H (representative q u x j)) :
    Γ ⊢[PRAAx] index f q u H x ≐ j := by
  have found := Search.search_found ((index_body_at f q u H x j).eqTrans
    (Common.eqb_compl_zero_of_eq hm)) hj
  have read : Γ ⊢[PRAAx] member f H (representative q u x (index f q u H x)) :=
    Common.eq_of_eqb_compl_zero ((index_body_at f q u H x _).eqSymm.eqTrans found.andE₂.andE₁)
  exact unique_index f q u H x _ j hq hu hid hp hc found.andE₁ hj read hm

/-- A translate of an old subgroup member has the index obtained by
reducing the translating exponent by the first positive return. -/
theorem index_at_translate (f : PTm 2) (q u H a e : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hid : Γ ⊢[PRAAx] member f H (rem one q))
    (hp : Γ ⊢[PRAAx] productClosed f q H) (hc : Γ ⊢[PRAAx] quotientClosed f q H)
    (ha : Γ ⊢[PRAAx] member f H a) :
    let k := firstReturn f q u H
    let x := translate q u a e
    let j := rem e k
    Γ ⊢[PRAAx] (index f q u H x ≐ j) ⋏
      (representative q u x j ≐ translate q u a (k*quo e k)) ⋏ member f H (representative q u x j) := by
  let h := totientT q
  let k := firstReturn f q u H
  let d := k*quo e k
  let x := translate q u a e
  let j := rem e k
  have kpos : Γ ⊢[PRAAx] k ≐ succ (pred k) := Common.succ_pos _
  have div := div_mod_at (x := e) kpos
  have hj : Γ ⊢[PRAAx] le j h := le_trans (le_of_lt div.andE₂) (k_le_totient f q u H hq hu hid hp hc)
  have divided : Γ ⊢[PRAAx] e ≐ d+j := div.andE₁
  have exponent : Γ ⊢[PRAAx] e+monus h j ≐ h+d := by
    ipra_lc natEq divided - natEq (eq_add_of_le hj)
  have rep : Γ ⊢[PRAAx] representative q u x j ≐ translate q u a d :=
    (translate_add q u a e (monus h j) hq).eqTrans
      ((translate_congr q u (.eqRefl a) exponent).eqTrans
        ((translate_add q u a h d hq).eqSymm.eqTrans
          ((translate_congr q u (translate_full_order q u a hq hu) (.eqRefl d)).eqTrans
            (rem_mul_right_congr (unitPower q u d) hq (Division.rem_idempotent (x := a) hq)))))
  have hd : Γ ⊢[PRAAx] member f H (unitPower q u d) :=
    member_multiples f q u H k (quo e k) hq hid hp (first_return_member f q u H hq hu hid)
  have hm := member_congr f H rep.eqSymm (product_at f q H a _ hp ha hd)
  exact .andI (index_at_member f q u H x j hq hu hid hp hc div.andE₂ hm) (.andI rep hm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterCoset
