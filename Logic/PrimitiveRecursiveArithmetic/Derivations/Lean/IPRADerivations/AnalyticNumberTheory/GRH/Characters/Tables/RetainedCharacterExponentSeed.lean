import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterExponentCheck

/-! The concrete cyclic exponent seed satisfies its checked character
laws and separates the distinguished nonidentity unit. -/

set_option autoImplicit false
set_option maxHeartbeats 595000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterExponentSeed

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open RawExponentTableProgram (totientT)
open RetainedCyclicCharacter (unitPower exponent subst_exponent exponent_at_power exponent_mul_at_powers
  exponent_at_nonidentity)
open RetainedCharacterSubgroupReturn (member)
open RetainedCharacterCoset (index)
open RetainedCharacterSubgroupScan (tableBody next subst_next next_length table_member_range)
open RetainedCharacterCyclicSeed (identityTable subst_identityTable cyclicTable cyclic_member_read)
open RetainedCharacterSubgroupLift (exponentLaw)
open RetainedCharacterExponentScan (seedExponents subst_seedExponents seed_at)
open RetainedCharacterExponentCheck (exponentBound invariant expCheck exp_check_of_invariant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cyclic_exp_congr (q u : PTm n) {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] exponent q u x ≐ exponent q u y := by
  ipra_congr (exponent (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl q,.eqRefl u,h] using [subst_exponent]

private theorem subst_cyclicTable {m : ℕ} (σ : Fin n → PTm m) (q u : PTm n) :
    Syn.subst σ (cyclicTable q u) = cyclicTable (Syn.subst σ q) (Syn.subst σ u) := by
  simp only [cyclicTable,subst_next,subst_identityTable]

private theorem cyclic_width (q u : PTm n) :
    Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.SequenceComposition.length (cyclicTable q u) ≐ q :=
  next_length q u (identityTable q)

private theorem seed_member_range (q u a : PTm n) (h : Γ ⊢[PRAAx] member tableBody (cyclicTable q u) a) :
    Γ ⊢[PRAAx] lt a q :=
  lt_congr (.eqRefl _) (cyclic_width q u) (table_member_range (cyclicTable q u) a h)

private theorem seed_bound_at (q u a : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (ha : Γ ⊢[PRAAx] member tableBody (cyclicTable q u) a) :
    Γ ⊢[PRAAx] lt (inst2 tableBody a (seedExponents q u)) (totientT q) := by
  let i := index tableBody q u (identityTable q) a
  have e := cyclic_member_read q u a hq hu ha
  have read := (seed_at q u a (seed_member_range q u a ha)).eqTrans
    ((cyclic_exp_congr q u e.eqSymm).eqTrans (exponent_at_power q u i hq hu))
  exact lt_congr read.eqSymm (.eqRefl _) (rem_lt' (phi_pos hq) _)

private theorem seed_product_at (q u a b : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (ha : Γ ⊢[PRAAx] member tableBody (cyclicTable q u) a)
    (hb : Γ ⊢[PRAAx] member tableBody (cyclicTable q u) b) :
    let W := seedExponents q u
    Γ ⊢[PRAAx] inst2 tableBody (rem (a*b) q) W ≐
      rem (inst2 tableBody a W+inst2 tableBody b W) (totientT q) := by
  let i := index tableBody q u (identityTable q) a
  let j := index tableBody q u (identityTable q) b
  let W := seedExponents q u
  have pa : Γ ⊢[PRAAx] unitPower q u i ≐ a := cyclic_member_read q u a hq hu ha
  have pb : Γ ⊢[PRAAx] unitPower q u j ≐ b := cyclic_member_read q u b hq hu hb
  have head := (seed_at q u _ (rem_lt' hq (a*b))).eqTrans
    (cyclic_exp_congr q u (congrAp2 remF (congrMul pa.eqSymm pb.eqSymm) (.eqRefl q)))
  have tailA : Γ ⊢[PRAAx] exponent q u (unitPower q u i) ≐ inst2 tableBody a W :=
    (cyclic_exp_congr q u pa).eqTrans (seed_at q u a (seed_member_range q u a ha)).eqSymm
  have tailB : Γ ⊢[PRAAx] exponent q u (unitPower q u j) ≐ inst2 tableBody b W :=
    (cyclic_exp_congr q u pb).eqTrans (seed_at q u b (seed_member_range q u b hb)).eqSymm
  exact head.eqTrans ((exponent_mul_at_powers q u i j hq hu).eqTrans
    (congrAp2 remF (congrAdd tailA tailB) (.eqRefl _)))

/-- The finite cyclic seed proves the exponent invariant without
caller-supplied character data. -/
theorem seed_invariant (q u : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] invariant q (cyclicTable q u) (seedExponents q u) := by
  let H := cyclicTable q u
  let W := seedExponents q u
  have ez : Γ ⊢[PRAAx] unitPower q u zero ≐ rem one q := congrAp2 remF (pw_zero u) (.eqRefl q)
  have atId : Γ ⊢[PRAAx] inst2 tableBody (rem one q) W ≐ zero :=
    (seed_at q u (rem one q) (rem_lt' hq one)).eqTrans
      ((cyclic_exp_congr q u ez.eqSymm).eqTrans ((exponent_at_power q u zero hq hu).eqTrans
        ((congrAp2 remF (mul_zero _) (.eqRefl _)).eqTrans (rem_zero _))))
  have bound : Γ ⊢[PRAAx] exponentBound q H W := by
    refine .allI (.impI ?_)
    let q' := Syn.shift q
    let u' := Syn.shift u
    let a : PTm (n+1) := var 0
    let Δ := member tableBody (cyclicTable q' u') a :: Γ.map Fm.shift
    have ha : Δ ⊢[PRAAx] member tableBody (cyclicTable q' u') a := Prf.hyp0
    have out := seed_bound_at q' u' a (Common.pos_shift hq).wk (Gcd.shift_coprime hu).wk ha
    change (member tableBody (Syn.shift H) a :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (inst2 tableBody a (Syn.shift W)) (totientT q')
    simpa only [Δ,q',u',H,W,Syn.shift,subst_cyclicTable,subst_seedExponents] using out
  have law : Γ ⊢[PRAAx] exponentLaw tableBody tableBody q H W := by
    refine .allI (.allI (.impI ?_))
    let sh := fun x : PTm n => Syn.shift (Syn.shift x)
    let q' := sh q
    let u' := sh u
    let a : PTm (n+2) := var 1
    let b : PTm (n+2) := var 0
    let H' := cyclicTable q' u'
    let Δ := (member tableBody H' a ⋏ member tableBody H' b) :: (Γ.map Fm.shift).map Fm.shift
    have pair : Δ ⊢[PRAAx] member tableBody H' a ⋏ member tableBody H' b := Prf.hyp0
    have out := seed_product_at q' u' a b (Common.pos_shift (Common.pos_shift hq)).wk
      (Gcd.shift_coprime (Gcd.shift_coprime hu)).wk pair.andE₁ pair.andE₂
    change ((member tableBody (sh H) a ⋏ member tableBody (sh H) b) :: (Γ.map Fm.shift).map Fm.shift)
      ⊢[PRAAx] inst2 tableBody (rem (a*b) q') (sh W) ≐
        rem (inst2 tableBody a (sh W)+inst2 tableBody b (sh W)) (totientT q')
    simpa only [Δ,H',q',u',H,W,sh,Syn.shift,subst_cyclicTable,subst_seedExponents] using out
  exact .andI atId (.andI bound law)

theorem seed_exp_check (q u : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] expCheck q (cyclicTable q u) (seedExponents q u) ≐ one :=
  exp_check_of_invariant q _ _ (seed_invariant q u hq hu)

/-- The stored exponent on the generator is strictly nonzero and in range. -/
theorem seed_separates (q u : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (hne : Γ ⊢[PRAAx] neg (rem u q ≐ rem one q)) :
    let e := inst2 tableBody (rem u q) (seedExponents q u)
    Γ ⊢[PRAAx] le one e ⋏ lt e (totientT q) := by
  have eq := seed_at q u (rem u q) (rem_lt' hq u)
  have bounds := exponent_at_nonidentity q u hq hu hne
  exact .andI (le_congr (.eqRefl _) eq.eqSymm bounds.andE₁) (lt_congr eq.eqSymm (.eqRefl _) bounds.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterExponentSeed
