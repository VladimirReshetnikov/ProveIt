import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.PrimePowerComparatorSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.HigherBound
import IPRADerivations.Core.ProdLemmas

/-!
# Object bounds on the higher cells of the grouped comparator

The original prime-power scanner rejects cells above the binary
exponent bound and rejects every exponent from two on above the
integer square root. Each accepted cell is bounded by the cutoff
raised to the original modulus.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerComparatorTailBounds

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open PrimePowerCutoffTable (comparatorScanBody comparatorCell comparator_cell_cases)
open PrimePowerComparator (gcdFactor)
open PrimePowerComparatorSplit (comparatorRowData comparatorHigherRow comparatorHigherBody
  comparatorHigher comparator_higher_body_at)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel (meet meet_left meet_right meet_le_right)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- An accepted power with base at least two cannot exceed the binary
logarithmic exponent cutoff. -/
theorem exponent_le_blog {p j y : PTm n}
    (hp : Γ ⊢[PRAAx] le two p) (hpow : Γ ⊢[PRAAx] le (pw p j) y) :
    Γ ⊢[PRAAx] le j (blog y) :=
  le_of_pw_two_lt_succ (lt_of_le_of_lt (le_trans (pw_le_pw j hp) hpow) (lt_blog_all y))

/-- The exact gcd weight cannot exceed the positive modulus. -/
theorem gcd_weight_le (m a : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le (gcd m (monus a one)) m := by
  let w := gcd m (monus a one)
  refine .orE (zero_or_succ w) (Common.le_of_eq_zero Prf.hyp0) ?_
  have hw : ((w ≐ succ (pred w)) :: Γ) ⊢[PRAAx] w ≐ succ (pred w) := Prf.hyp0
  have hd := (gcd_dvd_at hw).andE₁
  exact le_congr hw.eqSymm (.eqRefl _) (dvd_le (dvd_congr_left hw hd) (Common.pos_of_one_le hm.wk))

theorem comparator_cell_le (m y p j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hy : Γ ⊢[PRAAx] le one y) (hj : Γ ⊢[PRAAx] lt j (succ y)) :
    Γ ⊢[PRAAx] le (comparatorCell m y p j) (pw y m) := by
  refine .orE (comparator_cell_cases m y p j hj) ?_ ?_
  · let valid := le one (ap1 primeCode p) ⋏ (le one j ⋏ le (pw p j) y)
    let e := comparatorCell m y p j ≐ gcdFactor p (pw p j) m
    let Δ := (valid ⋏ e) :: Γ
    have h : Δ ⊢[PRAAx] valid ⋏ e := Prf.hyp0
    have valid := h.andE₁
    have htwo : Δ ⊢[PRAAx] le two p := (prime_of_test valid.andE₁).andE₁
    have hp : Δ ⊢[PRAAx] le one p := le_trans le_one_two htwo
    have hpy := le_trans (le_base_pw valid.andE₂.andE₁) valid.andE₂.andE₂
    have hweight := gcd_weight_le (Γ := Δ) m (pw p j) hm.wk
    have hfac := le_trans (pw_le_pw_exp hp hweight) (pw_le_pw m hpy)
    exact le_congr h.andE₂.eqSymm (.eqRefl _) hfac
  · exact le_congr Prf.hyp0.andE₂.eqSymm (.eqRefl _) (pw_one_le hy.wk m)

/-- A cell past the binary exponent cutoff is the multiplicative unit. -/
theorem comparator_cell_eq_one_of_blog_lt (m y p j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (succ y)) (hcut : Γ ⊢[PRAAx] lt (blog y) j) :
    Γ ⊢[PRAAx] comparatorCell m y p j ≐ one := by
  refine .orE (comparator_cell_cases m y p j hj) ?_ Prf.hyp0.andE₂
  let valid := le one (ap1 primeCode p) ⋏ (le one j ⋏ le (pw p j) y)
  let e := comparatorCell m y p j ≐ gcdFactor p (pw p j) m
  let Δ := (valid ⋏ e) :: Γ
  have h : Δ ⊢[PRAAx] valid ⋏ e := Prf.hyp0
  have valid := h.andE₁
  exact le_lt_absurd _ (exponent_le_blog (prime_of_test valid.andE₁).andE₁ valid.andE₂.andE₂) hcut.wk

/-- Above the square-root cutoff every higher cell is the multiplicative unit. -/
theorem comparator_cell_eq_one_of_isqrt_lt (m y p j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (succ y)) (hj2 : Γ ⊢[PRAAx] le two j)
    (hcut : Γ ⊢[PRAAx] lt (isqrt y) p) :
    Γ ⊢[PRAAx] comparatorCell m y p j ≐ one := by
  have hs : Γ ⊢[PRAAx] le (succ (isqrt y)) p := hcut
  have he : Γ ⊢[PRAAx] isqrt y+one ≐ succ (isqrt y) :=
    (succ_eq_add_one _).eqSymm
  have hsq := lt_congr (.eqRefl _) (congrMul he he) (lt_isqrt_succ_sq y)
  have hp : Γ ⊢[PRAAx] le one p := le_trans (Order.succ_le_succ (zero_le _)) hs
  have hpw : Γ ⊢[PRAAx] lt y (pw p j) :=
    lt_of_lt_of_le (lt_congr (.eqRefl _) (pw_two_eq p).eqSymm
      (lt_of_lt_of_le hsq (Common.mul_le_mul hs hs))) (pw_le_pw_exp hp hj2)
  refine .orE (comparator_cell_cases m y p j hj) ?_ Prf.hyp0.andE₂
  let valid := le one (ap1 primeCode p) ⋏ (le one j ⋏ le (pw p j) y)
  let e := comparatorCell m y p j ≐ gcdFactor p (pw p j) m
  let Δ := (valid ⋏ e) :: Γ
  have h : Δ ⊢[PRAAx] valid ⋏ e := Prf.hyp0
  have valid := h.andE₁
  exact le_lt_absurd _ valid.andE₂.andE₂ hpw.wk

/-- A raw primitive-recursive bounded product is at most `C^S`
when every slot is bounded by `C` with `1 ≤ C` and all slots from `S` on
are bounded by one. The induction counts only the prefix below `S`. -/
theorem prod_le_cut (f : PTm 2) (x N C S : PTm n)
    (hC : Γ ⊢[PRAAx] le one C)
    (hlo : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (inst2 f (var 0) (Syn.shift x)) (Syn.shift C))
    (hhi : (le (Syn.shift S) (var 0) :: lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (inst2 f (var 0) (Syn.shift x)) one) :
    Γ ⊢[PRAAx] le (ap2 (prodF f) N x) (pw C S) := by
  let P : Fm PTm (n+1) :=
    le (ap2 (prodF f) (var 0) (Syn.shift x)) (pw (Syn.shift C) (meet (var 0) (Syn.shift S)))
  have hp : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N (le_QF _ _) ?_ ?_
    · have he := (congrAp2 powF (meet_left (zero_le (Γ := Γ) S)) (.eqRefl C)).eqTrans (pw_zero C)
      simpa only [P,subst_le,subst_ap2,pw,
        meet, LeanProofs.IPRA.PTm.subst_monus,
        Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using
        (le_congr (prod_zero f x (Γ := Γ)).eqSymm he.eqSymm (le_refl one))
    · simp only [P,subst_le,subst_ap2,pw,
        meet, LeanProofs.IPRA.PTm.subst_monus,
        Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n+1)) := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have hstep := prod_succ (Γ := Δ) f (var 0) (Syn.shift x)
      refine le_congr hstep.eqSymm (.eqRefl _) (.orE (lt_or_le (var 0) (Syn.shift S)) ?_ ?_)
      · have hlt : (lt (var 0) (Syn.shift S) :: Δ) ⊢[PRAAx] lt (var 0) (Syn.shift S) := Prf.hyp0
        have hb : Δ ⊢[PRAAx] le (inst2 f (var 0) (Syn.shift x)) (Syn.shift C) :=
          hlo.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))
        have hnow := congrAp2 powF (meet_left (le_of_lt hlt)) (.eqRefl (Syn.shift C))
        have hnext := congrAp2 powF (meet_left hlt) (.eqRefl (Syn.shift C))
        exact le_congr (.eqRefl _) ((pw_succ _ _).eqSymm.eqTrans hnext.eqSymm)
          (Common.mul_le_mul (le_congr (.eqRefl _) hnow ih.wk) hb.wk)
      · have hle : (le (Syn.shift S) (var 0) :: Δ) ⊢[PRAAx] le (Syn.shift S) (var 0) := Prf.hyp0
        have hb : (le (Syn.shift S) (var 0) :: Δ) ⊢[PRAAx] le (inst2 f (var 0) (Syn.shift x)) one :=
          hhi.weaken (List.cons_subset_cons _ (List.cons_subset_cons _ (List.subset_cons_self _ _)))
        have hnow := congrAp2 powF (meet_right hle) (.eqRefl (Syn.shift C))
        have hnext := congrAp2 powF (meet_right (le_trans hle (le_succ_self _))) (.eqRefl (Syn.shift C))
        exact le_congr (.eqRefl _) ((Common.mul_one_right _).eqTrans hnext.eqSymm)
          (Common.mul_le_mul (le_congr (.eqRefl _) hnow ih.wk) hb)
  have hN : Γ ⊢[PRAAx] le (ap2 (prodF f) N x) (pw C (meet N S)) := by
    simpa only [P,subst_le,subst_ap2,pw,
      meet, LeanProofs.IPRA.PTm.subst_monus,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using hp
  exact le_trans hN (pw_le_pw_exp hC (meet_le_right N S))

private theorem exponent_at_tail_slot {y i : PTm n}
    (hy : Γ ⊢[PRAAx] le one y) (hi : Γ ⊢[PRAAx] lt i (monus (succ y) (num 2))) :
    Γ ⊢[PRAAx] lt ((num 2)+i) (succ y) := by
  have hy2 : Γ ⊢[PRAAx] le (num 2) (succ y) := Order.succ_le_succ hy
  have he := eq_add_of_le hy2
  apply lt_congr (.eqRefl _) he.eqSymm
  change Γ ⊢[PRAAx] le (succ ((num 2)+i)) ((num 2)+monus (succ y) (num 2))
  change Γ ⊢[PRAAx] le (succ i) (monus (succ y) (num 2)) at hi
  ipra_le sl hi

private theorem shift_tail_length (y : PTm n) :
    Syn.shift (monus (succ y) (num 2)) = monus (succ (Syn.shift y)) (num 2) := by
  simp [Syn.shift]

private theorem shift_blog (y : PTm n) : Syn.shift (blog y) = blog (Syn.shift y) := by
  simp only [blog,Syn.shift,subst_ap1]

private theorem shift_nested_power (m y : PTm n) :
    Syn.shift (pw (pw y m) (blog y)) = pw (pw (Syn.shift y) (Syn.shift m)) (blog (Syn.shift y)) := by
  simp only [pw,blog,Syn.shift,subst_ap1,subst_ap2]

private theorem shift_tail_data (m y p : PTm n) :
    Syn.shift (pairT (num 2) (comparatorRowData m y p)) =
      pairT (num 2) (comparatorRowData (Syn.shift m) (Syn.shift y) (Syn.shift p)) := by
  simp only [comparatorRowData,shift_pairT]
  simp [Syn.shift]

private theorem higher_cell_at (m y p i : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB (offB comparatorScanBody)) i (pairT (num 2) (comparatorRowData m y p)) ≐
      comparatorCell m y p ((num 2)+i) :=
  inst2_offB_pair (offB comparatorScanBody) i (num 2) (comparatorRowData m y p)

/-- Each original higher row is bounded using the binary exponent cutoff
instead of the full length of the original radix block. -/
theorem comparator_higher_row_le (m y p : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hy : Γ ⊢[PRAAx] le one y) :
    Γ ⊢[PRAAx] le (comparatorHigherRow m y p) (pw (pw y m) (blog y)) := by
  unfold comparatorHigherRow
  refine prod_le_cut _ _ _ _ (blog y) (pw_one_le hy m) ?_ ?_
  · rw [shift_tail_length,shift_tail_data]
    let Δ := lt (var 0) (monus (succ (Syn.shift y)) (num 2)) :: Γ.map Fm.shift
    have hy' : Δ ⊢[PRAAx] le one (Syn.shift y) := (Order.shift_one_le hy).wk
    have hm' : Δ ⊢[PRAAx] le one (Syn.shift m) := (Order.shift_one_le hm).wk
    have hi : Δ ⊢[PRAAx] lt (var 0) (monus (succ (Syn.shift y)) (num 2)) := Prf.hyp0
    have hb := comparator_cell_le (Syn.shift m) (Syn.shift y) (Syn.shift p) ((num 2)+var 0)
      hm' hy' (exponent_at_tail_slot hy' hi)
    have hshift : Syn.shift (pw y m) = pw (Syn.shift y) (Syn.shift m) := by
      simp only [pw,Syn.shift,subst_ap2]
    rw [hshift]
    exact le_congr (higher_cell_at _ _ _ _).eqSymm (.eqRefl _) hb
  · rw [shift_blog,shift_tail_length,shift_tail_data]
    let Δ := le (blog (Syn.shift y)) (var 0) ::
      lt (var 0) (monus (succ (Syn.shift y)) (num 2)) :: Γ.map Fm.shift
    have hy' : Δ ⊢[PRAAx] le one (Syn.shift y) := (Order.shift_one_le hy).wk.wk
    have hi : Δ ⊢[PRAAx] lt (var 0) (monus (succ (Syn.shift y)) (num 2)) := Prf.hyp1
    have hlog : Δ ⊢[PRAAx] le (blog (Syn.shift y)) (var 0) := Prf.hyp0
    have hlt : Δ ⊢[PRAAx] lt (var 0) ((num 2)+var 0) := by
      change Δ ⊢[PRAAx] le (succ (var 0)) ((num 2)+var 0)
      ipra_le 1
    have he := comparator_cell_eq_one_of_blog_lt (Syn.shift m) (Syn.shift y) (Syn.shift p)
      ((num 2)+var 0) (exponent_at_tail_slot hy' hi) (lt_of_le_of_lt hlog hlt)
    exact le_congr ((higher_cell_at _ _ _ _).eqTrans he).eqSymm (.eqRefl _) (le_refl one)

/-- Every original higher row above the square-root cutoff is exactly one. -/
theorem comparator_higher_row_eq_one_of_isqrt_lt (m y p : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hcut : Γ ⊢[PRAAx] lt (isqrt y) p) :
    Γ ⊢[PRAAx] comparatorHigherRow m y p ≐ one := by
  unfold comparatorHigherRow
  refine (prod_congr_bounded _ one _ (pairT (num 2) (comparatorRowData m y p)) _ ?_).eqTrans (prod_one _ _)
  rw [shift_tail_length,shift_tail_data]
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (monus (succ (Syn.shift y)) (num 2)) :: Γ.map Fm.shift
  have hy' : Δ ⊢[PRAAx] le one (Syn.shift y) := (Order.shift_one_le hy).wk
  have hi : Δ ⊢[PRAAx] lt (var 0) (monus (succ (Syn.shift y)) (num 2)) := Prf.hyp0
  have hcut' : Δ ⊢[PRAAx] lt (isqrt (Syn.shift y)) (Syn.shift p) := by
    have h : Γ.map Fm.shift ⊢[PRAAx] lt (isqrt (Syn.shift y)) (Syn.shift p) := by
      simpa only [isqrt,Syn.shift,subst_ap1] using Order.shift_lt hcut
    exact h.wk
  have he := comparator_cell_eq_one_of_isqrt_lt (Syn.shift m) (Syn.shift y) (Syn.shift p)
    ((num 2)+var 0) (exponent_at_tail_slot hy' hi) (le_add_right _ _) hcut'
  have result : Δ ⊢[PRAAx]
      inst2 (offB (offB comparatorScanBody)) (var 0)
        (pairT (num 2) (comparatorRowData (Syn.shift m) (Syn.shift y) (Syn.shift p))) ≐ one :=
    (higher_cell_at _ _ _ _).eqTrans he
  simpa only [inst2,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using result

/-- The original higher-prime-power product has only square-root many
potentially contributing rows. -/
theorem comparator_higher_le (m y : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hy : Γ ⊢[PRAAx] le one y) :
    Γ ⊢[PRAAx] le (comparatorHigher m y)
      (pw (pw (pw y m) (blog y)) (succ (isqrt y))) := by
  unfold comparatorHigher
  refine prod_le_cut _ _ _ _ (succ (isqrt y)) (pw_one_le (pw_one_le hy m) (blog y)) ?_ ?_
  · rw [shift_pairT,shift_nested_power]
    exact le_congr (comparator_higher_body_at _ _ _).eqSymm (.eqRefl _)
      (comparator_higher_row_le _ _ _ (Order.shift_one_le hm).wk (Order.shift_one_le hy).wk)
  · have hshift : Syn.shift (succ (isqrt y)) = succ (isqrt (Syn.shift y)) := by
      simp only [isqrt,Syn.shift,ConciseIPRA.PTm.subst_succ,subst_ap1]
    rw [hshift,shift_pairT]
    let Δ := le (succ (isqrt (Syn.shift y))) (var 0) :: lt (var 0) (Syn.shift (succ y)) :: Γ.map Fm.shift
    have hcut : Δ ⊢[PRAAx] lt (isqrt (Syn.shift y)) (var 0) := Prf.hyp0
    have he := comparator_higher_row_eq_one_of_isqrt_lt (Syn.shift m) (Syn.shift y) (var 0)
      (Order.shift_one_le hy).wk.wk hcut
    exact le_congr ((comparator_higher_body_at _ _ _).eqTrans he).eqSymm (.eqRefl _) (le_refl one)

/-- The grouped comparator tail satisfies the literal dyadic power bound. -/
theorem comparator_higher_le_dyadic (m y : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hy : Γ ⊢[PRAAx] le one y) :
    Γ ⊢[PRAAx] le (comparatorHigher m y)
      (pw (num 2) (succ (blog y)*m*blog y*succ (isqrt y))) :=
  le_trans (comparator_higher_le m y hm hy) (nested_pw_le_dyadic hy m (succ (isqrt y)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerComparatorTailBounds
