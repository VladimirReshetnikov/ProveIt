import IPRADerivations.AnalyticNumberTheory.GRH.PrimePowerCutoffTable
import IPRADerivations.AnalyticNumberTheory.GRH.OneSidedCharacterTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.RuntimeDeterminantPermutationReading

/-!
# Exact numerical reading of the compiled prime-power cutoff

The retained scan positions are in bijection with the source
prime-and-positive-exponent pairs. Evaluating the iPRA comparator on
the actual table therefore gives the product used in the two-cutoff
character estimate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerCutoffTableReading

open_ipra
open PrimePowerCutoffTable
open PrimePowerComparator (comparatorProduct read_comparator_product)
open OneSidedCharacterTransfer (comparator comparator_eq_primePowerProduct primePowerIndices)
open RuntimeDeterminantPermutationReading (eval_entry)
open StandardArithmetic
open StandardGaussianFiniteFolds (eval_numeral)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ}

private theorem prime_read (p : PTm n) (e : Fin n → ℕ) (h : naturalTerms.Holds (Primes.prime p) e) :
    Nat.Prime (termValue p e) := by
  refine Nat.prime_def_lt'.2 ⟨(holds_le _ _ e).1 h.1, ?_⟩
  intro d hd hlt hdiv
  apply h.2 d
  · exact (holds_le two (var 0) (Fin.cases d e)).2 (by rw [eval_two, eval_var]; exact hd)
  · exact (holds_lt (var 0) (Syn.shift p) (Fin.cases d e)).2 (by rwa [eval_shift, eval_var])
  · change termValue (rem (Syn.shift p) (var 0)) (Fin.cases d e) = 0
    have hd' : 0 < termValue (var 0 : PTm (n+1)) (Fin.cases d e) := by change 0 < d; omega
    rw [eval_rem _ _ _ hd', eval_shift, eval_var]
    exact Nat.mod_eq_zero_of_dvd hdiv

private theorem base_read (y i : PTm n) (e : Fin n → ℕ) :
    termValue (baseAt y i) e = termValue i e / (termValue y e+1) := by
  unfold baseAt
  rw [eval_quo, eval_succ]
  rw [eval_succ]
  exact Nat.succ_pos _

private theorem exponent_read (y i : PTm n) (e : Fin n → ℕ) :
    termValue (exponentAt y i) e = termValue i e % (termValue y e+1) := by
  unfold exponentAt
  rw [eval_rem, eval_succ]
  rw [eval_succ]
  exact Nat.succ_pos _

private def pairAt (y : PTm n) (j : ℕ) (e : Fin n → ℕ) : ℕ × ℕ :=
  let i := entry (retainedIndices y) (num j)
  (termValue (baseAt y i) e, termValue (exponentAt y i) e)

private theorem selected_pair (y : PTm n) (j : ℕ) (e : Fin n → ℕ)
    (hj : j < termValue (retainedCount y) e) :
    (pairAt y j e).1.Prime ∧ 0 < (pairAt y j e).2 ∧ (pairAt y j e).1^(pairAt y j e).2 ≤ termValue y e := by
  let b := lt (num j) (retainedCount y)
  have hb : naturalTerms.Holds b e := (holds_lt _ _ e).2 (by rwa [eval_numeral])
  have h := naturalTerms_sound (cutoff_retained (Γ := [b]) y (num j) Prf.hyp0) e (by simpa)
  exact ⟨prime_read _ e h.1, (holds_le _ _ e).1 h.2.1,
    by simpa only [pairAt, powerAt, eval_pw] using (holds_le _ _ e).1 h.2.2⟩

private theorem pair_mem (y : PTm n) (j : ℕ) (e : Fin n → ℕ)
    (hj : j < termValue (retainedCount y) e) : pairAt y j e ∈ primePowerIndices (termValue y e) := by
  obtain ⟨hp,hk,hy⟩ := selected_pair y j e hj
  let P := pairAt y j e
  have hp' : P.1 ≤ P.1^P.2 := by
    calc
      _ = P.1^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hp.one_lt.le hk
  have hk' : P.2 ≤ P.1^P.2 := (Nat.lt_pow_self hp.one_lt).le
  exact Finset.mem_filter.mpr
    ⟨Finset.mk_mem_product
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hp'.trans hy)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk'.trans hy))), hp,hk,hy⟩

private theorem pairAt_injective (y : PTm n) (i j : ℕ) (e : Fin n → ℕ)
    (hi : i < termValue (retainedCount y) e) (hj : j < termValue (retainedCount y) e)
    (he : pairAt y i e = pairAt y j e) : i = j := by
  let R := retainedIndices y
  let Y := termValue y e+1
  have hv : termValue (entry R (num i)) e = termValue (entry R (num j)) e := by
    have hP := congrArg Prod.fst he
    have hK := congrArg Prod.snd he
    simp only [pairAt, base_read] at hP
    simp only [pairAt, exponent_read] at hK
    calc
      _ = _ % Y + Y*(_ / Y) := (Nat.mod_add_div _ Y).symm
      _ = _ := by rw [hP,hK,Nat.mod_add_div]
  have increasing (a b : ℕ) (hab : a < b) (hb : b < termValue (retainedCount y) e) :
      termValue (entry R (num a)) e < termValue (entry R (num b)) e := by
    let Δ := [lt (num b) (retainedCount y), lt (num a) (num b)]
    have hΔ : ∀ φ ∈ Δ, naturalTerms.Holds φ e := by
      intro φ hm
      simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact (holds_lt _ _ e).2 (by rwa [eval_numeral])
      · exact (holds_lt _ _ e).2 (by simpa only [eval_numeral] using hab)
    exact (holds_lt _ _ e).1
      (naturalTerms_sound (cutoff_indices_increasing (Γ := Δ) y (num a) (num b) Prf.hyp1 Prf.hyp0) e hΔ)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact ((increasing i j hlt hj).ne hv).elim
  · rfl
  · exact ((increasing j i hgt hi).ne hv.symm).elim

private theorem pairAt_surjective (y : PTm n) (e : Fin n → ℕ) (pk : ℕ × ℕ)
    (hp : pk ∈ primePowerIndices (termValue y e)) :
    ∃ j, j < termValue (retainedCount y) e ∧ pairAt y j e = pk := by
  let Y := termValue y e+1
  obtain ⟨p,k⟩ := pk
  obtain ⟨range, prime, positive, below⟩ := Finset.mem_filter.1 hp
  have range' : p < Y ∧ k < Y := by
    change (p,k) ∈ (Finset.range Y).product (Finset.range Y) at range
    simpa only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range] using range
  let v := p*Y+k
  let i : PTm n := num v
  have hY : 0 < Y := Nat.succ_pos _
  have vBound : v < Y*Y := calc
    _ < p*Y+Y := Nat.add_lt_add_left range'.2 _
    _ = (p+1)*Y := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt range'.1)
  have readBase : termValue (baseAt y i) e = p := by
    rw [base_read, eval_numeral]
    change (p*Y+k)/Y = p
    rw [Nat.mul_comm p Y, Nat.mul_add_div hY, Nat.div_eq_of_lt range'.2, Nat.add_zero]
  have readExponent : termValue (exponentAt y i) e = k := by
    rw [exponent_read, eval_numeral]
    change (p*Y+k)%Y = k
    rw [Nat.mul_comm p Y, Nat.mul_add_mod, Nat.mod_eq_of_lt range'.2]
  let hi := lt i (scanBound y)
  let hpr := Primes.prime (baseAt y i)
  let hk := le one (exponentAt y i)
  let hpow := le (powerAt y i) y
  let Δ := [hpow,hk,hpr,hi]
  have hΔ : ∀ φ ∈ Δ, naturalTerms.Holds φ e := by
    intro φ hφ
    simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl
    · apply (holds_le _ _ e).2
      simpa only [powerAt, eval_pw, readBase, readExponent] using below
    · apply (holds_le _ _ e).2
      rwa [readExponent]
    · exact holds_prime_of_prime _ e (by rwa [readBase])
    · apply (holds_lt _ _ e).2
      simpa only [i, scanBound, eval_numeral, eval_succ, eval_mul] using vBound
  let pos := retainedPosition y i
  have obj := cutoff_index_listed (Γ := Δ) y i (.hyp (by simp [Δ,hi])) (.hyp (by simp [Δ,hpr]))
    Prf.hyp1 Prf.hyp0
  have hs := naturalTerms_sound obj e hΔ
  let j := termValue pos e
  have hidx : termValue (entry (retainedIndices y) (num j)) e = v := by
    rw [eval_entry, eval_numeral]
    rw [← eval_entry (retainedIndices y) pos e]
    have h : termValue (entry (retainedIndices y) pos) e = termValue i e := hs.2
    simpa only [i, eval_numeral] using h
  refine ⟨j, (holds_lt _ _ e).1 hs.1, Prod.ext ?_ ?_⟩
  · simpa only [pairAt, base_read, hidx, i, eval_numeral] using readBase
  · simpa only [pairAt, exponent_read, hidx, i, eval_numeral] using readExponent

private theorem row_read (y : PTm n) (j : ℕ) (e : Fin n → ℕ) (hj : j < termValue (retainedCount y) e) :
    let p := pairAt y j e
    termValue (fstT (entry (cutoffTable y) (num j))) e = p.1 ∧
      termValue (sndT (entry (cutoffTable y) (num j))) e = p.1^p.2 := by
  let b := lt (num j) (retainedCount y)
  have hb : naturalTerms.Holds b e := (holds_lt _ _ e).2 (by rwa [eval_numeral])
  have he := cutoff_table_row (Γ := [b]) y (num j) Prf.hyp0
  have h₁ := he.fstE
  have h₂ := he.sndE
  refine ⟨naturalTerms_sound h₁ e (by simpa), ?_⟩
  have h₂' : termValue (sndT (entry (cutoffTable y) (num j))) e =
      termValue (powerAt y (entry (retainedIndices y) (num j))) e := naturalTerms_sound h₂ e (by simpa)
  simpa only [powerAt, eval_pw, pairAt] using h₂'

/-- The actual computed cutoff product is the report's gcd comparator
at every valuation, with each prime power included exactly once. -/
theorem read_cutoff_comparator (m y : PTm n) (e : Fin n → ℕ) :
    termValue (comparatorProduct (cutoffTable y) m (retainedCount y)) e =
      comparator (termValue m e) (termValue y e) := by
  rw [comparator_eq_primePowerProduct]
  have pos (j : ℕ) (hj : j < termValue (retainedCount y) e) :
      1 < termValue (sndT (entry (cutoffTable y) (num j))) e := by
    rw [(row_read y j e hj).2]
    obtain ⟨hp,hk,_⟩ := selected_pair y j e hj
    exact one_lt_pow₀ hp.one_lt hk.ne'
  rw [read_comparator_product _ _ _ _ pos]
  refine Finset.prod_bij (fun j _ => pairAt y j e) ?_ ?_ ?_ ?_
  · exact fun j hj => pair_mem y j e (Finset.mem_range.mp hj)
  · exact fun i hi j hj he => pairAt_injective y i j e (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he
  · intro pk hp
    obtain ⟨j,hj,h⟩ := pairAt_surjective y e pk hp
    exact ⟨j, Finset.mem_range.mpr hj, h⟩
  · intro j hj
    rw [(row_read y j e (Finset.mem_range.mp hj)).1, (row_read y j e (Finset.mem_range.mp hj)).2]

/-- The actual retained rows sum any weight of their prime and power
exactly once over the source prime-and-positive-exponent pairs. -/
theorem read_cutoff_sum (y : PTm n) (e : Fin n → ℕ) {V : Type*} [AddCommMonoid V]
    (w : ℕ → ℕ → V) :
    (∑ j ∈ Finset.range (termValue (retainedCount y) e),
      w (termValue (fstT (entry (cutoffTable y) (num j))) e)
        (termValue (sndT (entry (cutoffTable y) (num j))) e)) =
      ∑ pk ∈ primePowerIndices (termValue y e), w pk.1 (pk.1^pk.2) := by
  refine Finset.sum_bij (fun j _ => pairAt y j e) ?_ ?_ ?_ ?_
  · exact fun j hj => pair_mem y j e (Finset.mem_range.mp hj)
  · exact fun i hi j hj he => pairAt_injective y i j e (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he
  · intro pk hp
    obtain ⟨j,hj,h⟩ := pairAt_surjective y e pk hp
    exact ⟨j, Finset.mem_range.mpr hj, h⟩
  · intro j hj
    rw [(row_read y j e (Finset.mem_range.mp hj)).1, (row_read y j e (Finset.mem_range.mp hj)).2]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerCutoffTableReading
