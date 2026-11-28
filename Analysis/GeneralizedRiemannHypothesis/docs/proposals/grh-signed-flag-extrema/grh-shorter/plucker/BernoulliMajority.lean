import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A coefficient greater than one half in a Poisson-binomial distribution
locates the negative index of the signed Plücker pencil. -/
namespace BernoulliMajority

/-- The coefficient of degree m in the Bernoulli generating polynomial.
Integer indices give zero automatically below the support. -/
noncomputable def coeff : List ℝ → ℤ → ℝ
  | [], m => if m = 0 then 1 else 0
  | p :: ps, m => (1-p) * coeff ps m + p * coeff ps (m-1)

noncomputable def roundedSum : List ℝ → ℤ
  | [] => 0
  | p :: ps => (if 1/2 < p then 1 else 0) + roundedSum ps

def Admissible (ps : List ℝ) : Prop := ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1

/-- Two distinct atoms together have probability at most one. -/
theorem two_atoms (ps : List ℝ) (hps : Admissible ps) (a b : ℤ) (hab : a ≠ b) :
    coeff ps a + coeff ps b ≤ 1 := by
  induction ps generalizing a b with
  | nil =>
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun h => hab (ha.trans h.symm)
      simp [coeff, ha, hb]
    · by_cases hb : b = 0 <;> simp [coeff, ha, hb]
  | cons p ps ih =>
    obtain ⟨hp, hp'⟩ := hps p (by simp)
    have htail : Admissible ps := fun q hq => hps q (List.mem_cons_of_mem p hq)
    have h0 := mul_le_mul_of_nonneg_left (ih htail a b hab) (sub_nonneg.mpr hp')
    have h1 := mul_le_mul_of_nonneg_left (ih htail (a-1) (b-1) (by omega)) hp
    simp only [coeff]
    linarith only [h0, h1]

/-- If a count has a strict majority, it equals the sum of the componentwise
majority bits and no individual coin is fair. -/
theorem strict_majority (ps : List ℝ) (hps : Admissible ps) {m : ℤ}
    (hm : 1/2 < coeff ps m) : m = roundedSum ps ∧ ∀ p ∈ ps, p ≠ 1/2 := by
  induction ps generalizing m with
  | nil =>
    by_cases h : m = 0
    · simp [roundedSum, h]
    · simp [coeff, h] at hm
      linarith
  | cons p ps ih =>
    obtain ⟨hp, hp'⟩ := hps p (by simp)
    have htail : Admissible ps := fun q hq => hps q (List.mem_cons_of_mem p hq)
    have ht := two_atoms ps htail m (m-1) (by omega)
    change 1/2 < (1-p)*coeff ps m + p*coeff ps (m-1) at hm
    by_cases hlo : p ≤ 1/2
    · have hlt : p < 1/2 := lt_of_le_of_ne hlo (fun he => by rw [he] at hm; linarith)
      have hprev : 1/2 < coeff ps m := by
        by_contra! hh
        nlinarith only [hm, mul_le_mul_of_nonneg_left ht hp,
          mul_le_mul_of_nonneg_left hh (show 0 ≤ 1-2*p by linarith)]
      obtain ⟨he, hn⟩ := ih htail hprev
      exact ⟨by simpa only [roundedSum, ite_eq_right (not_lt.mpr hlo), zero_add] using he,
        fun q hq => (List.mem_cons.mp hq).elim (fun eq => eq ▸ hlt.ne) (hn q)⟩
    · have hhi : 1/2 < p := lt_of_not_ge hlo
      have hprev : 1/2 < coeff ps (m-1) := by
        by_contra! hh
        nlinarith only [hm, mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hp'),
          mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*p-1 by linarith)]
      obtain ⟨he, hn⟩ := ih htail hprev
      exact ⟨by simp only [roundedSum, ite_eq_left hhi]; omega,
        fun q hq => (List.mem_cons.mp hq).elim (fun eq => eq ▸ hhi.ne') (hn q)⟩

/-- Probability that all coordinates choose their deterministic bit in the
fair-coin mixture. Under the signed-pencil specialization this is |det Gram|. -/
noncomputable def biasProduct : List ℝ → ℝ
  | [] => 1
  | p :: ps => |1-2*p| * biasProduct ps

theorem off_mode_bound (ps : List ℝ) (hps : Admissible ps) {m : ℤ}
    (hoff : m ≠ roundedSum ps) : coeff ps m ≤ (1 - biasProduct ps)/2 := by
  induction ps generalizing m with
  | nil =>
    have h : m ≠ 0 := hoff
    simp [coeff, biasProduct, h]
  | cons p ps ih =>
    obtain ⟨hp, hp'⟩ := hps p (by simp)
    have htail : Admissible ps := fun q hq => hps q (List.mem_cons_of_mem p hq)
    have ht := two_atoms ps htail m (m-1) (by omega)
    by_cases hlo : p ≤ 1/2
    · have hf : m ≠ roundedSum ps := by
        simpa only [roundedSum, ite_eq_right (not_lt.mpr hlo), zero_add] using hoff
      have ha : 0 ≤ 1-2*p := by linarith
      simp only [coeff, biasProduct, abs_of_nonneg ha]
      nlinarith only [mul_le_mul_of_nonneg_left (ih htail hf) ha,
        mul_le_mul_of_nonneg_left ht hp]
    · have hhi : 1/2 < p := lt_of_not_ge hlo
      have hf : m-1 ≠ roundedSum ps := by
        simp only [roundedSum, ite_eq_left hhi] at hoff
        omega
      have ha : 0 < 2*p-1 := by linarith
      simp only [coeff, biasProduct, abs_of_neg (show 1-2*p < 0 by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_left (ih htail hf) ha.le,
        mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hp')]

#print axioms off_mode_bound

#print axioms strict_majority
end BernoulliMajority
