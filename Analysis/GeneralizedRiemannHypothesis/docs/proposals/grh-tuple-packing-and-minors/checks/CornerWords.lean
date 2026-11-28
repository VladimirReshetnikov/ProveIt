import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace CornerWords
variable {A : Type*} [Ring A]
def corner (p : A) : List A → A
  | [] => p
  | a :: xs => p * a * corner p xs
private lemma corner_left (p : A) (hp : p * p = p) (xs : List A) :
    p * corner p xs = corner p xs := by
  cases xs with
  | nil => exact hp
  | cons a xs => simp only [corner, ← mul_assoc, hp]
theorem offblock_cons (p a w : A) (hp : p * p = p) :
    (1-p) * (a*w) * p =
    ((1-p)*a*p) * (p*w*p) + ((1-p)*a*(1-p)) * ((1-p)*w*p) := by
  calc
    _ = ((1-p)*a*p)*(w*p) + ((1-p)*a*(1-p))*(w*p) := by noncomm_ring
    _ = _ := by simp only [← mul_assoc]; noncomm_ring [hp]
theorem defect_cons (p a : A) (xs : List A) (hp : p*p=p) :
    p * (a*xs.prod) * p - corner p (a::xs) =
    (p*a*p) * (p*xs.prod*p - corner p xs) +
    (p*a*(1-p)) * ((1-p)*xs.prod*p) := by
  simp only [corner]
  rw [mul_sub, mul_assoc (p*a) p (corner p xs), corner_left _ hp]
  have hp_comp (v : A) : p*(p*v)=p*v := by rw [← mul_assoc, hp]
  noncomm_ring [hp_comp]
structure Gauges (K A : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Ring A] where
  op : A → K
  hs : A → K
  trn : A → K
  op_nn (x : A) : 0 ≤ op x
  hs_nn (x : A) : 0 ≤ hs x
  trn_nn (x : A) : 0 ≤ trn x
  op_unit : op 1 ≤ 1
  hs_zero : hs 0 = 0
  trn_zero : trn 0 = 0
  op_mul (x y : A) : op (x*y) ≤ op x * op y
  hs_left (x y : A) : hs (x*y) ≤ op x * hs y
  hs_right (x y : A) : hs (x*y) ≤ hs x * op y
  hs_hs (x y : A) : trn (x*y) ≤ hs x * hs y
  trn_left (x y : A) : trn (x*y) ≤ op x * trn y
  hs_add (x y : A) : hs (x+y) ≤ hs x + hs y
  trn_add (x y : A) : trn (x+y) ≤ trn x + trn y
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
def inward (g : Gauges K A) (p : A) (xs : List A) : K :=
  (xs.map (fun a ↦ g.hs ((1-p)*a*p))).sum
def pairs (g : Gauges K A) (p : A) : List A → K
  | [] => 0
  | a :: xs => g.hs (p*a*(1-p)) * inward g p xs + pairs g p xs
private lemma prod_contract (g : Gauges K A) (x y : A) (hx : g.op x ≤ 1) (hy : g.op y ≤ 1) :
    g.op (x*y) ≤ 1 :=
  (g.op_mul x y).trans (by simpa using mul_le_mul hx hy (g.op_nn _) zero_le_one)
theorem estimate (g : Gauges K A) (p : A) (hp : p*p=p)
    (p1 : g.op p ≤ 1) (r1 : g.op (1-p) ≤ 1)
    (xs : List A) (hxs : ∀ a ∈ xs, g.op a ≤ 1) :
    g.op xs.prod ≤ 1 ∧ g.hs ((1-p)*xs.prod*p) ≤ inward g p xs ∧
    g.trn (p*xs.prod*p - corner p xs) ≤ pairs g p xs := by
  induction xs with
  | nil =>
    have hrp : (1-p)*p = 0 := by noncomm_ring [hp]
    simpa [corner, hrp, hp, g.hs_zero, g.trn_zero, pairs, inward] using g.op_unit
  | cons a xs ih =>
    have ha := hxs a (by simp)
    obtain ⟨hw, ho, hd⟩ := ih (fun b h ↦ hxs b (by simp [h]))
    have hpop : g.op (p*xs.prod*p) ≤ 1 := prod_contract g _ _
      (prod_contract g _ _ p1 hw) p1
    have hpap : g.op (p*a*p) ≤ 1 := prod_contract g _ _
      (prod_contract g _ _ p1 ha) p1
    have hrar : g.op ((1-p)*a*(1-p)) ≤ 1 := prod_contract g _ _
      (prod_contract g _ _ r1 ha) r1
    simp only [List.prod_cons]
    refine ⟨prod_contract g _ _ ha hw, ?_, ?_⟩
    · rw [offblock_cons _ _ _ hp]
      calc
        _ ≤ _ := g.hs_add _ _
        _ ≤ g.hs ((1-p)*a*p)*g.op (p*xs.prod*p) +
            g.op ((1-p)*a*(1-p))*g.hs ((1-p)*xs.prod*p) :=
            add_le_add (g.hs_right _ _) (g.hs_left _ _)
        _ ≤ g.hs ((1-p)*a*p)*1 + 1*inward g p xs :=
            add_le_add (mul_le_mul_of_nonneg_left hpop (g.hs_nn _))
              (mul_le_mul hrar ho (g.hs_nn _) zero_le_one)
        _ = _ := by simp [inward]
    · rw [defect_cons _ _ _ hp]
      calc
        _ ≤ _ := g.trn_add _ _
        _ ≤ g.op (p*a*p) * g.trn (p*xs.prod*p - corner p xs) +
            g.hs (p*a*(1-p)) * g.hs ((1-p)*xs.prod*p) :=
            add_le_add (g.trn_left _ _) (g.hs_hs _ _)
        _ ≤ 1 * pairs g p xs + g.hs (p*a*(1-p)) * inward g p xs :=
            add_le_add (mul_le_mul hpap hd (g.trn_nn _) zero_le_one)
              (mul_le_mul_of_nonneg_left ho (g.hs_nn _))
        _ = _ := by simp [pairs, add_comm]
#print axioms estimate
end CornerWords
