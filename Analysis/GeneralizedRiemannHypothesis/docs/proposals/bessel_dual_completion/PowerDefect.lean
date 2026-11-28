import OrderedNodes

/-! First nonzero defect in the compressed powers.
This extension imports the existing stationary-position proposal verbatim. -/
noncomputable section
open Finset Polynomial Lagrange StationaryQuadrature
namespace PowerDefect

variable {L m d : ℕ} (x : Fin L → ℝ) (y : Fin m → ℝ)
local notation "z" => Sum.elim x y

def moment (t : ℕ) (j k : Fin m) : ℝ :=
  ∑ i : Fin L, (-1 : ℝ)^i.val * (x i ^ t *
    (ev z (smallColumn z j) (.inl i) * ev z (smallColumn z k) (.inl i)))

private theorem budget (hz : Function.Injective z) (j : Fin m) {e : ℕ} (he : e ≤ d+1) :
    (X^e * smallColumn z j).natDegree ≤ m+d := by
  have h := natDegree_mul_le (p := (X : ℝ[X])^e) (q := smallColumn z j)
  rw [natDegree_X_pow] at h
  have := smallColumn_degree z hz j
  omega

private theorem split_moment (hL : L=m+2*d+1) (hx : StrictAnti x) (hy : StrictMono y)
    (hxy : ∀ i j, x i < y j) {u v : ℕ} (hu : u ≤ d+1) (hv : v ≤ d+1) (j k : Fin m) :
    moment x y (u+v) j k - (if j=k then (-1:ℝ)^j.val * y j ^ (u+v) else 0) =
      (-1:ℝ)^m * ((X^u * smallColumn z j).coeff (m+d) *
                  (X^v * smallColumn z k).coeff (m+d)) := by
  have hz := hx.injective.sumElim hy.injective (fun i j ↦ (hxy i j).ne)
  have h := ordered_gram x y hL hx hy hxy (budget x y hz j hu) (budget x y hz k hv)
  have evalX (e : ℕ) (P : ℝ[X]) (i : Fin L ⊕ Fin m) :
      ev z (X^e * P) i = z i ^ e * ev z P i := by simp [ev, mul_div_assoc]
  simp only [evalX, Sum.elim_inl, Sum.elim_inr] at h
  have hprod (a b c : ℝ) : (a^u*b)*(a^v*c) = a^(u+v)*(b*c) := by rw [pow_add]; ring
  simp only [hprod] at h
  unfold moment
  rw [← h]
  congr 1
  simp [smallColumn_value z hz, mul_ite]
  split_ifs <;> simp_all

/-- There is no defect at powers through 2d+1. -/
theorem compressed_powers (hL : L=m+2*d+1) (hx : StrictAnti x) (hy : StrictMono y)
    (hxy : ∀ i j, x i < y j) {t : ℕ} (ht : t ≤ 2*d+1) (j k : Fin m) :
    moment x y t j k = if j=k then (-1:ℝ)^j.val * y j ^ t else 0 := by
  let u := min t d
  let v := t-u
  have hsum : u+v=t := by dsimp [u,v]; omega
  have hu : u ≤ d := min_le_right .. 
  have hv : v ≤ d+1 := by dsimp [v,u]; omega
  have h := split_moment x y hL hx hy hxy (u := u) (v := v) (by omega) hv j k
  have hz := hx.injective.sumElim hy.injective (fun i j ↦ (hxy i j).ne)
  have hj := smallColumn_degree z hz j
  have hd := natDegree_mul_le (p := (X : ℝ[X])^u) (q := smallColumn z j)
  rw [natDegree_X_pow] at hd
  have hlt : (X^u * smallColumn z j).natDegree < m+d := by omega
  rw [hsum, coeff_eq_zero_of_natDegree_lt hlt, zero_mul, mul_zero, sub_eq_zero] at h
  exact h

/-- At the next power the defect factors into one coefficient for each column. -/
theorem first_defect (hL : L=m+2*d+1) (hx : StrictAnti x) (hy : StrictMono y)
    (hxy : ∀ i j, x i < y j) (j k : Fin m) :
    moment x y (2*d+2) j k - (if j=k then (-1:ℝ)^j.val * y j ^ (2*d+2) else 0) =
      (-1:ℝ)^m * ((smallColumn z j).coeff (m-1) * (smallColumn z k).coeff (m-1)) := by
  have h := split_moment x y hL hx hy hxy (u := d+1) (v := d+1) le_rfl le_rfl j k
  have hm := j.isLt
  rw [show d+1+(d+1)=2*d+2 by omega] at h
  have he (P : ℝ[X]) : (X^(d+1) * P).coeff (m+d) = P.coeff (m-1) := by
    rw [show m+d=(m-1)+(d+1) by omega, coeff_X_pow_mul]
  simpa [he] using h

/-- Every component of the factor vector is nonzero, so the defect has rank
one whenever the right grid is nonempty. -/
theorem factor_ne_zero (hx : StrictAnti x) (hy : StrictMono y)
    (hxy : ∀ i j, x i < y j) (j : Fin m) : (smallColumn z j).coeff (m-1) ≠ 0 := by
  have hz := hx.injective.sumElim hy.injective (fun i j ↦ (hxy i j).ne)
  have hy' : Function.Injective (z ∘ Sum.inr) := hz.comp Sum.inr_injective
  have hn : den z (.inr j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi ↦
    sub_ne_zero.2 (hz.ne (ne_of_mem_erase hi).symm)
  have hd : (Lagrange.basis univ (z ∘ Sum.inr) j).natDegree = m-1 := by
    simpa using natDegree_basis hy'.injOn (mem_univ j)
  rw [smallColumn, coeff_C_mul, ← hd, ← leadingCoeff]
  exact mul_ne_zero (Real.sqrt_ne_zero'.2 (abs_pos.2 hn))
    (leadingCoeff_ne_zero.mpr (basis_ne_zero hy'.injOn (mem_univ j)))

end PowerDefect
