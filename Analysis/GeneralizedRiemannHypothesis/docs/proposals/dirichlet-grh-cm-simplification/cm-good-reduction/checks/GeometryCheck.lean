import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
open Complex PeriodPair ComplexConjugate
namespace GeometryCheck
def quadGen (d : ℕ) : ℂ := (1 + I * Real.sqrt d) / 2
structure CMLattice (d : ℕ) extends periodPair : PeriodPair where
  t : ℂ
  a₁ : ℂ
  σ : ℂ → ℂ
  θ : ℂ → ℂ
  g₂_eq : periodPair.g₂ = 12 * ℘[periodPair] t ^ 2 - 4
  two_t_mem : t + t ∈ periodPair.lattice
  t_notMem : t ∉ periodPair.lattice
  a₁_sq : a₁ ^ 2 = 12 * ℘[periodPair] t
namespace CMLattice
abbrev Λ {d : ℕ} (C : CMLattice d) := C.lattice
def translatedX {d : ℕ} (C : CMLattice d) (z : ℂ) : ℂ := ℘[C.periodPair] (z + C.t) - ℘[C.periodPair] C.t
def translatedY {d : ℕ} (C : CMLattice d) (z : ℂ) : ℂ := (℘'[C.periodPair] (z + C.t) - C.a₁ * C.translatedX z) / 2
end CMLattice
structure IsOrderTwo (L : PeriodPair) (u : ℂ) : Prop where
  notMem : u ∉ L.lattice
  add_self_mem : u + u ∈ L.lattice

/-- Interfaces from the existing analytic and CM modules. -/
class Inputs (d : ℕ) : Prop where
  tors (C : CMLattice d) {b : ℂ} (hb : b = quadGen d ∨ b = conj (quadGen d)) :
    IsOrderTwo C.periodPair (b*C.t)
  other {b : ℂ} : b = quadGen d ∨ b = conj (quadGen d) →
    1-b = quadGen d ∨ 1-b = conj (quadGen d)
  thetaSquare (C : CMLattice d) {z : ℂ} : z ∉ C.Λ →
    C.θ z^2 = (℘[C.periodPair] z - ℘[C.periodPair] C.t) * C.σ z^2
  sigmaSquare (C : CMLattice d) {z : ℂ} : z + C.t ∉ C.Λ →
    C.σ z^2 = C.translatedX z * C.θ z^2
  sigmaZero (C : CMLattice d) {z : ℂ} : C.σ z = 0 ↔ z ∈ C.Λ
  derX (C : CMLattice d) (z : ℂ) : deriv C.translatedX z = 2 * C.translatedY z + C.a₁ * C.translatedX z
  derXsq (C : CMLattice d) {z : ℂ} : z+C.t ∉ C.Λ → deriv C.translatedX z ^ 2 =
    C.translatedX z * (4*C.translatedX z^2+C.a₁^2*C.translatedX z+4)
  zero (L : PeriodPair) {u : ℂ} : u ∉ L.lattice → (℘'[L] u = 0 ↔ u+u ∈ L.lattice)
  deriv2 (L : PeriodPair) {u : ℂ} : u ∉ L.lattice → deriv ℘'[L] u = 6*℘[L] u^2 - L.g₂/2
  torMap (C : CMLattice d) {b : ℂ} : (b = quadGen d ∨ b = conj (quadGen d)) →
    ∀ (z : ℂ), z+z ∈ C.Λ → b*z ∈ C.Λ ∨ b*(z-C.t) ∈ C.Λ
  transport {L L' : PeriodPair} {u c : ℂ} : c ≠ 0 → u ∉ L.lattice →
    (∀ x : ℂ, c*x ∈ L'.lattice ↔ x+u ∈ L.lattice ∨ x ∈ L.lattice) →
    ∀ {y : ℂ}, c*y ∉ L'.lattice → u+y ∉ L.lattice → y ∉ L.lattice →
    deriv ℘'[L'] (c*y) = (deriv ℘'[L] (u+y) + deriv ℘'[L] y)/c^4
  transportG {L L' : PeriodPair} {u c : ℂ} : c ≠ 0 → u ∉ L.lattice →
    (∀ x : ℂ, c*x ∈ L'.lattice ↔ x+u ∈ L.lattice ∨ x ∈ L.lattice) →
    L'.g₂ = (L.g₂+10*deriv ℘'[L] u)/c^4
lemma wp_congr {L : PeriodPair} {u v : ℂ} (h : u-v ∈ L.lattice) : ℘[L] u = ℘[L] v := by
  simpa only [add_sub_cancel] using L.weierstrassP_add_coe v ⟨u-v,h⟩
namespace NormalizedCM
/-- In the coordinate w=f² the off-centre curvatures and the discriminant
are functions of w alone. The distinguished curvature is 2. -/
theorem curve_parameters {f h e g k l a : ℂ}
    (hi : f*h=1) (hs : f+h = -3*e) (hg : g=12*e^2-4)
    (hk : k=6*(e+f)^2-g/2) (hl : l=6*(e+h)^2-g/2)
    (ha : a^2=12*e) :
    k=2*(f^2-1) ∧ l=2*(h^2-1) ∧ 3*g=4*(f^2+h^2-1) ∧
    f^2*(a^4-64)=16*(f^2-1)^2 := by
  grind

/-- Eliminate the isogeny scale from the two coset-sum formulas. -/
theorem isogeny_parameter {w v A : ℂ} (hw : w ≠ 0) (hv : v ≠ 0)
    (h₁ : A * (v⁻¹-1) = w⁻¹)
    (h₂ : A * (v+v⁻¹-1) = w+w⁻¹-1+15*(w-1)) :
    v^2 = 16*w*(w-1)*(1-v) := by
  field_simp [hw, hv] at h₁ h₂
  apply mul_left_cancel₀ hv
  linear_combination -(v^2-v+1) * h₁ + (1-v) * h₂

end NormalizedCM
namespace CMLattice
variable {d:ℕ} (C : CMLattice d) {D : CMLattice d} {b:ℂ} [inp : Inputs d]
include inp
/-- Squared translated abscissa of the half-period selected by b. -/
private noncomputable def landenParameter (C : CMLattice d) (b : ℂ) : ℂ :=
  (℘[C.periodPair] (b * C.t) - ℘[C.periodPair] C.t) ^ 2

private lemma landenParameters (hb : b = quadGen d ∨ b = conj (quadGen d)) :
    let w := C.landenParameter b
    w ≠ 0 ∧ deriv ℘'[C.periodPair] (b * C.t) = 2 * (w - 1) ∧
    deriv ℘'[C.periodPair] ((1-b) * C.t) = 2 * (w⁻¹ - 1) ∧
    3 * C.g₂ = 4 * (w + w⁻¹ - 1) ∧ w * (C.a₁^4 - 64) = 16 * (w-1)^2 := by
  let u := b * C.t
  let v := (1-b) * C.t
  let e := ℘[C.periodPair] C.t
  let f := ℘[C.periodPair] u - e
  let h := ℘[C.periodPair] v - e
  have hu : IsOrderTwo C.periodPair u := Inputs.tors C hb
  have hv : IsOrderTwo C.periodPair v := Inputs.tors C (Inputs.other (d:=d) hb)
  have htu : -v + C.t = u := by dsimp [u, v]; ring
  have hxf : C.translatedX (-v) = f := by rw [translatedX, htu]
  have hpos : -v + C.t ∉ C.Λ := by simpa only [htu] using hu.notMem
  have hneg : -v ∉ C.Λ := fun hv' ↦ hv.notMem (by simpa using neg_mem hv')
  have hprod : f * h = 1 := by
    have hσ := Inputs.sigmaSquare C hpos
    rw [hxf] at hσ
    have hθ : C.θ (-v)^2 = h * C.σ (-v)^2 := by
      simpa only [weierstrassP_neg] using Inputs.thetaSquare C hneg
    have hnσ : C.σ (-v) ≠ 0 := mt (Inputs.sigmaZero C).1 hneg
    apply mul_right_cancel₀ (pow_ne_zero 2 hnσ)
    linear_combination -hσ - f*hθ
  have hne : f ≠ 0 := left_ne_zero_of_mul (hprod.trans_ne one_ne_zero)
  have hder : deriv C.translatedX (-v) = 0 := by
    rw [Inputs.derX C, translatedY, htu, (Inputs.zero (d:=d) _ hu.notMem).2 hu.add_self_mem]
    ring
  have hquad := Inputs.derXsq C hpos
  rw [hder, hxf, C.a₁_sq] at hquad
  change 0^2 = f * (4 * f^2 + 12*e*f + 4) at hquad
  have hquad' : 4*f^2 + 12*e*f + 4 = 0 :=
    (mul_eq_zero.mp (by simpa using hquad.symm)).resolve_left hne
  have hsum : f+h = -3*e := by
    apply mul_left_cancel₀ hne
    linear_combination hquad' / 4 + hprod
  have hku : deriv ℘'[C.periodPair] u = 6*(e+f)^2-C.g₂/2 := by
    rw [show e+f = ℘[C.periodPair] u by dsimp [f]; ring]
    exact Inputs.deriv2 (d:=d) _ hu.notMem
  have hkv : deriv ℘'[C.periodPair] v = 6*(e+h)^2-C.g₂/2 := by
    rw [show e+h = ℘[C.periodPair] v by dsimp [h]; ring]
    exact Inputs.deriv2 (d:=d) _ hv.notMem
  obtain ⟨ku,kv,hg,hd⟩ := NormalizedCM.curve_parameters hprod hsum C.g₂_eq hku hkv C.a₁_sq
  have hinv : h^2 = (f^2)⁻¹ := by field_simp [hne]; linear_combination (f*h+1)*hprod
  rw [hinv] at kv hg
  exact ⟨pow_ne_zero 2 hne, ku, kv, hg, hd⟩

/-- Transport the squared translated abscissa through the two lattice cosets. -/
private lemma landen_isogeny (hb : b = quadGen d ∨ b = conj (quadGen d)) {c : ℂ} (hc : c ≠ 0)
    (hD : ∀ z : ℂ, c * z ∈ D.Λ ↔ z + b * C.t ∈ C.Λ ∨ z ∈ C.Λ) :
    D.landenParameter b ^ 2 =
      16 * C.landenParameter b * (C.landenParameter b - 1) * (1 - D.landenParameter b) := by
  have hb' : 1 - b = quadGen d ∨ 1 - b = conj (quadGen d) := Inputs.other (d:=d) hb
  have h₂ : IsOrderTwo C.periodPair ((1 - b) * C.t) := Inputs.tors C hb'
  have h_notMem : c * ((1 - b) * C.t) ∉ D.Λ := by
    simp [hD, ← add_mul, C.t_notMem, h₂.notMem]
  -- The point `(1 - b) t` of `C` goes to the point `(1 - b) t` of `D`.
  have h_point : c * ((1 - b) * C.t) - (1 - b) * D.t ∈ D.Λ := by
    have h_two : c * C.t + c * C.t ∈ D.Λ := by
      simpa only [← mul_add, hD] using Or.inr C.two_t_mem
    have h_cases : (1 - b) * (c * C.t) ∈ D.Λ ∨ (1 - b) * (c * C.t - D.t) ∈ D.Λ :=
      Inputs.torMap D hb' (c * C.t) h_two
    simpa only [mul_sub (1 - b), mul_left_comm (1 - b) c, h_notMem, false_or] using h_cases
  have h_bt : b*C.t + (1-b)*C.t = C.t := by ring
  have hk := Inputs.transport (d:=d) hc (Inputs.tors C hb).notMem hD
    h_notMem (by simpa only [h_bt] using C.t_notMem) h₂.notMem
  have h_period : ℘[D.periodPair] (c * ((1-b)*C.t)) = ℘[D.periodPair] ((1-b)*D.t) :=
    wp_congr h_point
  have h_target : deriv ℘'[D.periodPair] (c * ((1-b)*C.t)) =
      deriv ℘'[D.periodPair] ((1-b)*D.t) := by
    rw [Inputs.deriv2 (d:=d) _ h_notMem, Inputs.deriv2 (d:=d) _ (Inputs.tors D hb').notMem, h_period]
  have ht : deriv ℘'[C.periodPair] C.t = 2 := by
    rw [Inputs.deriv2 (d:=d) _ C.t_notMem, C.g₂_eq]; ring
  obtain ⟨hw,hku,hkv,hg,-⟩ := C.landenParameters hb
  obtain ⟨hv,-,hkv',hg',-⟩ := D.landenParameters hb
  rw [h_target, h_bt, ht, hkv, hkv'] at hk
  have hg₂ := Inputs.transportG (d:=d) hc (Inputs.tors C hb).notMem hD
  rw [hku] at hg₂
  apply NormalizedCM.isogeny_parameter (A := c^4) hw hv
  · have hk' := (eq_div_iff (pow_ne_zero 4 hc)).mp hk
    linear_combination hk' / 2
  · have hgg := (eq_div_iff (pow_ne_zero 4 hc)).mp hg₂
    linear_combination (3 * hgg + hg - c^4 * hg') / 4


#print axioms landen_isogeny
end CMLattice
end GeometryCheck
end
