import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticSmoothingKernel
import IPRADerivations.Geometry.TriangleIsoperimetry
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.Harmonic

/-!
# Monotonicity of the quadratic smoothing error

On each reciprocal strip the error comparison is the cubic AM–GM secant
inequality. Across strips the explicit values at their reciprocal endpoints
give the comparison without iterating through the intervening strips.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.Geometry.HypercubeSplit (le_cancel_pos)
open LeanProofs.IPRA.Geometry.TriangleIsoperimetry (amgm3)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.Analysis.Products (fact)

variable {k : Nat} {Γ : List (Fm PTm k)}

private abbrev square (n : PTm k) : PTm k := n * n
private abbrev cube (n : PTm k) : PTm k := square n * n
private abbrev prodIndex (h : PTm k) : PTm k := h * succ h
private abbrev polyIndex (h : PTm k) : PTm k := prodIndex h * succ (two * h)

local notation "𝔞" a:max => Groth.ι (Q.mk _ a)

private theorem le_of_cube_le {a b : PTm k} (h : Γ ⊢[PRAAx] le (cube a) (cube b)) :
    Γ ⊢[PRAAx] le a b := by
  refine .orE (lt_or_le b a) ?_ Prf.hyp0
  have hlt : (lt b a :: Γ) ⊢[PRAAx] lt b a := Prf.hyp0
  have hPos := lt_of_le_of_lt (zero_le b) hlt
  have hCube := lt_of_le_of_lt (mul_le_mul_left (square b) (le_of_lt hlt))
    (Order.mul_lt_mul_right hPos (Common.sq_lt_sq hlt))
  exact le_lt_absurd _ h.wk hCube

/-- The cleared secant comparison from the GRH translation, using the repository's three-term AM–GM. -/
theorem quadratic_smoothing_secant (h a b X : PTm k) :
    Γ ⊢[PRAAx] le (num 6 * prodIndex h * a * b * X)
      (polyIndex h * (a + b) * a * b + two * cube X) := by
  let u := polyIndex h * a * a * b
  let v := polyIndex h * a * b * b
  let w := two * cube X
  have hCube : Γ ⊢[PRAAx] le (cube (num 6 * prodIndex h * a * b * X)) (num 27 * (u * v * w)) := by
    refine le_of_eq_add (d := num 54 * prodIndex h * prodIndex h * cube a * cube b * cube X) ?_
    dsimp only [u, v, w, prodIndex, polyIndex, cube, square]
    ipra_ring
  apply le_of_cube_le
  refine le_congr (.eqRefl _) ?_ (le_trans hCube (amgm3 u v w))
  dsimp only [u, v, w, cube, square]
  ipra_ring

private abbrev remainderPolynomial (R b X h : PTm k) : Fm PTm k :=
  R + num 6 * b * h * square X + cube b * polyIndex h ≐ two * cube X + num 6 * X * square b * prodIndex h

private theorem remainder_polynomial_at {b X : PTm k} (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (z : PTm k) :
    Γ ⊢[PRAAx] remainderPolynomial (quadraticSmoothingRemainder b X z) b X (quo X b) := by
  have hk := quadratic_kernel_polynomial (X := X) hb z
  have hr := (quadratic_remainder_bounds (X := X) hb z).andE₁
  ipra_lc [remainderPolynomial, polyIndex, prodIndex, quadraticSmoothingRemainder, cube, square]
    -natEq hr - 𝔞 b * natEq hk

private theorem phase_scale {R b X h : PTm k} (u : PTm k)
    (hp : Γ ⊢[PRAAx] remainderPolynomial R b X h) :
    Γ ⊢[PRAAx] remainderPolynomial (cube u * R) (b * u) (X * u) h := by
  ipra_lc [remainderPolynomial, cube, square] 𝔞 (cube u) * natEq hp

private theorem phase_compare {A B a b X h : PTm k} (hab : Γ ⊢[PRAAx] le a b)
    (ha : Γ ⊢[PRAAx] remainderPolynomial A a X h)
    (hb : Γ ⊢[PRAAx] remainderPolynomial B b X h) :
    Γ ⊢[PRAAx] le (a * B) (b * A) := by
  let L := num 6 * prodIndex h * a * b * X
  let R := polyIndex h * (a + b) * a * b + two * cube X
  let e := monus R L
  have he := natEq (eq_add_of_le (quadratic_smoothing_secant (Γ := Γ) h a b X))
  have hg := natEq (eq_add_of_le hab)
  refine le_of_eq_add (d := monus b a * e) ?_
  ipra_lc [remainderPolynomial, L, R, e, prodIndex, polyIndex, cube, square]
    𝔞 b * natEq ha - 𝔞 a * natEq hb + (𝔞 b - 𝔞 a) * he + 𝔞 e * hg

private abbrev endpointFactor (h : PTm k) := two * h + pred h
private abbrev endpointRemainder (h X : PTm k) := cube X * h * endpointFactor h

private theorem phase_upper_endpoint {h : PTm k} (X : PTm k)
    (hh : Γ ⊢[PRAAx] h ≐ succ (pred h)) :
    Γ ⊢[PRAAx] remainderPolynomial (endpointRemainder h X) X (X * h) h := by
  ipra_lc [remainderPolynomial, endpointRemainder, endpointFactor, prodIndex, polyIndex, cube, square]
    -𝔞 (cube X) * 𝔞 h * natEq hh

private theorem phase_lower_endpoint (h X : PTm k) :
    Γ ⊢[PRAAx] remainderPolynomial (endpointRemainder (succ h) X) X (X * succ h) h := by
  ipra_lc [remainderPolynomial, endpointRemainder, endpointFactor, prodIndex, polyIndex, cube, square]
    𝔞 (cube X) * 𝔞 (succ h) * natEq (pred_succ (Γ := Γ) h)

private theorem upper_endpoint_comparison {R a X h : PTm k}
    (hX : Γ ⊢[PRAAx] X ≐ succ (pred X)) (hh : Γ ⊢[PRAAx] h ≐ succ (pred h))
    (atStrip : Γ ⊢[PRAAx] remainderPolynomial R a X h) (hUpper : Γ ⊢[PRAAx] le (a * h) X) :
    Γ ⊢[PRAAx] le (a * square X * endpointFactor h) (h * R) := by
  have cp := phase_compare hUpper (phase_scale h atStrip) (phase_upper_endpoint X hh)
  refine le_cancel_pos (Common.pos_mul hX (Common.pos_mul hh hh)) (le_congr ?_ ?_ cp)
  · dsimp only [endpointRemainder, endpointFactor, cube, square]
    ipra_ring
  · dsimp only [cube, square]
    ipra_ring

private theorem lower_endpoint_comparison {R a X h : PTm k}
    (hX : Γ ⊢[PRAAx] X ≐ succ (pred X))
    (atStrip : Γ ⊢[PRAAx] remainderPolynomial R a X h)
    (hLower : Γ ⊢[PRAAx] le X (a * succ h)) :
    Γ ⊢[PRAAx] le (succ h * R) (a * square X * endpointFactor (succ h)) := by
  have hp := Common.succ_pos (Γ := Γ) h
  have cp := phase_compare hLower (phase_lower_endpoint h X) (phase_scale (succ h) atStrip)
  refine le_cancel_pos (Common.pos_mul hX (Common.pos_mul hp hp)) (le_congr ?_ ?_ cp)
  · dsimp only [cube, square]
    ipra_ring
  · dsimp only [endpointRemainder, endpointFactor, cube, square]
    ipra_ring


private theorem phase_index_congr {R b X h j : PTm k}
    (e : Γ ⊢[PRAAx] h ≐ j) (hh : Γ ⊢[PRAAx] remainderPolynomial R b X h) :
    Γ ⊢[PRAAx] remainderPolynomial R b X j := by
  let P := remainderPolynomial (Syn.shift R) (Syn.shift b) (Syn.shift X) (var 0)
  have he (i : PTm k) : P.subst (Syn.inst i) = remainderPolynomial R b X i := by
    simp only [P, remainderPolynomial, polyIndex, prodIndex, cube, square, Fm.subst_eq, PTm.subst_add,
      PTm.subst_mul, PTm.subst_num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  have hp : Γ ⊢[PRAAx] P.subst (Syn.inst h) := by simpa only [he] using hh
  simpa only [he] using Prf.eqSubst1 P e hp

private theorem ordered_endpoint_factors {r s : PTm k}
    (hr : Γ ⊢[PRAAx] r ≐ succ (pred r)) (hs : Γ ⊢[PRAAx] s ≐ succ (pred s))
    (hle : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] le (s * endpointFactor r) (r * endpointFactor s) := by
  refine le_of_eq_add (d := monus s r) ?_
  ipra_lc [endpointFactor] -𝔞 r * natEq hs + 𝔞 s * natEq hr + natEq (eq_add_of_le hle)

private theorem compare_between_strips {A B a b X r s : PTm k}
    (hr : Γ ⊢[PRAAx] r ≐ succ (pred r)) (hs : Γ ⊢[PRAAx] s ≐ succ (pred s))
    (h : Γ ⊢[PRAAx] le r s)
    (low : Γ ⊢[PRAAx] le (r * B) (b * square X * endpointFactor r))
    (high : Γ ⊢[PRAAx] le (a * square X * endpointFactor s) (s * A)) :
    Γ ⊢[PRAAx] le (a * B) (b * A) := by
  let C := a * b * square X
  let F := r * s
  have hLeft : Γ ⊢[PRAAx] le (F * (a * B)) (C * (s * endpointFactor r)) := by
    refine le_congr ?_ ?_ (mul_le_mul_left (a * s) low)
    · dsimp only [F]
      ipra_ring
    · dsimp only [C, square]
      ipra_ring
  have hMid := mul_le_mul_left C (ordered_endpoint_factors hr hs h)
  have hRight : Γ ⊢[PRAAx] le (C * (r * endpointFactor s)) (F * (b * A)) := by
    refine le_congr ?_ ?_ (mul_le_mul_left (b * r) high)
    · dsimp only [C, square]
      ipra_ring
    · dsimp only [F]
      ipra_ring
  exact le_cancel_pos (Common.pos_mul hr hs) (le_trans hLeft (le_trans hMid hRight))

/-- The normalized kernel remainder decreases as its positive argument grows. -/
theorem quadratic_remainder_antitone {a b X : PTm k}
    (hX : Γ ⊢[PRAAx] le one X) (ha : Γ ⊢[PRAAx] le one a)
    (hab : Γ ⊢[PRAAx] le a b) (z : PTm k) :
    Γ ⊢[PRAAx] le (a * quadraticSmoothingRemainder b X z) (b * quadraticSmoothingRemainder a X z) := by
  let h := quo X a
  let j := quo X b
  have ha' := Common.pos_of_one_le ha
  have hb' := Common.pos_of_one_le (le_trans ha hab)
  have hX' := Common.pos_of_one_le hX
  have hA := remainder_polynomial_at (X := X) ha' z
  have hB := remainder_polynomial_at (X := X) hb' z
  have hq : Γ ⊢[PRAAx] le j h := Harmonic.quo_anti ha' hab
  refine .orE (lt_or_eq_of_le hq) ?_ ?_
  · have hjh : (lt j h :: Γ) ⊢[PRAAx] le (succ j) h := Prf.hyp0
    have hh := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hjh)
    exact compare_between_strips (Common.succ_pos _) hh hjh
      (lower_endpoint_comparison hX'.wk hB.wk (le_of_lt (Division.lt_mul_succ_quo hb'.wk)))
      (upper_endpoint_comparison hX'.wk hh hA.wk (Division.mul_quo_le ha'.wk))
  · exact phase_compare hab.wk hA.wk (phase_index_congr Prf.hyp0 hB.wk)

private theorem factorial_div_exact {d Y : PTm k} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (hY : Γ ⊢[PRAAx] le d Y) : Γ ⊢[PRAAx] fact Y ≐ d * quo (fact Y) d :=
  eq_of_dvd' hd (dvd_congr_left hd.eqSymm (Primes.dvd_fact (le_congr hd (.eqRefl _) hY)))

/-- The factorial-cleared quadratic smoothing error is nonincreasing on the positive cutoff range. -/
theorem quadratic_smoothing_error_antitone {a b X Y : PTm k}
    (hX : Γ ⊢[PRAAx] le one X) (ha : Γ ⊢[PRAAx] le one a)
    (hab : Γ ⊢[PRAAx] le a b) (hbY : Γ ⊢[PRAAx] le b Y) (z : PTm k) :
    Γ ⊢[PRAAx] le (quadraticSmoothingError b X Y z) (quadraticSmoothingError a X Y z) := by
  have ha' := Common.pos_of_one_le ha
  have hb' := Common.pos_of_one_le (le_trans ha hab)
  have hF₁ := factorial_div_exact ha' (le_trans hab hbY)
  have hF₂ := factorial_div_exact hb' hbY
  have h := mul_le_mul_left (fact Y) (quadratic_remainder_antitone hX ha hab z)
  refine le_cancel_pos (Common.pos_mul ha' hb') (le_congr ?_ ?_ h)
  · ipra_lc [quadraticSmoothingError] 𝔞 a * 𝔞 (quadraticSmoothingRemainder b X z) * natEq hF₂
  · ipra_lc [quadraticSmoothingError] 𝔞 b * 𝔞 (quadraticSmoothingRemainder a X z) * natEq hF₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
