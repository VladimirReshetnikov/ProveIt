import IPRADerivations.AnalyticNumberTheory.GRH.RetainedRightContourPoleQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.StandardGaussianDistance

/-! # Continuous margin from the literal right-strip mesh theorems -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourContinuousMargin

open Set

/-- For one fixed continuous function, bounds at every rational
subdivision extend to the full original vertical interval. -/
theorem lower_of_mesh (H : ℕ) (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ)
    (h : ∀ (S j : ℕ), 0 < S → j ≤ 2*(S*H) → c ≤ f ((j : ℝ)/S-H)) :
    ∀ t ∈ Icc (-(H : ℝ)) H, c ≤ f t := by
  let E : Set ℝ := {x | c ≤ f (x-H)}
  have closed : IsClosed E := isClosed_le continuous_const (hf.comp (continuous_id.sub continuous_const))
  have hH₀ : 0 ≤ (H : ℝ) := by positivity
  by_cases hH : H = 0
  · intro t ht
    have eq : t = 0 := by simpa [hH] using ht
    subst t
    simpa [hH] using h 1 0 Nat.one_pos (Nat.zero_le _)
  have hH' : 0 < (H : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hH
  have inner : Ioo 0 (2*(H : ℝ)) ⊆ E := by
    intro x hx
    rw [← closed.closure_eq]
    refine Metric.mem_closure_iff.2 (fun ε hε => ?_)
    have hx₀ : 0 < x := hx.1
    have hlt : max 0 (x-ε) < x := max_lt hx₀ (sub_lt_self _ hε)
    obtain ⟨r,hr₀,hr₁⟩ := exists_rat_btwn hlt
    have hrp : (0 : ℝ) < (r : ℝ) := (le_max_left _ _).trans_lt hr₀
    have hnum : 0 ≤ r.num := Rat.num_nonneg.2 (by exact_mod_cast hrp.le)
    let j := r.num.toNat
    let S := r.den
    have hj : (j : ℤ) = r.num := Int.toNat_of_nonneg hnum
    have hr : (r : ℝ) = (j : ℝ)/S := by
      rw [Rat.cast_def,← hj,Int.cast_natCast]
    have hS : 0 < S := r.den_pos
    have hS' : 0 < (S : ℝ) := by exact_mod_cast hS
    have hjb : j ≤ 2*(S*H) := by
      have hrb := hr₁.trans hx.2
      rw [hr] at hrb
      have hh := (div_lt_iff₀ hS').1 hrb
      have hh' : (j : ℝ) ≤ (2*(S*H : ℕ) : ℕ) := by push_cast; nlinarith
      exact_mod_cast hh'
    refine ⟨r,?_,?_⟩
    · change c ≤ f ((r : ℝ)-H)
      rw [hr]
      exact h S j hS hjb
    · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hr₁.le)]
      linarith [(le_max_right (0 : ℝ) (x-ε)).trans_lt hr₀]
  have all : Icc 0 (2*(H : ℝ)) ⊆ E := by
    rw [← closure_Ioo (by linarith : (0 : ℝ) ≠ 2*H)]
    exact closure_minimal inner closed
  intro t ht
  have ht' : t+H ∈ Icc 0 (2*(H : ℝ)) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have out : c ≤ f (t+H-H) := all ht'
  simpa only [add_sub_cancel_right] using out

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic (holds_le eval_two eval_mul)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (read_evaluate bufferPolynomial eval_numeral)
open StandardGaussianDistance (lower_sound)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open QuadraticRightBoxGrid (centeredVertex read_centeredVertex)
open OneSidedPerronInversion (eulerPoint eulerPoint_re eulerPoint_im)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (status)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The successful returned split is a single fixed polynomial
independent of mesh denominator. Its exact object lower bounds give
the same standard-model margin everywhere on the right segment. -/
theorem split_continuous_margin (q ordinal J k H : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one) :
    let P := bufferPolynomial (buffer q ordinal J k) e
    let a := QuarticTaylorApproximation.anchor (termValue J e)
    ∀ t ∈ Icc (-(termValue H e : ℝ)) (termValue H e), (1/8 : ℝ) ≤ ‖P.eval (eulerPoint t-a)‖ := by
  let P := bufferPolynomial (buffer q ordinal J k) e
  let a := QuarticTaylorApproximation.anchor (termValue J e)
  let f := fun t => ‖P.eval (eulerPoint t-a)‖
  have heuler : Continuous eulerPoint := by
    change Continuous (fun t : ℝ => (2 : ℂ)+(t : ℂ)*Complex.I)
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hf : Continuous f := (P.continuous.comp (heuler.sub continuous_const)).norm
  apply lower_of_mesh (termValue H e) f hf
  intro S j hS hj
  let d : PTm n := num S
  let r : PTm n := num j
  let Δ := le one d :: le r (two*(d*H)) :: Γ
  have dpos : 0 < termValue d e := by simpa only [d,eval_numeral] using hS
  have hval : ∀ φ ∈ Δ, naturalTerms.Holds φ e := by
    intro φ hmem
    simp only [Δ,List.mem_cons] at hmem
    rcases hmem with rfl | rfl | hm
    · exact (holds_le _ _ e).2 dpos
    · exact (holds_le _ _ e).2 (by simpa only [r,d,eval_mul,eval_two,eval_numeral] using hj)
    · exact valid _ hm
  have hleft : Δ ⊢[PRAAx] le (two*d) (two*d) := le_refl _
  have hright : Δ ⊢[PRAAx] le (two*d) (num 4*d) :=
    le_of_eq_add (d := two*d) (by ipra_ring)
  have bound := RetainedTaylorRightStripSplitMargin.split_lower q ordinal J k d H (two*d) r
    hq.wk.wk ho.wk.wk Prf.hyp0 hleft hright Prf.hyp0.wk hH.wk.wk hk.wk.wk hs.wk.wk
  have lower := lower_sound e hval (Common.one_le_succ (Γ := Δ) (num 7)) bound
  have vertex :
      readGaussian (centeredVertex J d H (two*d) r) e = eulerPoint ((j : ℝ)/S-termValue H e)-a := by
    rw [read_centeredVertex _ _ _ _ _ e dpos]
    congr 1
    have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
    apply Complex.ext
    · simp only [PrincipalRightBoxGrid.vertex,eulerPoint_re,
        eval_mul,eval_two,d,eval_numeral,Nat.cast_mul,Nat.cast_ofNat]
      exact mul_div_cancel_right₀ 2 hS'
    · simp only [PrincipalRightBoxGrid.vertex,eulerPoint_im,eval_numeral,d,r]
  change (termValue (one : PTm n) e : ℝ) / termValue (num 8 : PTm n) e ≤ _ at lower
  simpa only [RetainedTaylorRightStripSplitMargin.value,read_evaluate,vertex,eval_numeral,
    show termValue (one : PTm n) e = 1 from rfl,Nat.cast_one,Nat.cast_ofNat,P,f] using lower


open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms_sound)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussianFiniteFolds (naturalPoint read_naturalPoint read_eq_of_value_eq)
open OneSidedSplitPolynomial (splitPolynomial eval_splitPolynomial)
open QuarticTaylorReturnedFactors (polynomial_eq_of_nat_evaluation read_product)
open NonprincipalExponentTaylorSplit (roots leading)
open scoped BigOperators

private theorem read_object_eq (u v : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e) (h : Γ ⊢[PRAAx] u ≐ v) :
    readGaussian u e = readGaussian v e :=
  read_eq_of_value_eq e (@naturalTerms_sound n Γ (u ≐ v) h e valid)

/-- The returned coefficient buffer has precisely the returned, centered
root occurrences and the returned leading coefficient. -/
theorem split_buffer_factors (q ordinal J k : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    bufferPolynomial (buffer q ordinal J k) e =
      splitPolynomial (Finset.range (termValue (length R) e))
        (fun i => readGaussian (entry R (num i)) e) (readGaussian (leading (sndT T) q (fstT T) J k) e) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let A := leading (sndT T) q (fstT T) J k
  apply polynomial_eq_of_nat_evaluation
  intro j
  let w := naturalPoint (num j : PTm n)
  have eq := RetainedTaylorRightEdgeSplitMargin.root_product_at q ordinal J k w hs
  have read := read_object_eq
    (GaussianRationalHorner.evaluate (buffer q ordinal J k) w)
    (GaussianRationalHorner.qmul A (GaussianRationalReconstruction.product R (length R) w)) e valid eq
  rw [read_evaluate,ComplexPhaseReading.read_qmul,read_product] at read
  simp only [w,read_naturalPoint,eval_numeral] at read
  rw [eval_splitPolynomial]
  exact read

/-- Uniform allowance for one individual factor obtained by dividing the
full product margin by caps on the lead and on every other factor. -/
theorem individual_of_product_margin {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (b z : ℂ) (α : ι → ℂ) (M : ℝ) (hM : 1 ≤ M)
    (hb : ‖b‖ ≤ M) (hcap : ∀ i ∈ s, ‖z-α i‖ ≤ M)
    (hm : (1/8 : ℝ) ≤ ‖b*(∏ i ∈ s, (z-α i))‖) (i : ι) (hi : i ∈ s) :
    1/(8*M^(s.card+1)) ≤ ‖z-α i‖ := by
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hothers : (∏ j ∈ s.erase i, ‖z-α j‖) ≤ M^s.card := by
    calc
      _ ≤ ∏ _j ∈ s.erase i, M := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun j hj => hcap j (Finset.mem_of_mem_erase hj))
      _ = M^(s.erase i).card := by simp
      _ ≤ _ := pow_le_pow_right₀ hM (Finset.card_le_card (Finset.erase_subset _ _))
  have hb' : ‖b‖*(∏ j ∈ s.erase i, ‖z-α j‖) ≤ M^(s.card+1) := by
    rw [pow_succ,_root_.mul_comm (M^s.card) M]
    exact mul_le_mul hb hothers (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM₀.le
  rw [norm_mul, ← Finset.mul_prod_erase s (fun j => z-α j) hi, norm_mul, norm_prod] at hm
  have hp : (1/8 : ℝ) ≤ ‖z-α i‖*M^(s.card+1) := hm.trans
    (by
      rw [show ‖b‖*(‖z-α i‖*(∏ j ∈ s.erase i, ‖z-α j‖)) =
          ‖z-α i‖*(‖b‖*(∏ j ∈ s.erase i, ‖z-α j‖)) by ring]
      exact mul_le_mul_of_nonneg_left hb' (norm_nonneg _))
  exact (div_le_iff₀ (by positivity)).2 (by nlinarith only [hp])

/-- Continuous clearance for the actual returned root list at Re = 2.
One explicit cap suffices for the lead and every root factor, uniformly
over the original rational right-contour window. -/
theorem split_root_clearance (q ordinal J k H : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let ids := Finset.range (termValue (length R) e)
    let a := QuarticTaylorApproximation.anchor (termValue J e)
    let α := fun i => readGaussian (entry R (num i)) e+(a : ℂ)
    let b := readGaussian (leading (sndT T) q (fstT T) J k) e
    let M : ℝ := 1+‖b‖+(2+termValue H e)+(∑ i ∈ ids, ‖α i‖)
    ∀ t ∈ Icc (-(termValue H e : ℝ)) (termValue H e), ∀ i ∈ ids,
      1/(8*M^(ids.card+1)) ≤ ‖eulerPoint t-α i‖ := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let ids := Finset.range (termValue (length R) e)
  let a := QuarticTaylorApproximation.anchor (termValue J e)
  let α := fun i => readGaussian (entry R (num i)) e+(a : ℂ)
  let b := readGaussian (leading (sndT T) q (fstT T) J k) e
  let M : ℝ := 1+‖b‖+(2+termValue H e)+(∑ i ∈ ids, ‖α i‖)
  dsimp only
  intro t ht i hi
  have hsum : 0 ≤ ∑ j ∈ ids, ‖α j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb : ‖b‖ ≤ M := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) (termValue H e)]
  have hM : 1 ≤ M := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) (termValue H e),norm_nonneg b]
  have ht' : |t| ≤ (termValue H e : ℝ) := abs_le.2 ht
  have hz : ‖eulerPoint t‖ ≤ 2+termValue H e := by
    calc
      _ ≤ ‖(2 : ℂ)‖+‖(t : ℂ)*Complex.I‖ := norm_add_le _ _
      _ = 2+|t| := by rw [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one]; norm_num
      _ ≤ _ := by linarith
  have cap (j : ℕ) (hj : j ∈ ids) : ‖eulerPoint t-α j‖ ≤ M := by
    have hsingle : ‖α j‖ ≤ ∑ l ∈ ids, ‖α l‖ := Finset.single_le_sum
      (f := fun l => ‖α l‖) (fun l _ => norm_nonneg _) hj
    have hc := norm_sub_le (eulerPoint t) (α j)
    dsimp only [M]
    linarith [norm_nonneg b]
  have lower := split_continuous_margin q ordinal J k H e valid hq ho hH hk hs t ht
  rw [split_buffer_factors q ordinal J k e valid hs,eval_splitPolynomial] at lower
  change (1/8 : ℝ) ≤ ‖b*(∏ j ∈ ids, ((eulerPoint t-(a : ℂ))-readGaussian (entry R (num j)) e))‖ at lower
  have eq (j : ℕ) : eulerPoint t-(a : ℂ)-readGaussian (entry R (num j)) e = eulerPoint t-α j := by
    dsimp only [α]
    ring
  simp_rw [eq] at lower
  exact individual_of_product_margin ids b (eulerPoint t) α M hM hb cap lower i hi


open RetainedRightContourPoleQuadrature (poleSum sampled_window_poles_error)
open RetainedRightContourQuadrature (sampledWindow)
open OneSidedHorizontalError (smoothingKernel)
open scoped Interval

/-- The standard right-contour quadrature bound for the entire returned
root list on the original window. The split and stage premises already
pay the continuous clearance required by the root sum. -/
theorem split_root_quadrature (p y h q ordinal J k S H U : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hU : termValue U e ≤ termValue S e*termValue H e) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let ids := Finset.range (termValue (length R) e)
    let a := QuarticTaylorApproximation.anchor (termValue J e)
    let α := fun i => readGaussian (entry R (num i)) e+(a : ℂ)
    let b := readGaussian (leading (sndT T) q (fstT T) J k) e
    let M : ℝ := 1+‖b‖+(2+termValue H e)+(∑ i ∈ ids, ‖α i‖)
    let η := 1/(8*M^(ids.card+1))
    let s := termValue S e
    let u := termValue U e
    let height := (u : ℝ)/s
    let Y := termValue y e+termValue h e
    let B := (ids.card : ℝ)/η
    let L := (3*((Y : ℝ)^4+(termValue y e : ℝ)^4)/(termValue h e : ℝ))*B +
      (Y : ℝ)^2*((ids.card : ℝ)/η^2)
    let g := poleSum ids α
    let F := fun t => Complex.I*smoothingKernel (termValue y e) Y (termValue h e) (eulerPoint t)*g t
    ‖(∫ t in -height..height, F t) - sampledWindow p y h S H U e g‖ ≤
      (2*(u : ℝ))*(L/(s : ℝ)^2+
        B*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
          (6*(termValue h e : ℝ)*s*(2 : ℝ)^(termValue p e))) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let ids := Finset.range (termValue (length R) e)
  let a := QuarticTaylorApproximation.anchor (termValue J e)
  let α := fun i => readGaussian (entry R (num i)) e+(a : ℂ)
  let b := readGaussian (leading (sndT T) q (fstT T) J k) e
  let M : ℝ := 1+‖b‖+(2+termValue H e)+(∑ i ∈ ids, ‖α i‖)
  let η := 1/(8*M^(ids.card+1))
  have hM : 0 < M := by
    have hsum : 0 ≤ ∑ j ∈ ids, ‖α j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp only [M]
    linarith [norm_nonneg b,Nat.cast_nonneg (α := ℝ) (termValue H e)]
  have hη : 0 < η := one_div_pos.2 (mul_pos (by norm_num : (0 : ℝ) < 8) (pow_pos hM _))
  have hS' : (0 : ℝ) < termValue S e := by exact_mod_cast hS
  have hheight : (termValue U e : ℝ)/termValue S e ≤ termValue H e :=
    (div_le_iff₀ hS').2 (by rw [_root_.mul_comm]; exact_mod_cast hU)
  refine sampled_window_poles_error p y h S H U e ids α η hy hh hS hU hη ?_
  intro t ht
  have ht' : t ∈ Icc (-(termValue H e : ℝ)) (termValue H e) := by
    rw [neg_div] at ht
    exact ⟨(neg_le_neg hheight).trans ht.1,ht.2.trans hheight⟩
  exact split_root_clearance q ordinal J k H e valid hq ho hH hk hs t ht'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourContinuousMargin
