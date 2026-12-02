import IPRADerivations.AnalyticNumberTheory.GRH.QuarticCharacterReading
import IPRADerivations.AnalyticNumberTheory.GRH.QuarticCauchyName
import IPRADerivations.AnalyticNumberTheory.GRH.RootWeightReading
import IPRADerivations.AnalyticNumberTheory.GRH.OrderedDirichletSeries

/-!
# Standard-model reading of the normalized quartic samples

The four components of the literal evaluator read as finite sums of the
corresponding class coefficient times the original root weight. Reading
its Gaussian rational normalization identifies the actual table with a
rounded finite prefix of the associated Dirichlet L-series.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTableReading

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue term_subst naturalTerms naturalTerms_sound)
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.ConciseIPRA.Syn (var)
open StandardArithmetic
open QuarticCharacterReading (coefficient residueValue character character_natCast eval_qchP)
open QuarticCauchyName (tableValue sample sample_at clock nameF data)
open RationalSupMetric (numeratorOf denominatorOf)
open ComplexLogarithmRemainder (code re im)
open scoped Fm BigOperators Topology

variable {k : Nat}

private noncomputable def readInteger (u : ZT k) (e : Fin k → Nat) : ℝ :=
  (termValue u.pos e : ℝ) - (termValue u.neg e : ℝ)

private theorem readInteger_mul (u v : ZT k) (e : Fin k → Nat) :
    readInteger (u*v) e = readInteger u e * readInteger v e := by
  change (termValue (u.pos*v.pos+u.neg*v.neg) e : ℝ) -
    (termValue (u.pos*v.neg+u.neg*v.pos) e : ℝ) = _
  simp only [eval_add, eval_mul, Nat.cast_add, Nat.cast_mul, readInteger]
  ring

private theorem readInteger_nat (t : PTm k) (e : Fin k → Nat) :
    readInteger (ZT.ofNat t) e = (termValue t e : ℝ) := by
  simp only [readInteger, ZT.ofNat, eval_zero, Nat.cast_zero, _root_.sub_zero]

private theorem readInteger_eq (u v : ZT k) (e : Fin k → Nat)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] ZT.eq u v) : readInteger u e = readInteger v e := by
  have h' : termValue (u.pos + v.neg) e = termValue (v.pos + u.neg) e := StandardArithmetic.eval_eq e h
  rw [eval_add, eval_add] at h'
  have h'' : (termValue u.pos e : ℝ) + termValue v.neg e = termValue v.pos e + termValue u.neg e := by
    exact_mod_cast h'
  unfold readInteger
  linarith

private noncomputable def readRational (q : PTm k) (e : Fin k → Nat) : ℝ :=
  readInteger (numeratorOf q) e / (termValue (denominatorOf q) e : ℝ)

/-- Read the two exact normalized rationals in the original Gaussian code. -/
noncomputable def readGaussian (q : PTm k) (e : Fin k → Nat) : ℂ :=
  ⟨readRational (fstT q) e, readRational (sndT q) e⟩

private theorem readRational_congr {q r : PTm k} (e : Fin k → Nat)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] q ≐ r) : readRational q e = readRational r e := by
  simp only [readRational, readInteger, numeratorOf, denominatorOf]
  rw [StandardArithmetic.eval_eq e (congrFst (congrFst h)), StandardArithmetic.eval_eq e (congrSnd (congrFst h)),
    StandardArithmetic.eval_eq e (congrSucc (congrSnd h))]

private theorem readGaussian_congr {q r : PTm k} (e : Fin k → Nat)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] q ≐ r) : readGaussian q e = readGaussian r e :=
  Complex.ext (readRational_congr e (congrFst h)) (readRational_congr e (congrSnd h))

private theorem read_represented (q : PTm k) (u : ZT k) (D : PTm k) (e : Fin k → Nat)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] RationalArithmetic.represents q u D)
    (hD : 0 < termValue D e) : readRational q e = readInteger u e / (termValue D e : ℝ) := by
  have hd : 0 < (termValue (denominatorOf q) e : ℝ) := by
    rw [denominatorOf, eval_succ]
    positivity
  have ev := readInteger_eq _ _ e h
  simp only [readInteger_mul, readInteger_nat] at ev
  exact (div_eq_div_iff hd.ne' (by exact_mod_cast hD.ne')).2 ev.symm

private theorem read_code (x y : ZT k) (e : Fin k → Nat) :
    readInteger (re (code x y)) e = readInteger x e ∧ readInteger (im (code x y)) e = readInteger y e := by
  let xy := pairT (pairT x.pos x.neg) (pairT y.pos y.neg)
  have hx : ([] : List (Fm PTm k)) ⊢[PRAAx] fstT xy ≐ pairT x.pos x.neg := fst_pair _ _
  have hy : ([] : List (Fm PTm k)) ⊢[PRAAx] sndT xy ≐ pairT y.pos y.neg := snd_pair _ _
  have xr := StandardArithmetic.eval_eq e ((congrFst hx).eqTrans (fst_pair x.pos x.neg))
  have xi := StandardArithmetic.eval_eq e ((congrSnd hx).eqTrans (snd_pair x.pos x.neg))
  have yr := StandardArithmetic.eval_eq e ((congrFst hy).eqTrans (fst_pair y.pos y.neg))
  have yi := StandardArithmetic.eval_eq e ((congrSnd hy).eqTrans (snd_pair y.pos y.neg))
  change (↑(termValue (fstT (fstT xy)) e) - ↑(termValue (sndT (fstT xy)) e) = readInteger x e) ∧
    (↑(termValue (fstT (sndT xy)) e) - ↑(termValue (sndT (sndT xy)) e) = readInteger y e)
  rw [xr, xi, yr, yi]
  exact ⟨rfl, rfl⟩

private theorem read_ofGaussian (x y : ZT k) (D : PTm k) (e : Fin k → Nat)
    (hd : ([] : List (Fm PTm k)) ⊢[PRAAx] le one D) :
    readGaussian (GaussianRationalHorner.ofGaussian (code x y) D) e =
      ⟨readInteger x e / (termValue D e : ℝ), readInteger y e / (termValue D e : ℝ)⟩ := by
  have h := GaussianRationalHorner.ofGaussian_represents (code x y) D hd
  have hp : 0 < termValue D e := (holds_le _ _ e).1 (naturalTerms_sound hd e (by simp))
  apply Complex.ext
  · exact (read_represented _ _ D e h.andE₁ hp).trans (by rw [(read_code x y e).1])
  · exact (read_represented _ _ D e h.andE₂ hp).trans (by rw [(read_code x y e).2])

private theorem eval_rootWeight (K a b x : PTm k) (e : Fin k → Nat) :
    termValue (rootWeight K a b x) e =
      RootWeightReading.weight (termValue K e) (termValue a e) (termValue b e) (termValue x e) := by
  have raw : Syn.subst ![K,a,b,x] (rootWeight (var 0 : PTm 4) (var 1) (var 2) (var 3)) =
      rootWeight K a b x := by
    rw [subst_rootWeight]
    rfl
  rw [← raw, term_subst, RootWeightReading.weight]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem weighted_at (j : Fin 4) (i m K a b : PTm k) :
    ([] : List (Fm PTm k)) ⊢[PRAAx]
      inst2 (tabSerB rwG (quarticClass j)) i (pairT (qchP m) (pairT (pairT K (pairT a b)) m)) ≐
        rootWeight K a b (succ i) * inst2 (quarticClass j) (rem (succ i) (qchP m)) m := by
  let p := qchP m
  have absorb := quartic_unit (Γ := []) j (succ i) (Common.succ_pos _) (.eqRefl p)
  exact (et_ser_at rwG (quarticClass j) i p (pairT K (pairT a b)) m).eqTrans
    ((etl_ring_uwx _ _ _).eqTrans (congrMul (rwG_at K a b (succ i)) absorb.eqSymm))

set_option maxHeartbeats 1000000 in
private theorem eval_component (j : Fin 4) (N K m a b : PTm k) (e : Fin k → Nat) :
    termValue (quarticTableValues rwG (qchP m) m (pairT K (pairT a b)) N j) e =
      ∑ i ∈ Finset.range (termValue N e),
        RootWeightReading.weight (termValue K e) (termValue a e) (termValue b e) (i+1) *
          coefficient (quarticClass j) ((i+1) % (4*termValue m e+1)) (termValue m e) := by
  let p := qchP m
  let z := pairT p (pairT (pairT K (pairT a b)) m)
  let C := tabSerB rwG (quarticClass j)
  have hp : ([] : List (Fm PTm k)) ⊢[PRAAx] le one p := Order.lt_succ_of_le (zero_le _)
  have read : termValue (quarticTableValues rwG p m (pairT K (pairT a b)) N j) e = termValue (ap2 (sumF C) N z) e :=
    StandardArithmetic.eval_eq e (tab_eval_pos rwG (quarticClass j) (quarticClass (j+2)) hp)
  rw [read, eval_sumF]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let sh (t : PTm k) := Syn.shift t
  let ee : Fin (k+1) → Nat := Fin.cases i e
  have shiftP : sh p = qchP (sh m) := by
    simp only [sh, p, qchP, Syn.shift, PTm.subst_mul, two, one, PTm.subst_zero, PTm.subst_succ]
  have shiftZ : sh z = pairT (qchP (sh m)) (pairT (pairT (sh K) (pairT (sh a) (sh b))) (sh m)) := by
    simp only [z, sh, shift_pairT, shiftP]
  have h := StandardArithmetic.eval_eq ee (weighted_at j (var 0) (sh m) (sh K) (sh a) (sh b))
  change termValue (inst2 C (var 0) (pairT (qchP (sh m)) (pairT (pairT (sh K) (pairT (sh a) (sh b))) (sh m)))) ee = _ at h
  rw [← shiftZ] at h
  have hp' : 0 < termValue (qchP (sh m)) ee := by rw [eval_qchP]; positivity
  have red : termValue (rem (succ (var 0)) (qchP (sh m))) ee = (i+1) % (4*termValue m e+1) := by
    rw [eval_rem _ _ _ hp', eval_qchP, eval_succ, eval_var]
    simp only [ee, sh, eval_shift, Fin.cases_zero]
  simp only [eval_inst2, eval_mul, eval_rootWeight, red, eval_succ, sh, eval_var, coefficient] at h ⊢
  simpa only [ee, eval_shift, Fin.cases_zero] using h

/-- The standard value of the actual normalized table equals the rounded Dirichlet prefix. -/
theorem tableValue_eq_roundedPrefix (N K m a b : PTm k) (e : Fin k → Nat)
    (hp : Nat.Prime (4*termValue m e+1)) :
    readGaussian (tableValue N K (qchP m) m a b) e =
      RootWeightReading.roundedPrefix (fun n => character (termValue m e) hp n)
        (termValue N e) (termValue K e) (termValue a e) (termValue b e) := by
  let U := quarticTableValues rwG (qchP m) m (pairT K (pairT a b)) N
  change readGaussian (GaussianRationalHorner.ofGaussian (code ⟨U 0,U 2⟩ ⟨U 1,U 3⟩) (pw two K)) e = _
  rw [read_ofGaussian _ _ _ _ (pw_one_le (le_succ_self one) K)]
  simp only [RootWeightReading.roundedPrefix, eval_pw, eval_two, readInteger, U, eval_component,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_mul,
    show quarticClass 0 = quartC0 from rfl, show quarticClass 1 = quartC1 from rfl,
    show quarticClass 2 = quartC2 from rfl, show quarticClass 3 = quartC3 from rfl]
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, character_natCast, residueValue,
      Complex.ofReal_re, Complex.ofReal_im]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    ring
  · simp only [Complex.im_sum, Complex.mul_im, character_natCast, residueValue,
      Complex.ofReal_re, Complex.ofReal_im]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    ring

/-- Read a call of the original PR sampler as the rounded prefix at its selected cutoff and precision. -/
theorem sample_eq_roundedPrefix (s m a b : PTm k) (e : Fin k → Nat)
    (hp : Nat.Prime (4*termValue m e+1)) :
    let t := termValue (clock (qchP m) s) e
    readGaussian (ap2 nameF s (data (qchP m) m a b)) e =
      RootWeightReading.roundedPrefix (fun n => character (termValue m e) hp n)
        (2^(termValue b e*t)) (termValue b e*t+t) (termValue a e) (termValue b e) := by
  change readGaussian (ap2 nameF s (data (qchP m) m a b)) e = _
  rw [readGaussian_congr e (sample_at s (qchP m) m a b)]
  unfold sample
  rw [tableValue_eq_roundedPrefix _ _ m a b e hp]
  simp only [eval_pw, eval_two, eval_mul, eval_add]

/-- The standard Gaussian value of one literal observation of the PR sampler. -/
noncomputable def standardSample (s m a b : Nat) : ℂ :=
  readGaussian (ap2 nameF (var 0 : PTm 4) (data (qchP (var 1)) (var 1) (var 2) (var 3))) ![s,m,a,b]

/-- The four equal class totals give mean zero over a period of the actual quartic table. -/
theorem character_period_sum (m : Nat) (hp : Nat.Prime (4*m+1)) :
    ∑ x : ZMod (4*m+1), character m hp x = 0 := by
  letI : NeZero (4*m+1) := ⟨by omega⟩
  let M : PTm 1 := var 0
  let e : Fin 1 → Nat := ![m]
  have hp' : naturalTerms.Holds (Primes.prime (qchP M)) e :=
    holds_prime_of_prime _ _ (by simpa only [eval_qchP, eval_var, M, e, Matrix.cons_val_zero] using hp)
  have h := quart_orth (Γ := [Primes.prime (qchP M)]) Prf.hyp0 (.eqRefl (qchP M))
  have readSum (C : PTm 2)
      (hc : [Primes.prime (qchP M)] ⊢[PRAAx] ap2 (sumF C) (qchP M) M ≐ M) :
      ∑ i ∈ Finset.range (4*m+1), coefficient C i m = m := by
    have read := eval_eq_single e hp' hc
    simpa only [eval_sumF, eval_qchP, eval_var, M, e, Matrix.cons_val_zero, coefficient] using read
  have characters :
      (∑ i ∈ Finset.range (4*m+1), character m hp (i : ZMod (4*m+1))) =
        ∑ i ∈ Finset.range (4*m+1), residueValue m i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [character_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
  rw [← OrderedDirichletSeries.sum_range_natCast_eq_sum, characters]
  apply Complex.ext
  · simp only [Complex.re_sum, residueValue, Complex.zero_re, Finset.sum_sub_distrib,
      ← Nat.cast_sum, readSum _ h.andE₁, readSum _ h.andE₂.andE₂.andE₁, sub_self]
  · simp only [Complex.im_sum, residueValue, Complex.zero_im, Finset.sum_sub_distrib,
      ← Nat.cast_sum, readSum _ h.andE₂.andE₁, readSum _ h.andE₂.andE₂.andE₂, sub_self]

open Filter in
/-- At every positive rational real exponent the actual quartic samples converge to the continued L-function. -/
theorem standardSample_tendsto_LFunction_positive (m a b : Nat) (hp : Nat.Prime (4*m+1))
    (hb : 0 < b) (hs : 0 < (a : ℝ) / (b : ℝ)) :
    let u := (a : ℝ) / (b : ℝ)
    Tendsto (fun s => standardSample s m a b) atTop (nhds ((character m hp).LFunction (u : ℂ))) := by
  letI : NeZero (4*m+1) := ⟨by omega⟩
  let t (s : Nat) := termValue (clock (qchP (var 1 : PTm 4)) (var 0)) ![s,m,a,b]
  have cofinal : Tendsto t atTop atTop := by
    refine tendsto_atTop_mono (fun s => ?_) tendsto_id
    dsimp only [t]
    rw [clock, eval_add, eval_var]
    change s ≤ s + _
    omega
  let χ := character m hp
  have hseries := OrderedDirichletSeries.tendsto_LFunction (χ : ZMod (4*m+1) → ℂ) 1
    (character_period_sum m hp) (fun _ => χ.norm_le_one _) (show 0 < (Complex.ofReal ((a : ℝ) / (b : ℝ))).re by
      simpa only [Complex.ofReal_re] using hs)
  have h := (RootWeightReading.roundedPrefix_tendsto_of_ordered (χ ·) a b hb
    (fun n => χ.norm_le_one n) hseries).comp cofinal
  refine h.congr (fun s => ?_)
  exact (sample_eq_roundedPrefix (var 0 : PTm 4) (var 1) (var 2) (var 3) ![s,m,a,b] hp).symm

open Filter in
/-- At positive rational exponents above one the actual quartic samples converge to Mathlib's L-function. -/
theorem standardSample_tendsto_LFunction (m a b : Nat) (hp : Nat.Prime (4*m+1))
    (hb : 0 < b) (hs : 1 < (a : ℝ) / (b : ℝ)) :
    let u := (a : ℝ) / (b : ℝ)
    Tendsto (fun s => standardSample s m a b) atTop (nhds ((character m hp).LFunction (u : ℂ))) := by
  exact standardSample_tendsto_LFunction_positive m a b hp hb (_root_.lt_trans zero_lt_one hs)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTableReading
