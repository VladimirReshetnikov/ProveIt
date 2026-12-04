import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.HarmonicHigherLayers

/-!
# The first-layer harmonic sum grouped by ordinary prime progressions

The totient divisor identity groups the verified gcd exponent by progression
moduli. Both sums retain the same harmonic mesh and factorial denominator.
The principal progression adds the harmonic weight of two to the odd-prime
progression. The closed GRH receiver divides the first-layer allowance by
the total totient weight, leaving only the signed progression estimates.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage RiemannIPRA
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Signum (sg sg_succ sg_zero)
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms

variable {k : Nat} {Γ : List (Fm PTm k)}

private abbrev maskedPrimeHarmonic (p mesh : PTm k) : PTm k :=
  sg (ap1 primeCode p) * inst2 wt p mesh

private abbrev progressionBit (p r : PTm k) : PTm k :=
  eqb (rem (monus p (succ zero)) r) zero

private abbrev progressionHarmonicTerm (p r mesh : PTm k) : PTm k :=
  progressionBit p r * maskedPrimeHarmonic p mesh

private abbrev divisorPhi (r m : PTm k) : PTm k := eqb (rem m r) zero * phi r

/-- A prime in residue 1 modulo r contributes its harmonic numerator.
The parameter is the pair of r and the packed harmonic mesh. -/
abbrev harmonicProgressionBody : PTm 2 :=
  progressionHarmonicTerm (var 0) (fstT (var 1)) (sndT (var 1))

/-- Harmonic numerator sum for ordinary primes up to y that are 1 modulo r. -/
abbrev harmonicProgression (M F y r : PTm k) : PTm k :=
  ap2 (sumF harmonicProgressionBody) (succ y) (pairT r (pairT M F))

private abbrev progressionMatrix : PTm 3 :=
  divisorPhi (var 1) (fstT (var 2)) * progressionHarmonicTerm (var 0) (var 1) (sndT (var 2))

private abbrev divisorProgressionBody : PTm 2 :=
  divisorPhi (var 0) (fstT (sndT (var 1))) *
    ap2 (sumF harmonicProgressionBody) (fstT (var 1)) (pairT (var 0) (sndT (sndT (var 1))))

/-- Totient-weighted sum of the harmonic progression sums over divisors of m. -/
abbrev harmonicDivisorProgression (M F m y : PTm k) : PTm k :=
  ap2 (sumF divisorProgressionBody) (succ m) (pairT (succ y) (pairT m (pairT M F)))

private theorem shift_masked_prime (p z : PTm k) :
    Syn.shift (maskedPrimeHarmonic p z) = maskedPrimeHarmonic (Syn.shift p) (Syn.shift z) := by
  simp only [maskedPrimeHarmonic, Syn.shift, PTm.subst_mul, sg, subst_ap1, PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_inst2]

private theorem shift_divisor_phi (r m : PTm k) :
    Syn.shift (divisorPhi r m) = divisorPhi (Syn.shift r) (Syn.shift m) := by
  simp only [divisorPhi, rem, phi, Syn.shift, PTm.subst_mul, subst_eqb, subst_ap2, ConciseIPRA.PTm.subst_zero]

private theorem shift_pred_term (p : PTm k) :
    Syn.shift (monus p (succ zero)) = monus (Syn.shift p) (succ zero) := by
  simp only [Syn.shift, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem congr_divisor_phi (r : PTm k) {m m' : PTm k} (h : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] divisorPhi r m ≐ divisorPhi r m' :=
  congrMul (Common.congrEqb (congrAp2 remF h (.eqRefl _)) (.eqRefl _)) (.eqRefl _)

private theorem congr_progression_term {p r r' mesh mesh' : PTm k}
    (hr : Γ ⊢[PRAAx] r ≐ r') (hm : Γ ⊢[PRAAx] mesh ≐ mesh') :
    Γ ⊢[PRAAx] progressionHarmonicTerm p r mesh ≐ progressionHarmonicTerm p r' mesh' :=
  congrMul (Common.congrEqb (congrAp2 remF (.eqRefl _) hr) (.eqRefl _))
    (congrMul (.eqRefl _) (congrInst2 wt (.eqRefl _) hm))

private theorem inst3_progression_matrix (p r z : PTm k) :
    inst3 progressionMatrix p r z = divisorPhi r (fstT z) * progressionHarmonicTerm p r (sndT z) := by
  simp [inst3, progressionMatrix, progressionHarmonicTerm, progressionBit, maskedPrimeHarmonic,
    divisorPhi, sg, rem, phi]

private theorem inst2_progression_body (p z : PTm k) :
    inst2 harmonicProgressionBody p z = progressionHarmonicTerm p (fstT z) (sndT z) := by
  simp [inst2, harmonicProgressionBody, progressionHarmonicTerm, progressionBit, maskedPrimeHarmonic,
    sg, rem, Syn.subst_subst]
  congr 3
  funext i
  fin_cases i <;> simp

private theorem matrix_cell (p r m mesh : PTm k) :
    Γ ⊢[PRAAx] inst3 progressionMatrix p r (pairT m mesh) ≐
      divisorPhi r m * progressionHarmonicTerm p r mesh := by
  rw [inst3_progression_matrix]
  exact congrMul (congr_divisor_phi r (fst_pair _ _))
    (congr_progression_term (.eqRefl _) (snd_pair _ _))

private theorem progression_cell (p r mesh : PTm k) :
    Γ ⊢[PRAAx] inst2 harmonicProgressionBody p (pairT r mesh) ≐ progressionHarmonicTerm p r mesh := by
  rw [inst2_progression_body]
  exact congr_progression_term (fst_pair _ _) (snd_pair _ _)

private theorem masked_prime_row (p m z : PTm k) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] inst2 (oB progressionMatrix) p (pairT (succ m) (pairT m z)) ≐
      maskedPrimeHarmonic p z * gcd m (monus p (succ zero)) := by
  have scaled := sum_scale_bounded (Γ := Γ) (rowB progressionMatrix) GcdPhiSum.gB
    (succ m) (maskedPrimeHarmonic p z) (pairT m (monus p (succ zero))) (pairT p (pairT m z))
    (.allI (.impI (by
      simp only [shift_pairT, shift_pred_term, shift_masked_prime, inst2_rowB]
      let P := Syn.shift p
      let M := Syn.shift m
      let Z := Syn.shift z
      let r : PTm (k + 1) := var 0
      let Δ := lt (var 0) (Syn.shift (succ m)) :: Γ.map Fm.shift
      have e := (congrInst3 (Γ := Δ) progressionMatrix (fst_pair P (pairT M Z)) (.eqRefl r)
        (snd_pair P (pairT M Z))).eqTrans (matrix_cell P r M Z)
      refine e.eqTrans (.eqTrans ?_ (congrMul (.eqRefl _) (GcdPhiSum.gB_at r M (monus P (succ zero))).eqSymm))
      dsimp only [divisorPhi, progressionHarmonicTerm, progressionBit]
      ipra_ring)))
  exact (oB_at progressionMatrix p (succ m) (pairT m z)).eqTrans
    (scaled.eqTrans (congrMul (.eqRefl _) (GcdPhiSum.gcd_phi_sum (Common.pos_of_one_le hm) (le_refl m))))

private theorem progression_column (r m y mesh : PTm k) :
    Γ ⊢[PRAAx] inst2 (pB progressionMatrix) r (pairT (succ y) (pairT m mesh)) ≐
      divisorPhi r m * ap2 (sumF harmonicProgressionBody) (succ y) (pairT r mesh) := by
  have scaled := sum_scale_bounded (Γ := Γ) (colB progressionMatrix) harmonicProgressionBody (succ y)
    (divisorPhi r m) (pairT r mesh) (pairT r (pairT m mesh)) (.allI (.impI (by
      simp only [shift_pairT, shift_divisor_phi, inst2_colB]
      let R := Syn.shift r
      let M := Syn.shift m
      let Z := Syn.shift mesh
      let p : PTm (k + 1) := var 0
      let Δ := lt (var 0) (Syn.shift (succ y)) :: Γ.map Fm.shift
      have e := congrInst3 (Γ := Δ) progressionMatrix (.eqRefl p)
        (fst_pair R (pairT M Z)) (snd_pair R (pairT M Z))
      exact e.eqTrans ((matrix_cell p R M Z).eqTrans
        (congrMul (.eqRefl _) (progression_cell p R Z).eqSymm)))))
  exact (pB_at progressionMatrix r (succ y) (pairT m mesh)).eqTrans scaled

private theorem divisor_progression_at (r m y z : PTm k) :
    Γ ⊢[PRAAx] inst2 divisorProgressionBody r (pairT (succ y) (pairT m z)) ≐
      divisorPhi r m * ap2 (sumF harmonicProgressionBody) (succ y) (pairT r z) := by
  have shape : inst2 divisorProgressionBody r (pairT (succ y) (pairT m z)) =
      divisorPhi r (fstT (sndT (pairT (succ y) (pairT m z)))) *
      ap2 (sumF harmonicProgressionBody) (fstT (pairT (succ y) (pairT m z)))
        (pairT r (sndT (sndT (pairT (succ y) (pairT m z))))) := by
    simp [inst2, divisorProgressionBody, divisorPhi, rem, phi]
  rw [shape]
  have rest := snd_pair (Γ := Γ) (succ y) (pairT m z)
  have m' := (congrFst rest).eqTrans (fst_pair m z)
  have z' := (congrSnd rest).eqTrans (snd_pair m z)
  exact congrMul (congr_divisor_phi r m') (congrAp2 (sumF harmonicProgressionBody)
    (fst_pair _ _) (congrPairT (.eqRefl _) z'))


private theorem first_harmonic_cell (p M F m y : PTm k)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] bodyAt (harmonicWeightedBody firstWeightExponent) p
      (harmonicLayerEnv M F (five m zero zero (succ zero) y)) ≐
      maskedPrimeHarmonic p (pairT M F) * gcd m (monus p (succ zero)) := by
  have read := read_harmonic_weighted_body (Γ := Γ) firstWeightExponent p M F
    (five m zero zero (succ zero) y)
  refine .orE (zero_or_succ (ap1 primeCode p)) ?_ ?_
  · let Δ := (ap1 primeCode p ≐ zero) :: Γ
    have bit : Δ ⊢[PRAAx] sg (ap1 primeCode p) ≐ zero := (Common.congrSg Prf.hyp0).eqTrans sg_zero
    exact (read.wk.eqTrans (mul_eq_zero_of_left (literal_first_exponent_nonprime p m y Prf.hyp0))).eqTrans
      (mul_eq_zero_of_left (mul_eq_zero_of_left bit)).eqSymm
  · let Δ := (ap1 primeCode p ≐ succ (pred (ap1 primeCode p))) :: Γ
    have bit : Δ ⊢[PRAAx] sg (ap1 primeCode p) ≐ one := (Common.congrSg Prf.hyp0).eqTrans (sg_succ _)
    have readMasked : Δ ⊢[PRAAx] maskedPrimeHarmonic p (pairT M F) ≐ harmonicLogNumerator M p F :=
      (mul_eq_of_left_one bit).eqTrans (harmonic_log_numerator_read_weight M p F)
    exact (read.wk.eqTrans (congrMul (literal_first_exponent_gcd p m y
      (Common.one_le_of_pos Prf.hyp0) hm.wk) (.eqRefl _))).eqTrans
        ((mul_comm _ _).eqTrans (congrMul readMasked.eqSymm (.eqRefl _)))

private theorem shift_layer_env (M F m y : PTm k) :
    (fun i => Syn.shift (harmonicLayerEnv M F (five m zero zero (succ zero) y) i)) =
      harmonicLayerEnv (Syn.shift M) (Syn.shift F) (five (Syn.shift m) zero zero (succ zero) (Syn.shift y)) := by
  funext i
  fin_cases i <;> first
    | rfl
    | change Syn.shift (zero : PTm k) = zero; simp [Syn.shift]
    | change Syn.shift (succ (zero : PTm k)) = succ zero; simp [Syn.shift]

/-- The literal first-layer harmonic table equals the divisor sum of the
ordinary harmonic progression tables at one shared mesh and denominator. -/
theorem harmonic_first_layer_progressions (M F m y : PTm k) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] harmonicFirstLayer M F m y ≐ harmonicDivisorProgression M F m y := by
  let mesh := pairT M F
  let x := pairT m mesh
  have rows := agg_eq_sum (Γ := Γ) (harmonicWeightedBody firstWeightExponent) (oB progressionMatrix)
    (harmonicLayerEnv M F (five m zero zero (succ zero) y)) (pairT (succ m) x) (y + num 1) (by
      erw [shift_layer_env M F m y]
      simp only [x, mesh, shift_pairT, shift_succ'']
      have pos : (lt (var 0) (Syn.shift (y + num 1)) :: Γ.map Fm.shift) ⊢[PRAAx]
          le one (Syn.shift m) := (Order.shift_one_le hm).wk
      exact (first_harmonic_cell _ _ _ _ _ pos).eqTrans (masked_prime_row _ _ _ pos).eqSymm)
  have bound : Γ ⊢[PRAAx] y + num 1 ≐ succ y := (succ_eq_add_one _).eqSymm
  have cols := sum_congr_bounded (Γ := Γ) (pB progressionMatrix) divisorProgressionBody
    (pairT (succ y) x) (pairT (succ y) x) (succ m) (.allI (.impI (by
      simp only [x, shift_pairT, shift_succ'']
      exact (progression_column _ _ _ _).eqTrans (divisor_progression_at _ _ _ _).eqSymm)))
  exact rows.eqTrans ((congrAp2 (sumF (oB progressionMatrix)) bound (.eqRefl _)).eqTrans
    ((fubini progressionMatrix (succ y) (succ m) x).eqTrans cols))


private abbrev maskedPrimeBody : PTm 2 := maskedPrimeHarmonic (var 0) (var 1)

private theorem inst2_masked_prime (p z : PTm k) :
    inst2 maskedPrimeBody p z = maskedPrimeHarmonic p z := by
  simp [inst2, maskedPrimeBody, maskedPrimeHarmonic, sg, Syn.subst_subst]
  congr 2
  funext i
  fin_cases i <;> simp

/-- At modulus one the progression is the unfiltered sum over all primes. -/
theorem harmonic_progression_one (M F y : PTm k) :
    Γ ⊢[PRAAx] harmonicProgression M F y one ≐
      ap2 (sumF maskedPrimeBody) (succ y) (pairT M F) := by
  refine sum_congr_bounded harmonicProgressionBody maskedPrimeBody
    (pairT one (pairT M F)) (pairT M F) (succ y) (.allI (.impI ?_))
  have oneShift : Syn.shift (one : PTm k) = one := by simp [Syn.shift]
  simp only [shift_pairT, oneShift, inst2_masked_prime]
  exact (progression_cell _ _ _).eqTrans (mul_eq_of_left_one (eqb_of_eq (rem_one _)))


private theorem pred_rem_two_of_not_dvd {p : PTm k}
    (h : Γ ⊢[PRAAx] neg (dvd (num 2) p)) :
    Γ ⊢[PRAAx] rem (monus p (succ zero)) (num 2) ≐ zero := by
  let r := rem p (num 2)
  have d := div_mod (Γ := Γ) p (succ zero)
  have parity : Γ ⊢[PRAAx] r ≐ one := by
    refine .orE (zero_or_succ r) (.botE _ (.impE h.wk Prf.hyp0)) ?_
    exact le_antisymm (Order.le_of_lt_succ d.andE₂.wk) (Common.one_le_of_pos Prf.hyp0)
  have p' := d.andE₁.eqTrans (congrAdd (.eqRefl _) parity)
  have pred := (congrMonus p' (.eqRefl _)).eqTrans (add_monus _ _)
  exact (congrAp2 remF pred (.eqRefl _)).eqTrans (dvd_of_eq (.eqRefl _))

private theorem prime_code_at_two : Γ ⊢[PRAAx] ap1 primeCode (num 2) ≐ one := by
  have q := (aggAt_bound_congr (Γ := Γ) .everyBit primeBody ![num 2] (monus_self (num 2))).eqTrans
    (agg_zero_everyBit _ _)
  exact (readPrimeCode _).eqTrans
    ((congrMul (leBit_of_le (le_refl _)) q).eqTrans (one_mul one))

private theorem masked_prime_at_two (M F : PTm k) :
    Γ ⊢[PRAAx] maskedPrimeHarmonic (num 2) (pairT M F) ≐ harmonicLogNumerator M (num 2) F :=
  (mul_eq_of_left_one ((Common.congrSg prime_code_at_two).eqTrans (sg_succ zero))).eqTrans
    (harmonic_log_numerator_read_weight M (num 2) F)

private theorem principal_cell_split (p z : PTm k) :
    Γ ⊢[PRAAx] maskedPrimeHarmonic p z ≐
      progressionHarmonicTerm p (num 2) z + eqb (num 2) p * maskedPrimeHarmonic p z := by
  let w := maskedPrimeHarmonic p z
  refine .orE (zero_or_succ (ap1 primeCode p)) ?_ ?_
  · let Δ := (ap1 primeCode p ≐ zero) :: Γ
    have w0 : Δ ⊢[PRAAx] w ≐ zero :=
      mul_eq_zero_of_left ((Common.congrSg Prf.hyp0).eqTrans sg_zero)
    exact w0.eqTrans ((congrAdd (mul_eq_zero_of_right w0) (mul_eq_zero_of_right w0)).eqTrans
      (zero_add zero)).eqSymm
  · let Δ := (ap1 primeCode p ≐ succ (pred (ap1 primeCode p))) :: Γ
    have prime : Δ ⊢[PRAAx] le one (ap1 primeCode p) := Common.one_le_of_pos Prf.hyp0
    refine .orE (lt_or_eq_of_le (test_facts prime).andE₁) ?_ ?_
    · have hlt : (lt (num 2) p :: Δ) ⊢[PRAAx] lt (num 2) p := Prf.hyp0
      have hn := no_div_of_test prime.wk (le_refl (num 2)) hlt
      have on := eqb_of_eq (pred_rem_two_of_not_dvd hn)
      have off := eqb_of_ne (Common.ne_of_lt hlt)
      exact ((congrAdd (mul_eq_of_left_one on) (mul_eq_zero_of_left off)).eqTrans (add_zero _)).eqSymm
    · have hp : ((num 2 ≐ p) :: Δ) ⊢[PRAAx] num 2 ≐ p := Prf.hyp0
      have r : ((num 2 ≐ p) :: Δ) ⊢[PRAAx] rem (monus p (succ zero)) (num 2) ≐ one :=
        (congrAp2 remF ((congrMonus hp.eqSymm (.eqRefl _)).eqTrans
          ((succ_monus_succ _ _).eqTrans (monus_zero _))) (.eqRefl _)).eqTrans (rem_one_p (le_refl (num 2)))
      have off := (Common.congrEqb r (.eqRefl _)).eqTrans (eqb_of_ne (Order.ne_symm (Common.ne_of_lt (zero_lt_succ zero))))
      exact ((congrAdd (mul_eq_zero_of_left off) (mul_eq_of_left_one (eqb_of_eq hp))).eqTrans
        (zero_add _)).eqSymm

private theorem principal_delta_cell (p z : PTm k) :
    Γ ⊢[PRAAx] inst2 (dB maskedPrimeBody) p (pairT (num 2) z) ≐ eqb (num 2) p * maskedPrimeHarmonic p z := by
  rw [inst2_dB]
  have rd := congrInst2 maskedPrimeBody (Prf.eqRefl (Γ := Γ) p) (snd_pair (num 2) z)
  simp only [inst2_masked_prime] at rd ⊢
  exact congrMul (Common.congrEqb (fst_pair _ _) (.eqRefl _)) rd

/-- The principal progression differs from the odd-prime progression by
exactly the harmonic numerator of two at both physical cutoffs. -/
theorem harmonic_progression_one_two (M F y : PTm k) (hy : Γ ⊢[PRAAx] le (num 2) y) :
    Γ ⊢[PRAAx] harmonicProgression M F y one ≐
      harmonicProgression M F y (num 2) + harmonicLogNumerator M (num 2) F := by
  let z := pairT M F
  let N := succ y
  have split := sum_congr_bounded (Γ := Γ) maskedPrimeBody
    (addBody harmonicProgressionBody (dB maskedPrimeBody)) z (pairT (num 2) z) N (.allI (.impI (by
      have twoShift : Syn.shift (num 2 : PTm k) = num 2 := by simp [Syn.shift]
      simp only [shift_pairT, twoShift, inst2_masked_prime, inst2_addBody]
      exact (principal_cell_split _ _).eqTrans (congrAdd (progression_cell _ _ _).eqSymm
        (principal_delta_cell _ _).eqSymm))))
  have delta := (sum_delta (Γ := Γ) maskedPrimeBody (x := z) (Order.lt_succ_of_le hy)).eqTrans
    (by rw [inst2_masked_prime]; exact masked_prime_at_two M F)
  exact (harmonic_progression_one M F y).eqTrans (split.eqTrans
    ((sum_add harmonicProgressionBody (dB maskedPrimeBody) N (pairT (num 2) z)).eqTrans
      (congrAdd (.eqRefl _) delta)))


/-- The signed ordinary-progression estimate at the given harmonic mesh. -/
abbrev harmonicProgressionGap (Q M F n r : PTm k) : Fm PTm k :=
  let a := harmonicProgression M F n r
  let b := harmonicProgression M F (num 2 * n) r
  let C := Q * harmonicLogNumerator M (num 2) F
  le b (num 2 * a + C) ⋏ le (num 2 * a) (b + C)

private theorem divisor_phi_scale {r m a b : PTm k} (h : Γ ⊢[PRAAx] dvd r m ⟶ le a b) :
    Γ ⊢[PRAAx] le (divisorPhi r m * a) (divisorPhi r m * b) := by
  refine .orE (eq_or_ne (rem m r) zero)
    (mul_le_mul_left (divisorPhi r m) (Prf.impE h.wk Prf.hyp0)) ?_
  let Δ := neg (rem m r ≐ zero) :: Γ
  have z : Δ ⊢[PRAAx] divisorPhi r m ≐ zero := mul_eq_zero_of_left (eqb_of_ne Prf.hyp0)
  exact le_congr (mul_eq_zero_of_left z).eqSymm (mul_eq_zero_of_left z).eqSymm (le_refl zero)

private theorem divisor_progression_comparison (M F m x y a b C : PTm k)
    (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] Fm.all (dvd (var 0) (Syn.shift m) ⟶
      le (Syn.shift a * harmonicProgression (Syn.shift M) (Syn.shift F) (Syn.shift x) (var 0))
        (Syn.shift b * harmonicProgression (Syn.shift M) (Syn.shift F) (Syn.shift y) (var 0) +
          Syn.shift C))) :
    Γ ⊢[PRAAx] le (a * harmonicDivisorProgression M F m x)
      (b * harmonicDivisorProgression M F m y + C * m) := by
  let mesh := pairT M F
  let v := pairT m mesh
  have mass := AnalyticNumberTheory.SumPhi.sum_phi_at (Common.pos_of_one_le hm)
  have bounds := sum_scaled_le_weighted_pair (Γ := Γ) divisorProgressionBody divisorProgressionBody
    AnalyticNumberTheory.SumPhi.dpB a b C (pairT (succ x) v) (pairT (succ y) v) m (succ m)
    (.allI (.impI (by
      simp only [v, mesh, shift_pairT, shift_succ'', AnalyticNumberTheory.SumPhi.inst2_dp]
      let Δ := lt (var 0) (Syn.shift (succ m)) :: Γ.map Fm.shift
      let r : PTm (k + 1) := var 0
      let z := pairT (Syn.shift M) (Syn.shift F)
      let w := divisorPhi r (Syn.shift m)
      let P := harmonicProgression (Syn.shift M) (Syn.shift F) (Syn.shift x) r
      let R := harmonicProgression (Syn.shift M) (Syn.shift F) (Syn.shift y) r
      have left := divisor_progression_at (Γ := Δ) r (Syn.shift m) (Syn.shift x) z
      have right := divisor_progression_at (Γ := Δ) r (Syn.shift m) (Syn.shift y) z
      have lr : Δ ⊢[PRAAx] w * (Syn.shift a * P) ≐ Syn.shift a * (w * P) := by ipra_ring
      have rr : Δ ⊢[PRAAx] w * (Syn.shift b * R + Syn.shift C) ≐
          Syn.shift b * (w * R) + Syn.shift C * w := by ipra_ring
      exact le_congr (lr.eqTrans (congrMul (.eqRefl _) left.eqSymm))
        (rr.eqTrans (congrAdd (congrMul (.eqRefl _) right.eqSymm) (.eqRefl _)))
        (divisor_phi_scale h.allOpen.wk))))
  exact le_congr (.eqRefl _) (congrAdd (.eqRefl _) (congrMul (.eqRefl _) mass)) bounds

/-- Sum the two progression estimates with the exact totient divisor weights.
The common harmonic scale and denominator are used on both sides. -/
theorem harmonic_divisor_progression_gap {Q M F m n : PTm k}
    (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] Fm.all (dvd (var 0) (Syn.shift m) ⟶
      harmonicProgressionGap (Syn.shift Q) (Syn.shift M) (Syn.shift F) (Syn.shift n) (var 0))) :
    let a := harmonicDivisorProgression M F m n
    let b := harmonicDivisorProgression M F m (num 2 * n)
    let U := harmonicLogNumerator M (num 2) F
    Γ ⊢[PRAAx] le b (a + a + (Q * m) * U) ⋏ le (a + a) (b + (Q * m) * U) := by
  let X := num 2 * n
  let U := harmonicLogNumerator M (num 2) F
  let a := harmonicDivisorProgression M F m n
  let b := harmonicDivisorProgression M F m X
  have shX : Syn.shift X = num 2 * Syn.shift n := by
    simp only [X, Syn.shift, PTm.subst_mul, PTm.subst_num]
  have shC : Syn.shift (Q * U) = Syn.shift Q * harmonicLogNumerator (Syn.shift M) (num 2) (Syn.shift F) := by
    simp only [U, harmonicLogNumerator, Syn.shift, PTm.subst_mul, PTm.subst_monus, PTm.subst_num, subst_ap2]
  have sh1 : Syn.shift (one : PTm k) = one := by simp [Syn.shift]
  have sh2 : Syn.shift (num 2 : PTm k) = num 2 := by simp [Syn.shift]
  have fw := divisor_progression_comparison M F m X n one (num 2) (Q * U) hm (.allI (.impI (by
    rw [shX, shC, sh1, sh2]
    exact le_congr (one_mul _).eqSymm (.eqRefl _) (Prf.impE h.allOpen.wk Prf.hyp0).andE₁)))
  have bw := divisor_progression_comparison M F m n X (num 2) one (Q * U) hm (.allI (.impI (by
    rw [shX, shC, sh1, sh2]
    exact le_congr (.eqRefl _) (congrAdd (one_mul _).eqSymm (.eqRefl _)) (Prf.impE h.allOpen.wk Prf.hyp0).andE₂)))
  have e : Γ ⊢[PRAAx] (Q * U) * m ≐ (Q * m) * U := by ipra_ring
  exact .andI
    (le_congr (one_mul b) (congrAdd (by ipra_ring) e) fw)
    (le_congr (by ipra_ring) (congrAdd (one_mul b) e) bw)


private theorem principal_gap_add_unit {Q a b U : PTm k}
    (h : Γ ⊢[PRAAx] le b (num 2 * a + Q * U) ⋏ le (num 2 * a) (b + Q * U)) :
    Γ ⊢[PRAAx] le (b + U) (num 2 * (a + U) + succ Q * U) ⋏
      le (num 2 * (a + U)) (b + U + succ Q * U) := by
  have hf := h.andE₁
  have hb := h.andE₂
  refine .andI ?_ ?_
  · ipra_le sl hf + 2 * 𝔞 U
  · ipra_le sl hb

/-- The odd-prime signed estimate gives the principal signed estimate with
one additional harmonic dyadic unit. -/
theorem harmonic_principal_gap {Q M F n : PTm k} (hn : Γ ⊢[PRAAx] le (num 2) n)
    (h : Γ ⊢[PRAAx] harmonicProgressionGap Q M F n (num 2)) :
    Γ ⊢[PRAAx] harmonicProgressionGap (succ Q) M F n one := by
  have hX : Γ ⊢[PRAAx] le (num 2) (num 2 * n) := by ipra_le 2 * sl hn + 2
  have l := (harmonic_progression_one_two M F n hn).eqSymm
  have r := (harmonic_progression_one_two M F (num 2 * n) hX).eqSymm
  have u := principal_gap_add_unit h
  exact .andI (le_congr r (congrAdd (congrMul (.eqRefl _) l) (.eqRefl _)) u.andE₁)
    (le_congr (congrMul (.eqRefl _) l) (congrAdd r (.eqRefl _)) u.andE₂)

/-- Divide the verified first-layer allowance by its total totient weight. -/
abbrev harmonicProgressionAllowance (d t : PTm k) : PTm k :=
  quo (harmonicFirstLayerAllowance d t) (degreeTm d)

/-- The remaining progression estimates at the literal cutoffs, with one mesh
and factorial denominator for every divisor. -/
abbrev remainingHarmonicProgressionEstimates (d t : PTm k) : Fm PTm k :=
  let D := windowWeightPrecision d t
  let n := cutoffTm t
  let X := num 2 * n
  let m := degreeTm d
  let M := harmonicDyadicMesh X D
  let F := fact (harmonicDyadicHorizon X D)
  let Q := harmonicProgressionAllowance d t
  Fm.all (dvd (var 0) (Syn.shift m) ⟶
    harmonicProgressionGap (Syn.shift Q) (Syn.shift M) (Syn.shift F) (Syn.shift n) (var 0))

/-- The remaining progression estimates give the signed first-layer estimate
at its verified residual radius. -/
theorem first_layer_gap_of_harmonic_progressions (d t : PTm k)
    (h : Γ ⊢[PRAAx] remainingHarmonicProgressionEstimates d t) :
    Γ ⊢[PRAAx] harmonicFirstLayerGap (harmonicFirstLayerAllowance d t) d t := by
  let D := windowWeightPrecision d t
  let n := cutoffTm t
  let X := num 2 * n
  let m := degreeTm d
  let M := harmonicDyadicMesh X D
  let F := fact (harmonicDyadicHorizon X D)
  let Q := harmonicProgressionAllowance d t
  let U := harmonicLogNumerator M (num 2) F
  have hm := degree_one_le (Γ := Γ) d
  have gap := harmonic_divisor_progression_gap hm h
  have charge : Γ ⊢[PRAAx] le ((Q * m) * U) (harmonicFirstLayerAllowance d t * U) :=
    mul_le_mul_right U (le_congr (mul_comm _ _) (.eqRefl _) (Division.mul_quo_le (Common.pos_of_one_le hm)))
  have l := (harmonic_first_layer_progressions M F m n hm).eqSymm
  have r := (harmonic_first_layer_progressions M F m X hm).eqSymm
  exact .andI
    (le_congr r (congrAdd (congrAdd l l) (.eqRefl _)) (le_trans gap.andE₁ (add_le_add_left _ charge)))
    (le_congr (congrAdd l l) (congrAdd r (.eqRefl _)) (le_trans gap.andE₂ (add_le_add_left _ charge)))

/-- The two signed harmonic progression estimates for every divisor, only
above both elementary cutoffs, suffice for the literal GRH sentence. -/
theorem grh_of_harmonic_progression_estimates
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶
      remainingHarmonicProgressionEstimates (var 1) (var 0)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_first_layer_harmonic_gap
    (.impI (first_layer_gap_of_harmonic_progressions (var 1) (var 0) (Prf.impE h.wk Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
