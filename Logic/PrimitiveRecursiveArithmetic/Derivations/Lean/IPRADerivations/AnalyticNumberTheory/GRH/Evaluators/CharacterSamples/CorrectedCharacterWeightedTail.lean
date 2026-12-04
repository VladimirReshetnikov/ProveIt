import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.CorrectedCharacterAbel

/-! # Dyadic tails of the actual corrected weighted phase evaluator -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CorrectedCharacterWeightedTail

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterMeanZeroTable (rowBody correctedTable corrected_cycle_zero subst_correctedTable)
open ComplexQuarticAbel (phaseBody productBody)
open ComplexQuarticShellTail (rootData root_at root_at_zero phase_at next_root_at shellDen monotoneDropRows)
open ComplexQuarticVariation (weightedPhase weighted_phase_geometric_shell weight_relative_decay)
open GaussianAbelVariation (prefixRadius weightDifference zero_boundary_scaled_bound)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianPeriodicSums (periodicBody periodicWindow periodic_body_at periodic_window_body_at
  rowRadius window_bound whole_window_zero)
open GaussianRationalFiniteSum (sum sum_canonical subst_sum)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GeneratedExponentTables (block count)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open NonprincipalExponentCoefficient (valueTable)
open RetainedCharacterCycle (cycleSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def characterBody : PTm 2 := inst2 (periodicBody rowBody) (succ (var 0)) (fstT (var 1))
def weightBody : PTm 2 := inst2 phaseBody (var 0) (sndT (var 1))
def body : PTm 2 := productBody characterBody weightBody

/-- Phase coefficients have their original evaluator layout. The phase
reader does not consult its character packet field. -/
def data (C q h c K p a b tpos tneg den : PTm n) : PTm n :=
  pairT (pairT q (correctedTable C q h c)) (ComplexQuarticEvaluator.data K p zero a b tpos tneg den)

def finiteValue (N C q h c K p a b tpos tneg den : PTm n) : PTm n :=
  sum body N (data C q h c K p a b tpos tneg den)

ipra_subst data [subst_correctedTable, ComplexQuarticEvaluator.subst_data]
ipra_subst finiteValue

private theorem character_at (start i C q h c K p a b tpos tneg den : PTm n) : Γ ⊢[PRAAx]
    inst2 (offB characterBody) i (pairT start (data C q h c K p a b tpos tneg den)) ≐
    inst2 rowBody (rem (succ start+i) q) (correctedTable C q h c) := by
  let T := correctedTable C q h c
  let z := ComplexQuarticEvaluator.data K p zero a b tpos tneg den
  refine (GaussianRationalFiniteProduct.offset_at characterBody start i _).eqTrans ?_
  have step : Γ ⊢[PRAAx] succ (start+i) ≐ succ start+i := by ipra_ring
  have he : Γ ⊢[PRAAx] inst2 characterBody (start+i) (data C q h c K p a b tpos tneg den) ≐
      inst2 (periodicBody rowBody) (succ start+i) (pairT q T) := by
    change Γ ⊢[PRAAx] Syn.subst ![start+i, data C q h c K p a b tpos tneg den] characterBody ≐ _
    simp only [characterBody, subst_inst2, ConciseIPRA.PTm.subst_succ, subst_fstT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrInst2 (periodicBody rowBody) step (fst_pair (pairT q T) z)
  exact he.eqTrans (periodic_body_at rowBody q (succ start+i) T)

theorem character_window (start N C q h c K p a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] sum (offB characterBody) N (pairT start (data C q h c K p a b tpos tneg den)) ≐
      periodicWindow rowBody (succ start) N q (correctedTable C q h c) := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let s (v : PTm n) := Syn.shift v
  let T := correctedTable (s C) (s q) (s h) (s c)
  have eq := (character_at (Γ := Δ) (s start) (var 0) (s C) (s q) (s h) (s c)
    (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den)).eqTrans
    (periodic_window_body_at rowBody (succ (s start)) (s q) (var 0) T).eqSymm
  simpa only [Δ, Syn.shift, s, T, subst_pairT, subst_data, subst_correctedTable,
    ConciseIPRA.PTm.subst_succ] using eq

theorem weight_at (start i C q h c K p a b tpos tneg den : PTm n) : Γ ⊢[PRAAx]
    inst2 (offB weightBody) i (pairT start (data C q h c K p a b tpos tneg den)) ≐
    weightedPhase K p a b tpos tneg den (succ (start+i)) := by
  let G := ComplexQuarticEvaluator.data K p zero a b tpos tneg den
  refine (GaussianRationalFiniteProduct.offset_at weightBody start i _).eqTrans ?_
  have he : Γ ⊢[PRAAx] inst2 weightBody (start+i) (data C q h c K p a b tpos tneg den) ≐
      inst2 phaseBody (start+i) G := by
    change Γ ⊢[PRAAx] Syn.subst ![start+i, data C q h c K p a b tpos tneg den] weightBody ≐ _
    simp only [weightBody, subst_inst2, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrInst2 phaseBody (.eqRefl _) (snd_pair _ G)
  exact he.eqTrans (phase_at (start+i) K p zero a b tpos tneg den)

def scale (p t : PTm n) : PTm n := num 3*(unit t*unit t*unit t*unit p)
def allowance (K p R t : PTm n) : PTm n := unit K*(num 9*R*unit p+two*unit t*unit t)

ipra_subst scale [subst_unit]
ipra_subst allowance [subst_unit]

private def bandDen (K p d t : PTm n) : PTm n := unit K*(unit t*unit (d*t)*unit p)
private def bandScale (p d t : PTm n) : PTm n := num 3*(unit t*unit (d*t)*unit p)
private def bandAllowance (K p R d t : PTm n) : PTm n := unit K*(num 9*R*unit p+two*unit (d*t))

ipra_subst bandDen [subst_unit]
ipra_subst bandScale [subst_unit]
ipra_subst bandAllowance [subst_unit]

private theorem bandDen_positive (K p d t : PTm n) : Γ ⊢[PRAAx] le one (bandDen K p d t) :=
  GaussianRationalHorner.positive_product _ _ (unit_positive K)
    (GaussianRationalHorner.positive_product _ _
      (GaussianRationalHorner.positive_product _ _ (unit_positive t) (unit_positive (d*t))) (unit_positive p))

private theorem weight_drop_at (g : PTm 2) (i x : PTm n) :
    inst2 (weightDifference g) i x = qsub (inst2 g i x) (inst2 g (succ i) x) := by
  change Syn.subst ![i,x] (weightDifference g) = _
  simp only [weightDifference, GaussianRationalMetric.subst_qsub, subst_inst2,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

private theorem drop_row (start i C q h c K p a b tpos tneg den R d t : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R start) (ht : Γ ⊢[PRAAx] le (unit (d*t)) start) :
    let x := pairT start (data C q h c K p a b tpos tneg den)
    let y := rootData start K a b
    let v := offB rwG
    Γ ⊢[PRAAx] le (inst2 v (succ i) y) (inst2 v i y) ⋏
      (le (inst2 v i y) (inst2 v zero y) ⋏
        bounded (inst2 (weightDifference (offB weightBody)) i x)
          (bandScale p d t*monus (inst2 v i y) (inst2 v (succ i) y)+bandAllowance K p R d t) (bandDen K p d t)) := by
  dsimp only
  let N := succ (start+i)
  have first_le : Γ ⊢[PRAAx] le (succ start) N :=
    le_congr (by ipra_ring) (by dsimp only [N]; ipra_ring) (add_le_add_right one (le_add_right start i))
  have start_le : Γ ⊢[PRAAx] le start N := le_trans (le_succ_self _) first_le
  have e := root_at (Γ := Γ) start i K a b
  have e' := next_root_at (Γ := Γ) start i K a b
  have e0 := root_at_zero (Γ := Γ) start K a b
  refine .andI (le_congr e'.eqSymm e.eqSymm (rw_anti K a b (le_succ_self N)))
    (.andI (le_congr e.eqSymm e0.eqSymm (rw_anti K a b first_le)) ?_)
  have hgap := weighted_phase_geometric_shell K p a b tpos tneg den N R d t
    (.andI (Common.one_le_succ _) hd) hR (le_trans hRs start_le) hb hab (le_trans ht start_le)
  have w := weight_at (Γ := Γ) start i C q h c K p a b tpos tneg den
  have w' : Γ ⊢[PRAAx] inst2 (offB weightBody) (succ i) (pairT start (data C q h c K p a b tpos tneg den)) ≐
      weightedPhase K p a b tpos tneg den (succ N) := (weight_at (Γ := Γ) start (succ i) C q h c K p a b tpos tneg den).eqTrans (by
    ipra_congr (weightedPhase (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,congrSucc (add_succ start i)])
  rw [weight_drop_at]
  refine bound_congr (qsub_congr w.eqSymm w'.eqSymm) ?_ (.eqRefl _)
    (GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ (bandDen_positive K p d t) hgap)
  refine (show Γ ⊢[PRAAx] num 3*monus (rootWeight K a b N) (rootWeight K a b (succ N))*
      (unit t*unit (d*t)*unit p)+bandAllowance K p R d t ≐
      bandScale p d t*monus (rootWeight K a b N) (rootWeight K a b (succ N))+bandAllowance K p R d t by
    unfold bandScale
    ipra_ring).eqTrans ?_
  exact congrAdd (congrMul (.eqRefl _) (congrMonus e.eqSymm e'.eqSymm)) (.eqRefl _)

theorem cutoff_difference (start N x : PTm n) : Γ ⊢[PRAAx]
    qsub (sum body (start+N) x) (sum body start x) ≐
      sum (productBody (offB characterBody) (offB weightBody)) N (pairT start x) := by
  have he : offB body = productBody (offB characterBody) (offB weightBody) := by
    simp [body, offB, productBody]
  have spl := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) body start N x
  rw [he] at spl
  exact (qsub_congr spl (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (sum_canonical _ _ _))

set_option maxHeartbeats 300000 in
/-- Exact cutoff difference of the corrected evaluator on an aligned geometric shell. -/
private theorem aligned_window_band (J L C q h c K p a b tpos tneg den R d t A D B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le A D)
    (hRows : Γ ⊢[PRAAx] rowRadius rowBody q (valueTable C q h c) B one)
    (hCycle : Γ ⊢[PRAAx] bounded (cycleSum C q h c) (q*A) D)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*J)) (ht : Γ ⊢[PRAAx] le (unit (d*t)) (q*J)) :
    let start := q*J
    let N := q*L
    let cap := two*(q*(B+one))
    Γ ⊢[PRAAx] bounded
      (qsub (finiteValue (start+N) C q h c K p a b tpos tneg den)
        (finiteValue start C q h c K p a b tpos tneg den))
      (cap*bandScale p d t*rootWeight K a b (succ start)+N*(cap*bandAllowance K p R d t)) (bandDen K p d t) := by
  dsimp only
  let start := q*J
  let N := q*L
  let x := pairT start (data C q h c K p a b tpos tneg den)
  let y := rootData start K a b
  let T := correctedTable C q h c
  let cap := two*(q*(B+one))
  let E := bandDen K p d t
  have hc := CorrectedCharacterAbel.corrected_radius C q h c B A D hq hD hA hRows hCycle
  have hz := corrected_cycle_zero C q h c hq
  have hzero := (character_window start N C q h c K p a b tpos tneg den).eqTrans
    (whole_window_zero rowBody (succ start) L q T hq hz)
  have hpref : Γ ⊢[PRAAx] prefixRadius (offB characterBody) N x cap one := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let s (u : PTm n) := Syn.shift u
    let Ts := correctedTable (s C) (s q) (s h) (s c)
    have hcs : Δ ⊢[PRAAx] rowRadius rowBody (s q) Ts (s B+one) one := by
      simpa [Δ, Fm.shift, Syn.shift, s, Ts] using hc.shift.wk
    have hzs : Δ ⊢[PRAAx] sum rowBody (s q) Ts ≐ GaussianRationalHorner.qzero := by
      simpa [Δ, Fm.shift, Syn.shift, s, Ts, CharacterMeanZeroTable.correctedCycleSum] using hz.shift.wk
    have bound := window_bound rowBody (succ (s start)) (succ (var 0)) (s q) Ts (s B+one) one
      (Order.shift_one_le hq).wk (le_refl one) hzs hcs
    simpa only [Δ, Syn.shift, s, Ts, x, cap, subst_pairT, subst_data, PTm.subst_add, PTm.subst_mul,
      one, two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
      bound_congr (character_window (s start) (succ (var 0)) (s C) (s q) (s h) (s c)
        (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den)).eqSymm (.eqRefl _) (.eqRefl _) bound
  have hdrop : Γ ⊢[PRAAx] monotoneDropRows (weightDifference (offB weightBody)) (offB rwG)
      N x y (bandScale p d t) (bandAllowance K p R d t) E := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let s (u : PTm n) := Syn.shift u
    have habs : Δ ⊢[PRAAx] le (s b) (s d*s a) := by simpa [Δ, Fm.shift, Syn.shift, s] using hab.shift.wk
    have hRs' : Δ ⊢[PRAAx] le (s R) (s start) := (Order.shift_le hRs).wk
    have ht' : Δ ⊢[PRAAx] le (unit (s d*s t)) (s start) := by
      simpa [Δ, Fm.shift, Syn.shift, s, start] using ht.shift.wk
    have hR' : Δ ⊢[PRAAx] bounded (ComplexPhase.coefficient (s tpos) (s tneg) (s den)) (s R) one := by
      simpa [Δ, Fm.shift, Syn.shift, s] using hR.shift.wk
    simpa only [monotoneDropRows, Δ, Syn.shift, s, x, y, E, subst_pairT, subst_data,
      ComplexQuarticShellTail.subst_rootData, subst_bandScale, subst_bandAllowance, subst_bandDen] using
      drop_row (s start) (var 0) (s C) (s q) (s h) (s c) (s K) (s p) (s a) (s b)
        (s tpos) (s tneg) (s den) (s R) (s d) (s t) (Order.shift_one_le hb).wk habs
        (Order.shift_one_le hd).wk hR' hRs' ht'
  have hweighted := zero_boundary_scaled_bound (offB characterBody) (offB weightBody) (offB rwG)
    N x y cap one (bandScale p d t) (bandAllowance K p R d t) E (le_refl one) (bandDen_positive K p d t)
    hzero hpref hdrop
  have er := root_at_zero (Γ := Γ) start K a b
  have leDrop := le_congr (.eqRefl _) er (Common.monus_le_self _ (inst2 (offB rwG) N y))
  have de := bandDen_positive (Γ := Γ) K p d t
  apply GaussianCoefficientNameBounds.bounded_radius_mono_same de
    (add_le_add_right (N*(cap*bandAllowance K p R d t)) (mul_le_mul_left (cap*bandScale p d t) leDrop))
  exact bound_congr (cutoff_difference start N (data C q h c K p a b tpos tneg den)).eqSymm
    (.eqRefl _) (one_mul E) hweighted

set_option maxHeartbeats 300000 in
/-- Exact cutoff difference of the corrected evaluator on an aligned shell. -/
theorem aligned_window_bound (J L C q h c K p a b tpos tneg den R t A D B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le A D)
    (hRows : Γ ⊢[PRAAx] rowRadius rowBody q (valueTable C q h c) B one)
    (hCycle : Γ ⊢[PRAAx] bounded (cycleSum C q h c) (q*A) D)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*J)) (ht : Γ ⊢[PRAAx] le (unit (two*t)) (q*J)) :
    let start := q*J
    let N := q*L
    let cap := two*(q*(B+one))
    Γ ⊢[PRAAx] bounded
      (qsub (finiteValue (start+N) C q h c K p a b tpos tneg den)
        (finiteValue start C q h c K p a b tpos tneg den))
      (cap*scale p t*rootWeight K a b (succ start)+N*(cap*allowance K p R t)) (shellDen K p t) := by
  dsimp only
  let T := unit t
  let V := unit p
  let U := unit K
  let w := rootWeight K a b (succ (q*J))
  let cap := two*(q*(B+one))
  have sq : Γ ⊢[PRAAx] unit (two*t) ≐ T*T :=
    ((pw_add two t t).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))).eqSymm
  have e : Γ ⊢[PRAAx] T*unit (two*t)*V ≐ T*T*T*V :=
    (congrMul (congrMul (.eqRefl T) sq) (.eqRefl V)).eqTrans (by ipra_ring)
  have ef : Γ ⊢[PRAAx] bandScale p two t ≐ scale p t := congrMul (.eqRefl _) e
  have ed : Γ ⊢[PRAAx] bandDen K p two t ≐ shellDen K p t :=
    (congrMul (.eqRefl U) e).eqTrans (by unfold shellDen; ipra_ring)
  have ea : Γ ⊢[PRAAx] bandAllowance K p R two t ≐ allowance K p R t :=
    (congrMul (.eqRefl U) (congrAdd (.eqRefl _) (congrMul (.eqRefl _) sq))).eqTrans (by
      unfold allowance
      ipra_ring)
  exact bound_congr (.eqRefl _)
    (congrAdd (congrMul (congrMul (.eqRefl cap) ef) (.eqRefl w))
      (congrMul (.eqRefl (q*L)) (congrMul (.eqRefl cap) ea))) ed
    (aligned_window_band J L C q h c K p a b tpos tneg den R two t A D B hq hD hA hRows hCycle hb hab hd hR hRs ht)

set_option maxHeartbeats 300000 in
/-- Cut off a whole number of periods on a geometric band
of scale `2^(d*t)` at any query with `b ≤ d*a`. -/
theorem aligned_window_geometric (J L C q h c K p a b tpos tneg den R d t A D B S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le A D)
    (hRows : Γ ⊢[PRAAx] rowRadius rowBody q (valueTable C q h c) B one)
    (hCycle : Γ ⊢[PRAAx] bounded (cycleSum C q h c) (q*A) D)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*J)) (ht : Γ ⊢[PRAAx] le (unit (d*t)) (q*J))
    (hL : Γ ⊢[PRAAx] le (q*L) (S*unit (d*t))) (hP : Γ ⊢[PRAAx] le (d*t) p) :
    let start := q*J
    let N := q*L
    let cap := two*(q*(B+one))
    Γ ⊢[PRAAx] bounded
      (qsub (finiteValue (start+N) C q h c K p a b tpos tneg den)
        (finiteValue start C q h c K p a b tpos tneg den))
      (cap*(num 3+S*(num 9*R+two))) (unit t) := by
  dsimp only
  let T := unit t
  let Y := unit (d*t)
  let U := unit K
  let V := unit p
  let w := rootWeight K a b (succ (q*J))
  let N := q*L
  let cap := two*(q*(B+one))
  have hW : Γ ⊢[PRAAx] le (T*w) U :=
    weight_relative_decay K a b _ d t hb hab (le_trans ht (le_succ_self _))
  have hNV : Γ ⊢[PRAAx] le N (S*V) :=
    le_trans hL (mul_le_mul_left S (GaussianExponentialReference.unit_monotone hP))
  apply bounded_radius_mono _ _ _ _ _ (bandDen_positive K p d t) (unit_positive t) _
    (aligned_window_band J L C q h c K p a b tpos tneg den R d t A D B hq hD hA hRows hCycle hb hab hd hR hRs ht)
  change Γ ⊢[PRAAx] le ((cap*bandScale p d t*w+N*(cap*bandAllowance K p R d t))*T)
    ((cap*(num 3+S*(num 9*R+two)))*bandDen K p d t)
  let scalar (u : PTm n) := Groth.ι (IPRA.Q.mk Γ u)
  ipra_le 3*scalar cap*scalar T*scalar Y*scalar V*sl hW +
    9*scalar cap*scalar U*scalar R*scalar V*scalar T*sl hL +
    2*scalar cap*scalar U*scalar T*scalar Y*sl hNV using
    dsimp only [bandScale, bandAllowance, bandDen, scalar, T, Y, U, V, N, w]
    ipra_simps
    ring

/-- On the original dyadic band, the literal corrected cutoff difference
has the same phase cost as the quartic evaluator, with its own period cap. -/
theorem aligned_window_dyadic (J L C q h c K p a b tpos tneg den R t A D B S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le A D)
    (hRows : Γ ⊢[PRAAx] rowRadius rowBody q (valueTable C q h c) B one)
    (hCycle : Γ ⊢[PRAAx] bounded (cycleSum C q h c) (q*A) D)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*J)) (ht : Γ ⊢[PRAAx] le (unit (two*t)) (q*J))
    (hL : Γ ⊢[PRAAx] le (q*L) (S*unit (two*t))) (hP : Γ ⊢[PRAAx] le (two*t) p) :
    let start := q*J
    let N := q*L
    let cap := two*(q*(B+one))
    Γ ⊢[PRAAx] bounded
      (qsub (finiteValue (start+N) C q h c K p a b tpos tneg den)
        (finiteValue start C q h c K p a b tpos tneg den))
      (cap*(num 3+S*(num 9*R+two))) (unit t) :=
  aligned_window_geometric J L C q h c K p a b tpos tneg den R two t A D B S hq hD hA hRows hCycle
    hb hab hd hR hRs ht hL hP

/-- The retained packet supplies the uniform literal row radius (3^8).
Only its full-cycle error and the phase-band inequalities are required. -/
theorem retained_aligned_window_geometric (J L q ordinal c K p a b tpos tneg den R d t A D S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hOrdinal : Γ ⊢[PRAAx] lt ordinal (count q))
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le A D)
    (hCycle : Γ ⊢[PRAAx] bounded (cycleSum (sndT (entry (block q) ordinal)) q
      (fstT (entry (block q) ordinal)) c) (q*A) D)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*J)) (ht : Γ ⊢[PRAAx] le (unit (d*t)) (q*J))
    (hL : Γ ⊢[PRAAx] le (q*L) (S*unit (d*t))) (hP : Γ ⊢[PRAAx] le (d*t) p) :
    let packet := entry (block q) ordinal
    let start := q*J
    let N := q*L
    let cap := two*(q*(pw (num 3) (num 8)+one))
    Γ ⊢[PRAAx] bounded
      (qsub (finiteValue (start+N) (sndT packet) q (fstT packet) c K p a b tpos tneg den)
        (finiteValue start (sndT packet) q (fstT packet) c K p a b tpos tneg den))
      (cap*(num 3+S*(num 9*R+two))) (unit t) :=
  aligned_window_geometric J L (sndT (entry (block q) ordinal)) q (fstT (entry (block q) ordinal)) c
    K p a b tpos tneg den R d t A D (pw (num 3) (num 8)) S hq hD hA
    (CorrectedCharacterAbel.retained_original_radius q ordinal c hq hOrdinal)
    hCycle hb hab hd hR hRs ht hL hP

/-- The retained packet supplies the uniform literal row radius (3^8).
Only its full-cycle error and the phase-band inequalities are required. -/
theorem retained_aligned_window_dyadic (J L q ordinal c K p a b tpos tneg den R t A D S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hOrdinal : Γ ⊢[PRAAx] lt ordinal (count q))
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] le A D)
    (hCycle : Γ ⊢[PRAAx] bounded (cycleSum (sndT (entry (block q) ordinal)) q
      (fstT (entry (block q) ordinal)) c) (q*A) D)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*J)) (ht : Γ ⊢[PRAAx] le (unit (two*t)) (q*J))
    (hL : Γ ⊢[PRAAx] le (q*L) (S*unit (two*t))) (hP : Γ ⊢[PRAAx] le (two*t) p) :
    let packet := entry (block q) ordinal
    let start := q*J
    let N := q*L
    let cap := two*(q*(pw (num 3) (num 8)+one))
    Γ ⊢[PRAAx] bounded
      (qsub (finiteValue (start+N) (sndT packet) q (fstT packet) c K p a b tpos tneg den)
        (finiteValue start (sndT packet) q (fstT packet) c K p a b tpos tneg den))
      (cap*(num 3+S*(num 9*R+two))) (unit t) :=
  retained_aligned_window_geometric J L q ordinal c K p a b tpos tneg den R two t A D S
    hq hOrdinal hD hA hCycle hb hab hd hR hRs ht hL hP

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CorrectedCharacterWeightedTail
