import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreePrefix

/-! Graded cutoff control of the literal mean-free principal weighted
prefix at a common phase and root-weight clock. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalMeanFreeShell

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub subst_qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_sub_cancel)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono bounded_radius_mono_same)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianAbelVariation (weightDifference)
open ComplexQuarticAbel (productBody phaseBody)
open ComplexQuarticShellTail (rootData root_at root_at_zero next_root_at phase_at monotoneDropRows subst_rootData)
open ComplexQuarticVariation (weightedPhase subst_weightedPhase weighted_phase_geometric_shell_unit_at weight_relative_decay)
open PrincipalMeanFreeTable (centeredTable windowBody windowData window_row weighted_window weighted_window_half
  subst_windowData subst_centeredTable)
open PrincipalMeanFreePrefix (centeredHead baseRegularized regularizingFactor regularized_split)
open PrincipalTaylorCommonClock (add_distances)
open PrincipalTaylorSharedObservation (rawCorrected)
open PrincipalTaylorPoleCorrection (mean_bounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open CorrectedCharacterScheduledTail (body_at tableData subst_tableData)
open GaussianPeriodicSums (periodic_window_body_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ComplexQuarticEvaluator (subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def phaseData (start K p a b tpos tneg den : PTm n) : PTm n :=
  pairT start (ComplexQuarticEvaluator.data K p zero a b tpos tneg den)

private def weightBody : PTm 2 := inst2 (offB phaseBody) (var 0) (sndT (var 1))

ipra_subst phaseData [subst_data]

private theorem weight_row (q start K p a b tpos tneg den i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody i (windowData q (succ start) (phaseData start K p a b tpos tneg den)) ≐
      weightedPhase K p a b tpos tneg den (succ (start+i)) := by
  let x := phaseData start K p a b tpos tneg den
  let G := ComplexQuarticEvaluator.data K p zero a b tpos tneg den
  have h : Γ ⊢[PRAAx] inst2 weightBody i (windowData q (succ start) x) ≐ inst2 (offB phaseBody) i x := by
    change Γ ⊢[PRAAx] Syn.subst ![i,windowData q (succ start) x] weightBody ≐ _
    simp only [weightBody,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrInst2 (offB phaseBody) (.eqRefl i) (snd_pair _ _)
  exact h.eqTrans ((GaussianRationalFiniteProduct.offset_at phaseBody start i G).eqTrans
    (phase_at (start+i) K p zero a b tpos tneg den))

private theorem cutoff_eq (q start N K p a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] qsub (centeredHead (start+N) q K p a b tpos tneg den)
      (centeredHead start q K p a b tpos tneg den) ≐
      sum (productBody windowBody weightBody) N (windowData q (succ start) (phaseData start K p a b tpos tneg den)) := by
  let f := CorrectedCharacterWeightedTail.body
  let x := tableData (centeredTable q) q K p a b tpos tneg den
  have hcut := (qsub_congr (GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) f start N x) (.eqRefl _)).eqTrans
    (qadd_sub_cancel _ _ (sum_canonical (offB f) N (pairT start x)))
  refine hcut.eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_)))
  let s (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let Δ := lt i (s N) :: Γ.map Fm.shift
  let C := centeredTable (s q)
  let G := phaseData (s start) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den)
  let X := tableData C (s q) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den)
  have row := (GaussianRationalFiniteProduct.offset_at (Γ := Δ) f (s start) i X).eqTrans
    (body_at C (s q) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) (s start+i))
  have idx : Δ ⊢[PRAAx] succ (s start)+i ≐ succ (s start+i) := by ipra_ring
  have c := (window_row (Γ := Δ) (s q) (succ (s start)) G i).eqTrans
    ((periodic_window_body_at CharacterMeanZeroTable.rowBody (succ (s start)) (s q) i C).eqTrans
      (congrInst2 CharacterMeanZeroTable.rowBody (congrAp2 remF idx (.eqRefl _)) (.eqRefl C)))
  have cc : Δ ⊢[PRAAx] inst2 windowBody i (windowData (s q) (succ (s start)) G) ≐
      entry C (rem (succ (s start+i)) (s q)) := c.eqTrans (by rw [CharacterMeanZeroTable.row_body_at]; exact .eqRefl _)
  have ww := weight_row (Γ := Δ) (s q) (s start) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) i
  have rhs : Δ ⊢[PRAAx] inst2 (productBody windowBody weightBody) i (windowData (s q) (succ (s start)) G) ≐
      GaussianRationalHorner.qmul (entry C (rem (succ (s start+i)) (s q)))
        (weightedPhase (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) (succ (s start+i))) := by
    change Δ ⊢[PRAAx] Syn.subst ![i,windowData (s q) (succ (s start)) G] (productBody windowBody weightBody) ≐ _
    simp only [productBody,GaussianRationalHorner.subst_qmul]
    exact qmul_congr cc ww
  simpa only [Δ,s,i,C,G,X,f,x,Syn.shift,subst_pairT,subst_centeredTable,subst_tableData,subst_phaseData,
    subst_windowData,ConciseIPRA.PTm.subst_succ,CharacterMeanZeroTable.row_body_at] using row.eqTrans rhs.eqSymm

private def bandScale (p B t : PTm n) : PTm n := num 3*(unit t*B*unit p)
private def bandAllowance (K p R B : PTm n) : PTm n := unit K*(num 3*R*unit p+two*B)
private def bandDen (K p B t : PTm n) : PTm n := unit K*(unit t*B*unit p)

ipra_subst bandScale [subst_unit]
ipra_subst bandAllowance [subst_unit]
ipra_subst bandDen [subst_unit]

private theorem den_positive (K p B t : PTm n) (hB : Γ ⊢[PRAAx] le one B) : Γ ⊢[PRAAx] le one (bandDen K p B t) :=
  positive_product _ _ (unit_positive K)
    (positive_product _ _ (positive_product _ _ (unit_positive t) hB) (unit_positive p))

private theorem drop_row (q start i K p a b tpos tneg den R d t B : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R start) (ht : Γ ⊢[PRAAx] le (unit (d*t)) start)
    (hB : Γ ⊢[PRAAx] le one B) (hBs : Γ ⊢[PRAAx] le B start) :
    let y := rootData start K a b
    let x := windowData q (succ start) (phaseData start K p a b tpos tneg den)
    let g := offB rwG
    Γ ⊢[PRAAx] le (inst2 g (succ i) y) (inst2 g i y) ⋏
      le (inst2 g i y) (inst2 g zero y) ⋏
      bounded (inst2 (weightDifference weightBody) i x)
        (bandScale p B t*monus (inst2 g i y) (inst2 g (succ i) y)+bandAllowance K p R B) (bandDen K p B t) := by
  dsimp only
  let N := succ (start+i)
  have first : Γ ⊢[PRAAx] le (succ start) N := Order.succ_le_succ (le_add_right start i)
  have hN := le_trans (le_succ_self _) first
  have e := root_at (Γ := Γ) start i K a b
  have idx := congrSucc (Γ := Γ) (add_succ start i)
  have e' := next_root_at (Γ := Γ) start i K a b
  refine .andI (le_congr e'.eqSymm e.eqSymm (rw_anti K a b (le_succ_self N)))
    (.andI (le_congr e.eqSymm (root_at_zero start K a b).eqSymm (rw_anti K a b first)) ?_)
  have gap := weighted_phase_geometric_shell_unit_at K p a b tpos tneg den N R d t B
    (.andI (Common.one_le_succ _) hd) hR (le_trans hRs hN) hb hab (le_trans ht hN) hB (le_trans hBs hN)
  have w := weight_row (Γ := Γ) q start K p a b tpos tneg den i
  have w' : Γ ⊢[PRAAx] inst2 weightBody (succ i) (windowData q (succ start) (phaseData start K p a b tpos tneg den)) ≐
      weightedPhase K p a b tpos tneg den (succ N) := by
    refine (weight_row q start K p a b tpos tneg den (succ i)).eqTrans ?_
    ipra_congr (weightedPhase (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl K,.eqRefl p,.eqRefl a,.eqRefl b,.eqRefl tpos,.eqRefl tneg,.eqRefl den,idx]
  have law (x : PTm n) : inst2 (weightDifference weightBody) i x =
      qsub (inst2 weightBody i x) (inst2 weightBody (succ i) x) := by
    change Syn.subst ![i,x] (weightDifference weightBody) = _
    simp only [weightDifference,subst_qsub,subst_inst2,ConciseIPRA.PTm.subst_succ,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    rfl
  rw [law]
  refine bound_congr (qsub_congr w.eqSymm w'.eqSymm) ?_ (.eqRefl _)
    (distance_symmetric _ _ _ _ (den_positive K p B t hB) gap)
  refine (show Γ ⊢[PRAAx] num 3*monus (rootWeight K a b N) (rootWeight K a b (succ N))*
      (unit t*B*unit p)+bandAllowance K p R B ≐
      bandScale p B t*monus (rootWeight K a b N) (rootWeight K a b (succ N))+bandAllowance K p R B by
    unfold bandScale
    ipra_ring).eqTrans ?_
  exact congrAdd (congrMul (.eqRefl _) (congrMonus e.eqSymm e'.eqSymm)) (.eqRefl _)

private theorem shell_drop_rows (q start L K p a b tpos tneg den R d t B : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R start) (ht : Γ ⊢[PRAAx] le (unit (d*t)) start)
    (hB : Γ ⊢[PRAAx] le one B) (hBs : Γ ⊢[PRAAx] le B start) :
    Γ ⊢[PRAAx] monotoneDropRows (weightDifference weightBody) (offB rwG)
      (q*L) (windowData q (succ start) (phaseData start K p a b tpos tneg den)) (rootData start K a b)
      (bandScale p B t) (bandAllowance K p R B) (bandDen K p B t) := by
  let N := q*L
  let x := phaseData start K p a b tpos tneg den
  let y := rootData start K a b
  let E := bandDen K p B t
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let s (u : PTm n) := Syn.shift u
  have habs : Δ ⊢[PRAAx] le (s b) (s d*s a) := by simpa [Δ,Fm.shift,Syn.shift,s] using hab.shift.wk
  have hR' : Δ ⊢[PRAAx] bounded (ComplexPhase.coefficient (s tpos) (s tneg) (s den)) (s R) one := by
    simpa [Δ,Fm.shift,Syn.shift,s] using hR.shift.wk
  have ht' : Δ ⊢[PRAAx] le (unit (s d*s t)) (s start) := by
    simpa [Δ,Fm.shift,Syn.shift,s,subst_unit] using ht.shift.wk
  simpa only [Δ,s,x,y,E,Syn.shift,subst_windowData,subst_phaseData,subst_rootData,subst_bandScale,
    subst_bandAllowance,subst_bandDen,ConciseIPRA.PTm.subst_succ] using
    drop_row (s q) (s start) (var 0) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) (s R) (s d) (s t) (s B)
      (Order.shift_one_le hb).wk habs (Order.shift_one_le hd).wk hR' (Order.shift_le hRs).wk ht'
      (Order.shift_one_le hB).wk (Order.shift_le hBs).wk

/-- On one geometric band, the literal mean-free cutoff change is
paid by an explicit geometric radius. -/
theorem shell_distance_unit_at (q start L K p a b tpos tneg den R d t B S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R start) (ht : Γ ⊢[PRAAx] le (unit (d*t)) start)
    (hB : Γ ⊢[PRAAx] le one B) (hBs : Γ ⊢[PRAAx] le B start)
    (hL : Γ ⊢[PRAAx] le (q*L) (S*B)) (hP : Γ ⊢[PRAAx] le B (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (centeredHead (start+q*L) q K p a b tpos tneg den)
      (centeredHead start q K p a b tpos tneg den)
      (two*(q*two)*(num 3+S*(num 3*R+two))) (unit t) := by
  let cap := two*(q*two)
  let N := q*L
  let x := phaseData start K p a b tpos tneg den
  let y := rootData start K a b
  let E := bandDen K p B t
  have drops := shell_drop_rows q start L K p a b tpos tneg den R d t B hb hab hd hR hRs ht hB hBs
  have result := weighted_window weightBody (offB rwG) q (succ start) L x y (bandScale p B t)
    (bandAllowance K p R B) E hq (den_positive K p B t hB) drops
  have er := root_at_zero (Γ := Γ) start K a b
  have leDrop := le_congr (.eqRefl _) er (Common.monus_le_self _ (inst2 (offB rwG) N y))
  have down := bounded_radius_mono_same (den_positive K p B t hB)
    (add_le_add_right (N*(cap*bandAllowance K p R B)) (mul_le_mul_left (cap*bandScale p B t) leDrop)) result
  have hW := weight_relative_decay K a b (succ start) d t hb hab (le_trans ht (le_succ_self _))
  have hNV := le_trans hL (mul_le_mul_left S hP)
  refine bounded_radius_mono _ _ _ _ _ (den_positive K p B t hB) (unit_positive t) ?_
    (bound_congr (cutoff_eq q start N K p a b tpos tneg den).eqSymm (.eqRefl _) (.eqRefl _) down)
  let scalar := fun u => Groth.ι (IPRA.Q.mk Γ u)
  ipra_le 3*scalar cap*scalar (unit t)*scalar B*scalar (unit p)*sl hW +
    3*scalar cap*scalar (unit K)*scalar R*scalar (unit p)*scalar (unit t)*sl hL +
    2*scalar cap*scalar (unit K)*scalar (unit t)*scalar B*sl hNV using
    dsimp only [bandScale,bandAllowance,bandDen,scalar,N,cap]
    ipra_simps
    ring

theorem shell_distance_at (q start L K p a b tpos tneg den R d t B S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R start) (ht : Γ ⊢[PRAAx] le (unit (d*t)) start)
    (hB : Γ ⊢[PRAAx] le one B) (hBs : Γ ⊢[PRAAx] le B start)
    (hL : Γ ⊢[PRAAx] le (q*L) (S*B)) (hP : Γ ⊢[PRAAx] le B (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (centeredHead (start+q*L) q K p a b tpos tneg den)
      (centeredHead start q K p a b tpos tneg den)
      (two*(q*two)*(num 3+S*(num 9*R+two))) (unit t) := by
  exact GaussianRationalDistanceOrder.distance_radius_mono_same (unit_positive t)
    (le_of_eq_add (d := two*(q*two)*S*(num 6*R)) (by ipra_ring))
    (shell_distance_unit_at q start L K p a b tpos tneg den R d t B S hq hb hab hd hR hRs ht hB hBs hL hP)

/-- On one geometric band, the literal mean-free cutoff change is
paid by an explicit geometric radius. -/
theorem shell_distance (q start L K p a b tpos tneg den R d t S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R start) (ht : Γ ⊢[PRAAx] le (unit (d*t)) start)
    (hL : Γ ⊢[PRAAx] le (q*L) (S*unit (d*t))) (hP : Γ ⊢[PRAAx] le (d*t) p) :
    Γ ⊢[PRAAx] distanceBounded (centeredHead (start+q*L) q K p a b tpos tneg den)
      (centeredHead start q K p a b tpos tneg den)
      (two*(q*two)*(num 3+S*(num 9*R+two))) (unit t) :=
  shell_distance_at q start L K p a b tpos tneg den R d t (unit (d*t)) S
    hq hb hab hd hR hRs ht (unit_positive _) ht hL (GaussianExponentialReference.unit_monotone hP)

/-- A doubling interval pays one unit of phase variation at its
actual start, independent of the exponent used for weight decay. -/
theorem short_shell_distance (q start L K p a b tpos tneg den R d t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R start) (ht : Γ ⊢[PRAAx] le (unit (d*t)) start)
    (hL : Γ ⊢[PRAAx] le (q*L) start) (hP : Γ ⊢[PRAAx] le start (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (centeredHead (start+q*L) q K p a b tpos tneg den)
      (centeredHead start q K p a b tpos tneg den) (num 4*q*(num 9*R+num 5)) (unit t) :=
  bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (shell_distance_at q start L K p a b tpos tneg den R d t start one hq hb hab hd hR hRs ht
      (le_trans (unit_positive _) ht) (le_refl _) (le_congr (.eqRefl _) (one_mul _).eqSymm hL) hP)

/-- On an interval of length at most its start, the exact
centered prefix discrepancy puts the Abel bound at q/2. -/
theorem short_shell_distance_half_unit (q start L K p a b tpos tneg den R d t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R start) (ht : Γ ⊢[PRAAx] le (unit (d*t)) start)
    (hL : Γ ⊢[PRAAx] le (q*L) start) (hP : Γ ⊢[PRAAx] le start (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (centeredHead (start+q*L) q K p a b tpos tneg den)
      (centeredHead start q K p a b tpos tneg den)
      (q*(num 3*R+num 5)) (two*unit t) := by
  let N := q*L
  let x := phaseData start K p a b tpos tneg den
  let y := rootData start K a b
  let E := bandDen K p start t
  have hStart := le_trans (unit_positive (Γ := Γ) (d*t)) ht
  have hE := den_positive K p start t hStart
  have drops := shell_drop_rows q start L K p a b tpos tneg den R d t start hb hab hd hR hRs ht hStart (le_refl _)
  have result := weighted_window_half weightBody (offB rwG) q (succ start) L x y (bandScale p start t)
    (bandAllowance K p R start) E hq hE drops
  have er := root_at_zero (Γ := Γ) start K a b
  have leDrop := le_congr (.eqRefl _) er (Common.monus_le_self _ (inst2 (offB rwG) N y))
  have hd' : Γ ⊢[PRAAx] le one (two*E) := positive_product _ _ Common.one_le_two hE
  have down := bounded_radius_mono_same hd'
    (add_le_add_right (N*(q*bandAllowance K p R start)) (mul_le_mul_left (q*bandScale p start t) leDrop)) result
  have hW := weight_relative_decay K a b (succ start) d t hb hab (le_trans ht (le_succ_self _))
  have hNV := le_trans hL hP
  refine bounded_radius_mono _ _ _ _ _ hd' (positive_product _ _ Common.one_le_two (unit_positive t)) ?_
    (bound_congr (cutoff_eq q start N K p a b tpos tneg den).eqSymm (.eqRefl _) (.eqRefl _) down)
  let scalar := fun u => Groth.ι (IPRA.Q.mk Γ u)
  ipra_le 6*scalar q*scalar (unit t)*scalar start*scalar (unit p)*sl hW +
    6*scalar q*scalar (unit K)*scalar R*scalar (unit p)*scalar (unit t)*sl hL +
    4*scalar q*scalar (unit K)*scalar (unit t)*scalar start*sl hNV using
    dsimp only [bandScale,bandAllowance,bandDen,scalar,N,E]
    ipra_simps
    ring

theorem short_shell_distance_half (q start L K p a b tpos tneg den R d t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R start) (ht : Γ ⊢[PRAAx] le (unit (d*t)) start)
    (hL : Γ ⊢[PRAAx] le (q*L) start) (hP : Γ ⊢[PRAAx] le start (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (centeredHead (start+q*L) q K p a b tpos tneg den)
      (centeredHead start q K p a b tpos tneg den)
      (q*(num 9*R+num 5)) (two*unit t) := by
  exact GaussianRationalDistanceOrder.distance_radius_mono_same
    (positive_product _ _ Common.one_le_two (unit_positive t))
    (le_of_eq_add (d := num 6*q*R) (by ipra_ring))
    (short_shell_distance_half_unit q start L K p a b tpos tneg den R d t hq hb hab hd hR hRs ht hL hP)

/-- On the same geometric band, the only additional cutoff error
for the pole-corrected principal value is the unrestricted boundary
error. Both endpoints use the original weighted-phase samples. -/
theorem regularized_cutoff (q start L K p a b tpos tneg den R d t S A z C E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R start) (ht : Γ ⊢[PRAAx] le (unit (d*t)) start)
    (hL : Γ ⊢[PRAAx] le (q*L) (S*unit (d*t))) (hP : Γ ⊢[PRAAx] le (d*t) p)
    (hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one)
    (hBase : Γ ⊢[PRAAx] distanceBounded (baseRegularized (start+q*L) K p a b tpos tneg den A z)
        (baseRegularized start K p a b tpos tneg den A z) E (unit t)) :
    Γ ⊢[PRAAx] distanceBounded (rawCorrected (start+q*L) q K p a b tpos tneg den A z)
      (rawCorrected start q K p a b tpos tneg den A z)
      (C*(two*(q*two)*(num 3+S*(num 9*R+two)))+E) (unit t) := by
  have hU : Γ ⊢[PRAAx] le one (unit t) := unit_positive t
  have hq' := Common.pos_of_one_le hq
  have h := shell_distance q start L K p a b tpos tneg den R d t S hq hb hab hd hR hRs ht hL hP
  exact distance_congr (regularized_split q _ K p a b tpos tneg den A z hq').eqSymm
    (regularized_split q start K p a b tpos tneg den A z hq').eqSymm
    (by ipra_ring) (.eqRefl _) (add_distances hU
      (distance_mul_left_one hU hC h) (distance_mul_left_one hU (mean_bounded q hq) hBase))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalMeanFreeShell
