import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramVariation
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalWeightedGramCofinalCovolume

/-!
# The determinant observer for the original weighted Gram tables

Retiming the rectangular coordinate table by the binary length of one
uniform variation constant gives the usual fast determinant name. A
sample still reads the exact determinant of the original finite weighted
Gram table at its computed observation clock.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGramObserver

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalRowWeightedGram (weightedGram subst_weightedGram)
open TerminalRowGramVariation (entriesBounded entriesClose weightsBounded subst_entriesBounded subst_entriesClose
  subst_weightsBounded weighted_gram_entry_bounds weighted_gram_entry_distances)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarDeterminantVariation (determinant_distance)
open GaussianCharacteristicSensitivity (sensitivity subst_sensitivity)
open GaussianCharacteristicPrecisionShift (shifted_distance)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product)
open TerminalWeightedGramCofinalCovolume (cofinal_covolume)
open TerminalWeightedGramNamedCovolume (singleData volumeData raisedCapWith)
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianRadiusExponentialName (input)
open GaussianSignedNameExponentialOrder (realSamples)
open GaussianNamedPositiveExponentialOrder (realOrder)
open TerminalRowGramHadamardSchedule (columnCaps)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def amplification (b N R W : PTm n) : PTm n :=
  sensitivity N (b*(W*(R*R)))*(b*(W*(R+R)))

def clock (b N R W C : PTm n) : PTm n := binaryLength (amplification b N R W*C)

ipra_subst amplification [subst_sensitivity]
ipra_subst clock [subst_binaryLength]

/-- The finite perturbation bound on the same square Gram determinants. -/
theorem gram_determinant_distance (w : PTm 2) (A B b N x R W C D : PTm n)
    (den : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] entriesBounded A b N R)
    (hb : Γ ⊢[PRAAx] entriesBounded B b N R) (hw : Γ ⊢[PRAAx] weightsBounded w b x W)
    (h : Γ ⊢[PRAAx] entriesClose A B b N C D) :
    Γ ⊢[PRAAx] distanceBounded (scalarDet (weightedGram w A b N x) N) (scalarDet (weightedGram w B b N x) N)
      (amplification b N R W*C) D := by
  have raw := determinant_distance _ _ N (b*(W*(R*R))) (b*(W*(C*R+R*C))) D den
    (weighted_gram_entry_bounds w A b N x R W ha hw) (weighted_gram_entry_bounds w B b N x R W hb hw)
    (weighted_gram_entry_distances w A B b N x R W C D den ha hb h hw)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold amplification; ipra_ring) (.eqRefl _) raw

/-- Bounded original entries at every source observation clock. -/
def tablesBounded (a : PR 2) (b N R z : PTm n) : Fm PTm n := .all
  (entriesBounded (ap2 a (var 0) (Syn.shift z)) (Syn.shift b) (Syn.shift N) (Syn.shift R))

/-- The available error of each original coordinate across two clocks. -/
def tablesRegular (a : PR 2) (b N C z : PTm n) : Fm PTm n := .all (.all
  (entriesClose (ap2 a (var 1) (Syn.shift (Syn.shift z)))
    (ap2 a (var 0) (Syn.shift (Syn.shift z))) (Syn.shift (Syn.shift b)) (Syn.shift (Syn.shift N))
    (Syn.shift (Syn.shift C)*(unit (var 1)+unit (var 0))) (unit (var 1)*unit (var 0))))

ipra_subst tablesBounded [subst_entriesBounded, Syn.subst_shift, Syn.shift_subst]
ipra_subst tablesRegular [subst_entriesClose, subst_unit, Syn.subst_shift, Syn.shift_subst]

theorem table_bound_at (a : PR 2) (p b N R z : PTm n) (h : Γ ⊢[PRAAx] tablesBounded a b N R z) :
    Γ ⊢[PRAAx] entriesBounded (ap2 a p z) b N R := by
  simpa only [tablesBounded, subst_entriesBounded, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE p

theorem table_error_at (a : PR 2) (p q b N C z : PTm n) (h : Γ ⊢[PRAAx] tablesRegular a b N C z) :
    Γ ⊢[PRAAx] entriesClose (ap2 a p z) (ap2 a q z) b N (C*(unit p+unit q)) (unit p*unit q) := by
  have expr : Γ ⊢[PRAAx] .all (entriesClose (ap2 a (Syn.shift p) (Syn.shift z)) (ap2 a (var 0) (Syn.shift z))
      (Syn.shift b) (Syn.shift N) (Syn.shift C*(unit (Syn.shift p)+unit (var 0))) (unit (Syn.shift p)*unit (var 0))) := by
    simpa only [tablesRegular, Fm.subst_all, subst_entriesClose, subst_ap2, subst_unit, PTm.subst_mul, PTm.subst_add,
      Syn.subst_var, Syn.up_zero, Syn.up_one, Syn.up_succ, Foundations.BoundedFormulas.subst_up_shift',
      Syn.inst_zero, Syn.inst_succ, Syn.subst_inst_shift, Syn.shift_var] using h.allE p
  simpa only [subst_entriesClose, subst_ap2, subst_unit, PTm.subst_add, PTm.subst_mul, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] using expr.allE q

def data (b N x K z : PTm n) : PTm n := pairT (pairT b N) (pairT x (pairT K z))

def observedTable (a : PR 2) (p K z : PTm n) : PTm n := ap2 a (p+K) z

def observe (a : PR 2) (w : PTm 2) (p b N x K z : PTm n) : PTm n :=
  scalarDet (weightedGram w (observedTable a p K z) b N x) N

def observationBody (a : PR 2) (w : PTm 2) (p d : PTm n) : PTm n :=
  observe a w p (fstT (fstT d)) (sndT (fstT d)) (fstT (sndT d)) (fstT (sndT (sndT d))) (sndT (sndT (sndT d)))

def nameF (a : PR 2) (w : PTm 2) : PR 2 := PTm.toPR (observationBody a w (var 0) (var 1))

ipra_subst data
ipra_subst observedTable
ipra_subst observe [subst_scalarDet, subst_weightedGram]
ipra_subst observationBody

/-- The name reads the exact determinant at its computed clock. -/
theorem sample_at (a : PR 2) (w : PTm 2) (p b N x K z : PTm n) :
    Γ ⊢[PRAAx] ap2 (nameF a w) p (data b N x K z) ≐ observe a w p b N x K z := by
  let packet := data b N x K z
  have run : Γ ⊢[PRAAx] ap2 (nameF a w) p packet ≐ observationBody a w p packet := by
    simpa [nameF, ap2] using toPR_eq (Γ := Γ) (observationBody a w (var 0) (var 1) : PTm 2) ![p,packet]
  have l : Γ ⊢[PRAAx] fstT packet ≐ pairT b N := fst_pair _ _
  have r : Γ ⊢[PRAAx] sndT packet ≐ pairT x (pairT K z) := snd_pair _ _
  have v : Γ ⊢[PRAAx] sndT (sndT packet) ≐ pairT K z := r.sndE
  apply run.eqTrans
  unfold observationBody
  ipra_congr (observe a w (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl p, l.fstE, l.sndE, r.fstE, v.fstE, v.sndE] using [subst_observe]

private theorem observed_distance (a : PR 2) (w : PTm 2) (p q b N x R W C z : PTm n)
    (hb : Γ ⊢[PRAAx] tablesBounded a b N R z) (hc : Γ ⊢[PRAAx] tablesRegular a b N C z)
    (hw : Γ ⊢[PRAAx] weightsBounded w b x W) :
    Γ ⊢[PRAAx] distanceBounded (observe a w p b N x (clock b N R W C) z) (observe a w q b N x (clock b N R W C) z)
      (unit p+unit q) (unit p*unit q) := by
  let K := clock b N R W C
  let u := p+K
  let v := q+K
  let A := ap2 a u z
  let B := ap2 a v z
  have positive := positive_product (Γ := Γ) _ _ (unit_positive u) (unit_positive v)
  have raw := gram_determinant_distance w A B b N x R W (C*(unit u+unit v)) (unit u*unit v) positive
    (table_bound_at a u b N R z hb) (table_bound_at a v b N R z hb) hw (table_error_at a u v b N C z hc)
  have paid : Γ ⊢[PRAAx] le (amplification b N R W*C) (unit K) := (binary_length_correct _).andE₁
  apply shifted_distance _ _ _ _ _ _ paid
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) raw

/-- A single computed precision shift makes the original determinant observer a fast name. -/
theorem name_regular (a : PR 2) (w : PTm 2) (b N x R W C z : PTm n)
    (hb : Γ ⊢[PRAAx] tablesBounded a b N R z) (hc : Γ ⊢[PRAAx] tablesRegular a b N C z)
    (hw : Γ ⊢[PRAAx] weightsBounded w b x W) : Γ ⊢[PRAAx] pointCN (nameF a w) (data b N x (clock b N R W C) z) := by
  refine .allI (.allI ?_)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let sh (r : PTm n) := Syn.shift (Syn.shift r)
  let p : PTm (n+2) := var 1
  let q : PTm (n+2) := var 0
  let K := clock (sh b) (sh N) (sh R) (sh W) (sh C)
  have hb' : Δ ⊢[PRAAx] tablesBounded a (sh b) (sh N) (sh R) (sh z) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_tablesBounded] using hb.shift.shift
  have hc' : Δ ⊢[PRAAx] tablesRegular a (sh b) (sh N) (sh C) (sh z) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_tablesRegular] using hc.shift.shift
  have hw' : Δ ⊢[PRAAx] weightsBounded w (sh b) (sh x) (sh W) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_weightsBounded] using hw.shift.shift
  have finite := observed_distance a w p q (sh b) (sh N) (sh x) (sh R) (sh W) (sh C) (sh z) hb' hc' hw'
  simpa only [pointCN, Δ, sh, p, q, K, Syn.shift, subst_data, subst_clock, unit, GaussianEuclideanPointDistance.unit] using
    distance_congr (sample_at a w p (sh b) (sh N) (sh x) K (sh z)).eqSymm
      (sample_at a w q (sh b) (sh N) (sh x) K (sh z)).eqSymm (.eqRefl _) (.eqRefl _) finite

/-- The precision shift and original finite rows give the exact upper covolume as a real name. -/
theorem observed_covolume (a f : PR 2) (w : PTm 2) (b N x R W C z S y allowance : PTm n)
    (positive : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] tablesBounded a b N R z)
    (hc : Γ ⊢[PRAAx] tablesRegular a b N C z) (hw : Γ ⊢[PRAAx] weightsBounded w b x W)
    (hf : Γ ⊢[PRAAx] input f S y) (hr : Γ ⊢[PRAAx] realSamples (expF f) (singleData N S y))
    (caps : Γ.map Fm.shift ⊢[PRAAx] columnCaps w (observedTable a (var 0) (Syn.shift (clock b N R W C)) (Syn.shift z))
      (Syn.shift b) (Syn.shift N) (Syn.shift x)
      (raisedCapWith f (var 0) (Syn.shift N) (Syn.shift S) (Syn.shift y) (Syn.shift allowance))) :
    let d := data b N x (clock b N R W C) z
    Γ ⊢[PRAAx] realSamples (nameF a w) d ⋏ realOrder (nameF a w) (expF f) d (volumeData N S y) := by
  intro d
  apply cofinal_covolume f (nameF a w) w b N x S y d allowance
    (observedTable a (var 0) (Syn.shift (clock b N R W C)) (Syn.shift z)) positive hf hr
    (name_regular a w b N x R W C z hb hc hw) _ caps
  simpa only [d, observe, Syn.shift, subst_data] using
    sample_at (Γ := Γ.map Fm.shift) a w (var 0) (Syn.shift b) (Syn.shift N) (Syn.shift x)
      (Syn.shift (clock b N R W C)) (Syn.shift z)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGramObserver
