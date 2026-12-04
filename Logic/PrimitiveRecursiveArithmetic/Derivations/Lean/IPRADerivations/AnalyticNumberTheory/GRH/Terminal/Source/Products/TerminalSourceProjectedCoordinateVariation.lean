import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceProjectedCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortRowsVariation

/-!
# Variation of the original projected source coordinate table

A source packet supplies a group-input matrix and the scaled projector
column independently for every original class and chosen column. The
actual finite group products give uniform bounds and distances on the
ordered class tables that feed the determinant observer.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectedCoordinateVariation

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalSourceProjectedCoordinates (inputs subst_inputs coefficients subst_coefficients
  projectedColumn projectedCoordinates subst_projectedCoordinates projected_coordinate_at)
open TerminalRowGramVariation (entriesBounded subst_entriesBounded entriesClose subst_entriesClose)
open TerminalSourceShortRowsVariation (classEntriesBounded subst_classEntriesBounded
  classEntriesClose subst_classEntriesClose map_cell_bound map_cell_distance)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalHorner (positive_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def packetBoundsAt (P N k q R p : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift k) ⟶
    entriesBounded (inputs (Syn.shift P) (Syn.shift p) (var 0)) (Syn.shift N) (Syn.shift q) (Syn.shift R) ⋏
    entriesBounded (coefficients (Syn.shift P) (Syn.shift p) (var 0)) (Syn.shift q) one (Syn.shift q))

ipra_subst packetBoundsAt [subst_lt, subst_entriesBounded, subst_inputs, subst_coefficients,
  Syn.subst_shift, Syn.shift_subst, PTm.subst_succ, PTm.subst_zero]

/-- Bounds on the original Weyl inputs and their scaled group coefficients. -/
def projectionPacketBounds (P c N k q R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift c) ⟶
    packetBoundsAt (Syn.shift P) (Syn.shift N) (Syn.shift k) (Syn.shift q) (Syn.shift R) (var 0))

ipra_subst projectionPacketBounds [subst_lt, subst_packetBoundsAt, Syn.subst_shift, Syn.shift_subst]

def packetDistancesAt (P Q N k q A B D p : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift k) ⟶
    entriesClose (inputs (Syn.shift P) (Syn.shift p) (var 0)) (inputs (Syn.shift Q) (Syn.shift p) (var 0))
      (Syn.shift N) (Syn.shift q) (Syn.shift A) (Syn.shift D) ⋏
    entriesClose (coefficients (Syn.shift P) (Syn.shift p) (var 0)) (coefficients (Syn.shift Q) (Syn.shift p) (var 0))
      (Syn.shift q) one (Syn.shift B) (Syn.shift D))

ipra_subst packetDistancesAt [subst_lt, subst_entriesClose, subst_inputs, subst_coefficients,
  Syn.subst_shift, Syn.shift_subst, PTm.subst_succ, PTm.subst_zero]

/-- Corresponding input and coefficient entries vary at the common numerical denominator. -/
def projectionPacketDistances (P Q c N k q A B D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift c) ⟶
    packetDistancesAt (Syn.shift P) (Syn.shift Q) (Syn.shift N) (Syn.shift k) (Syn.shift q)
      (Syn.shift A) (Syn.shift B) (Syn.shift D) (var 0))

ipra_subst projectionPacketDistances [subst_lt, subst_packetDistancesAt, Syn.subst_shift, Syn.shift_subst]

private theorem packet_class_bounds (P c N k q R p : PTm n) (h : Γ ⊢[PRAAx] projectionPacketBounds P c N k q R)
    (hp : Γ ⊢[PRAAx] lt p c) : Γ ⊢[PRAAx] packetBoundsAt P N k q R p := by
  have rule : Γ ⊢[PRAAx] lt p c ⟶ packetBoundsAt P N k q R p := by
    simpa only [projectionPacketBounds, Fm.subst_imp, subst_lt, subst_packetBoundsAt, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using h.allE p
  exact .impE rule hp

private theorem packet_column_bounds (P N k q R p j : PTm n) (h : Γ ⊢[PRAAx] packetBoundsAt P N k q R p)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] entriesBounded (inputs P p j) N q R ⋏ entriesBounded (coefficients P p j) q one q := by
  have rule : Γ ⊢[PRAAx] lt j k ⟶
      entriesBounded (inputs P p j) N q R ⋏ entriesBounded (coefficients P p j) q one q := by
    simpa only [packetBoundsAt, Fm.subst_imp, Fm.subst_and, subst_lt, subst_entriesBounded, subst_inputs,
      subst_coefficients, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_succ, PTm.subst_zero]
      using h.allE j
  exact .impE rule hj

private theorem packet_class_distances (P Q c N k q A B D p : PTm n)
    (h : Γ ⊢[PRAAx] projectionPacketDistances P Q c N k q A B D) (hp : Γ ⊢[PRAAx] lt p c) :
    Γ ⊢[PRAAx] packetDistancesAt P Q N k q A B D p := by
  have rule : Γ ⊢[PRAAx] lt p c ⟶ packetDistancesAt P Q N k q A B D p := by
    simpa only [projectionPacketDistances, Fm.subst_imp, subst_lt, subst_packetDistancesAt, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using h.allE p
  exact .impE rule hp

private theorem packet_column_distances (P Q N k q A B D p j : PTm n)
    (h : Γ ⊢[PRAAx] packetDistancesAt P Q N k q A B D p) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] entriesClose (inputs P p j) (inputs Q p j) N q A D ⋏
      entriesClose (coefficients P p j) (coefficients Q p j) q one B D := by
  have rule : Γ ⊢[PRAAx] lt j k ⟶ entriesClose (inputs P p j) (inputs Q p j) N q A D ⋏
        entriesClose (coefficients P p j) (coefficients Q p j) q one B D := by
    simpa only [packetDistancesAt, Fm.subst_imp, Fm.subst_and, subst_lt, subst_entriesClose, subst_inputs,
      subst_coefficients, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, PTm.subst_succ, PTm.subst_zero]
      using h.allE j
  exact .impE rule hj

private theorem projected_class_bounded (P c N k q R p : PTm n)
    (h : Γ ⊢[PRAAx] packetBoundsAt P N k q R p) (hp : Γ ⊢[PRAAx] lt p c) :
    Γ ⊢[PRAAx] entriesBounded (entry (projectedCoordinates P c N k q) p) N k (q*(R*q)) := by
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (v : PTm n) := Syn.shift (Syn.shift v)
  let r : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let Δ := lt j (sh k) :: (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift).map Fm.shift
  have hr : Δ ⊢[PRAAx] lt r (sh N) :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift N) Prf.hyp0).wk
  have hj : Δ ⊢[PRAAx] lt j (sh k) := Prf.hyp0
  have hp' : Δ ⊢[PRAAx] lt (sh p) (sh c) := (Order.shift_lt (Order.shift_lt hp).wk).wk
  have h' : Δ ⊢[PRAAx] packetBoundsAt (sh P) (sh N) (sh k) (sh q) (sh R) (sh p) := by
    simpa only [Δ, sh, r, j, Fm.shift, Syn.shift, subst_packetBoundsAt, List.map_cons] using h.shift.wk.shift.wk
  have packet := packet_column_bounds (sh P) (sh N) (sh k) (sh q) (sh R) (sh p) j h' hj
  have e := projected_coordinate_at (sh P) (sh c) (sh N) (sh k) (sh q) (sh p) r j hp' hr hj
  have bound := map_cell_bound (inputs (sh P) (sh p) j) (coefficients (sh P) (sh p) j)
    (sh N) (sh q) one (sh R) (sh q) r zero packet.andE₁ packet.andE₂ hr (le_refl one)
  simpa only [Δ, sh, r, j, Syn.shift, subst_projectedCoordinates, subst_entry, PTm.subst_mul, PTm.subst_succ,
    PTm.subst_zero, Syn.subst_var, Fin.succ_zero_eq_one] using
    bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) bound

/-- The original group products bound the actual projected class-coordinate observations. -/
theorem projected_coordinates_bounded (P c N k q R : PTm n)
    (h : Γ ⊢[PRAAx] projectionPacketBounds P c N k q R) :
    Γ ⊢[PRAAx] classEntriesBounded (projectedCoordinates P c N k q) c N k (q*(R*q)) := by
  refine .allI (.impI ?_)
  let sh (v : PTm n) := Syn.shift v
  let Δ := lt (var 0) (sh c) :: Γ.map Fm.shift
  have h' : Δ ⊢[PRAAx] projectionPacketBounds (sh P) (sh c) (sh N) (sh k) (sh q) (sh R) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_projectionPacketBounds] using h.shift.wk
  have hp : Δ ⊢[PRAAx] lt (var 0) (sh c) := Prf.hyp0
  simpa only [Δ, sh, Syn.shift, subst_projectedCoordinates, PTm.subst_mul] using
    projected_class_bounded (sh P) (sh c) (sh N) (sh k) (sh q) (sh R) (var 0)
      (packet_class_bounds _ _ _ _ _ _ _ h' hp) hp

private theorem projected_class_close (P Q c N k q R A B D p : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] packetBoundsAt P N k q R p)
    (hQ : Γ ⊢[PRAAx] packetBoundsAt Q N k q R p)
    (h : Γ ⊢[PRAAx] packetDistancesAt P Q N k q A B D p) (hp : Γ ⊢[PRAAx] lt p c) :
    Γ ⊢[PRAAx] entriesClose (entry (projectedCoordinates P c N k q) p) (entry (projectedCoordinates Q c N k q) p)
      N k (q*(A*q+R*B)) D := by
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (v : PTm n) := Syn.shift (Syn.shift v)
  let r : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let Δ := lt j (sh k) :: (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift).map Fm.shift
  have hr : Δ ⊢[PRAAx] lt r (sh N) :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift N) Prf.hyp0).wk
  have hj : Δ ⊢[PRAAx] lt j (sh k) := Prf.hyp0
  have hp' : Δ ⊢[PRAAx] lt (sh p) (sh c) := (Order.shift_lt (Order.shift_lt hp).wk).wk
  have hD' : Δ ⊢[PRAAx] le one (sh D) := (Order.shift_one_le (Order.shift_one_le hD).wk).wk
  have hP' : Δ ⊢[PRAAx] packetBoundsAt (sh P) (sh N) (sh k) (sh q) (sh R) (sh p) := by
    simpa only [Δ, sh, j, Fm.shift, Syn.shift, subst_packetBoundsAt, List.map_cons] using hP.shift.wk.shift.wk
  have hQ' : Δ ⊢[PRAAx] packetBoundsAt (sh Q) (sh N) (sh k) (sh q) (sh R) (sh p) := by
    simpa only [Δ, sh, j, Fm.shift, Syn.shift, subst_packetBoundsAt, List.map_cons] using hQ.shift.wk.shift.wk
  have h' : Δ ⊢[PRAAx] packetDistancesAt (sh P) (sh Q) (sh N) (sh k) (sh q) (sh A) (sh B) (sh D) (sh p) := by
    simpa only [Δ, sh, j, Fm.shift, Syn.shift, subst_packetDistancesAt, List.map_cons] using h.shift.wk.shift.wk
  have first := packet_column_bounds (sh P) (sh N) (sh k) (sh q) (sh R) (sh p) j hP' hj
  have second := packet_column_bounds (sh Q) (sh N) (sh k) (sh q) (sh R) (sh p) j hQ' hj
  have distance := packet_column_distances (sh P) (sh Q) (sh N) (sh k) (sh q) (sh A) (sh B) (sh D) (sh p) j h' hj
  have e := projected_coordinate_at (sh P) (sh c) (sh N) (sh k) (sh q) (sh p) r j hp' hr hj
  have f := projected_coordinate_at (sh Q) (sh c) (sh N) (sh k) (sh q) (sh p) r j hp' hr hj
  have close := map_cell_distance (inputs (sh P) (sh p) j) (inputs (sh Q) (sh p) j)
    (coefficients (sh P) (sh p) j) (coefficients (sh Q) (sh p) j) (sh N) (sh q) one (sh R) (sh q)
    (sh A) (sh B) (sh D) r zero hD' second.andE₁ first.andE₂ distance.andE₁ distance.andE₂ hr (le_refl one)
  simpa only [Δ, sh, r, j, Syn.shift, subst_projectedCoordinates, subst_entry, PTm.subst_mul, PTm.subst_add,
    Syn.subst_var, Fin.succ_zero_eq_one] using distance_congr e.eqSymm f.eqSymm (.eqRefl _) (.eqRefl _) close

/-- Variation of the original packet factors transports to every actual projected coordinate. -/
theorem projected_coordinates_close (P Q c N k q R A B D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] projectionPacketBounds P c N k q R)
    (hQ : Γ ⊢[PRAAx] projectionPacketBounds Q c N k q R) (h : Γ ⊢[PRAAx] projectionPacketDistances P Q c N k q A B D) :
    Γ ⊢[PRAAx] classEntriesClose (projectedCoordinates P c N k q) (projectedCoordinates Q c N k q) c N k (q*(A*q+R*B)) D := by
  refine .allI (.impI ?_)
  let sh (v : PTm n) := Syn.shift v
  let Δ := lt (var 0) (sh c) :: Γ.map Fm.shift
  have d : Δ ⊢[PRAAx] le one (sh D) := (Order.shift_one_le hD).wk
  have hP' : Δ ⊢[PRAAx] projectionPacketBounds (sh P) (sh c) (sh N) (sh k) (sh q) (sh R) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_projectionPacketBounds] using hP.shift.wk
  have hQ' : Δ ⊢[PRAAx] projectionPacketBounds (sh Q) (sh c) (sh N) (sh k) (sh q) (sh R) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_projectionPacketBounds] using hQ.shift.wk
  have h' : Δ ⊢[PRAAx] projectionPacketDistances (sh P) (sh Q) (sh c) (sh N) (sh k) (sh q) (sh A) (sh B) (sh D) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_projectionPacketDistances] using h.shift.wk
  have hp : Δ ⊢[PRAAx] lt (var 0) (sh c) := Prf.hyp0
  simpa only [Δ, sh, Syn.shift, subst_projectedCoordinates, PTm.subst_mul, PTm.subst_add] using
    projected_class_close (sh P) (sh Q) (sh c) (sh N) (sh k) (sh q) (sh R) (sh A) (sh B) (sh D) (var 0) d
      (packet_class_bounds _ _ _ _ _ _ _ hP' hp) (packet_class_bounds _ _ _ _ _ _ _ hQ' hp)
      (packet_class_distances _ _ _ _ _ _ _ _ _ _ h' hp) hp

/-- Pack the unchanged class, Weyl, column and group counts with the original packet datum. -/
def projectionObserverData (c N k q z : PTm n) : PTm n :=
  pairT (pairT c N) (pairT (pairT k q) z)

private def observerBody (a : PR 2) (p d : PTm n) : PTm n :=
  projectedCoordinates (ap2 a p (sndT (sndT d))) (fstT (fstT d)) (sndT (fstT d))
    (fstT (fstT (sndT d))) (sndT (fstT (sndT d)))

/-- The source observer computes the original projections separately at each precision. -/
def projectionObserverF (a : PR 2) : PR 2 := PTm.toPR (observerBody a (var 0) (var 1))

ipra_subst projectionObserverData [subst_pairT]
ipra_subst observerBody [subst_projectedCoordinates, subst_ap2, subst_fstT, subst_sndT]

theorem projection_observer_at (a : PR 2) (p c N k q z : PTm n) :
    Γ ⊢[PRAAx] ap2 (projectionObserverF a) p (projectionObserverData c N k q z) ≐
      projectedCoordinates (ap2 a p z) c N k q := by
  let d := projectionObserverData c N k q z
  have lhs : Γ ⊢[PRAAx] ap2 (projectionObserverF a) p d ≐ observerBody a p d := by
    simpa only [projectionObserverF, ap2, subst_observerBody, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      using toPR_eq (Γ := Γ) (observerBody a (var 0) (var 1) : PTm 2) ![p,d]
  have l : Γ ⊢[PRAAx] fstT d ≐ pairT c N := fst_pair _ _
  have r : Γ ⊢[PRAAx] sndT d ≐ pairT (pairT k q) z := snd_pair _ _
  apply lhs.eqTrans
  unfold observerBody
  ipra_congr (projectedCoordinates (ap2 a (var 0) (var 1)) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl p, r.sndE, l.fstE, l.sndE, r.fstE.fstE, r.fstE.sndE]
    using [subst_projectedCoordinates, subst_ap2]

private theorem class_bounds_congr {X Y c N k R : PTm n} (h : Γ ⊢[PRAAx] X ≐ Y)
    (bound : Γ ⊢[PRAAx] classEntriesBounded X c N k R) : Γ ⊢[PRAAx] classEntriesBounded Y c N k R := by
  simpa [subst_classEntriesBounded] using
    Prf.eqSubst (classEntriesBounded (var 0) (var 1) (var 2) (var 3) (var 4) : Fm PTm 5)
      ![X,c,N,k,R] ![Y,c,N,k,R] (fun i => by fin_cases i <;> first | exact h | exact .eqRefl _)
      (by simpa [subst_classEntriesBounded] using bound)

private theorem class_distances_congr {X X' Y Y' c N k A A' D : PTm n}
    (x : Γ ⊢[PRAAx] X ≐ X') (y : Γ ⊢[PRAAx] Y ≐ Y') (h : Γ ⊢[PRAAx] A ≐ A')
    (bound : Γ ⊢[PRAAx] classEntriesClose X Y c N k A D) :
    Γ ⊢[PRAAx] classEntriesClose X' Y' c N k A' D := by
  have xlast : ![X,Y,c,N,k,A,D] (6 : Fin 7) = D := rfl
  have ylast : ![X',Y',c,N,k,A',D] (6 : Fin 7) = D := rfl
  have xprev : ![X,Y,c,N,k,A,D] (5 : Fin 7) = A := rfl
  have yprev : ![X',Y',c,N,k,A',D] (5 : Fin 7) = A' := rfl
  simpa [subst_classEntriesClose, yprev, ylast] using
    Prf.eqSubst (classEntriesClose (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : Fm PTm 7)
      ![X,Y,c,N,k,A,D] ![X',Y',c,N,k,A',D]
      (fun i => by fin_cases i <;> first | exact x | exact y | exact h | exact .eqRefl _)
      (by simpa [subst_classEntriesClose, xprev, xlast] using bound)

/-- A source packet magnitude bound yields the required bound at the same observer clock. -/
theorem projection_observer_bound (a : PR 2) (p c N k q R z : PTm n)
    (h : Γ ⊢[PRAAx] projectionPacketBounds (ap2 a p z) c N k q R) :
    Γ ⊢[PRAAx] classEntriesBounded (ap2 (projectionObserverF a) p (projectionObserverData c N k q z)) c N k (q*(R*q)) :=
  class_bounds_congr (projection_observer_at a p c N k q z).eqSymm
    (projected_coordinates_bounded (ap2 a p z) c N k q R h)

/-- The output rate for the two original source observation clocks. -/
theorem projection_observer_distance (a : PR 2) (p t c N k q R A B z : PTm n)
    (hp : Γ ⊢[PRAAx] projectionPacketBounds (ap2 a p z) c N k q R)
    (ht : Γ ⊢[PRAAx] projectionPacketBounds (ap2 a t z) c N k q R)
    (e : Γ ⊢[PRAAx] projectionPacketDistances (ap2 a p z) (ap2 a t z) c N k q
      (A*(unit p+unit t)) (B*(unit p+unit t)) (unit p*unit t)) :
    Γ ⊢[PRAAx] classEntriesClose (ap2 (projectionObserverF a) p (projectionObserverData c N k q z))
      (ap2 (projectionObserverF a) t (projectionObserverData c N k q z)) c N k
      ((q*(A*q+R*B))*(unit p+unit t)) (unit p*unit t) :=
  class_distances_congr (projection_observer_at a p c N k q z).eqSymm (projection_observer_at a t c N k q z).eqSymm
    (by ipra_ring)
    (projected_coordinates_close (ap2 a p z) (ap2 a t z) c N k q R (A*(unit p+unit t)) (B*(unit p+unit t)) (unit p*unit t)
      (positive_product _ _ (unit_positive p) (unit_positive t)) hp ht e)

/-- Open-context magnitude and clock estimates consumed by the source determinant observer. -/
theorem projection_observer_inputs (a : PR 2) (c N k q R A B z : PTm n)
    (bound : Γ.map Fm.shift ⊢[PRAAx] projectionPacketBounds
      (ap2 a (var 0) (Syn.shift z)) (Syn.shift c) (Syn.shift N) (Syn.shift k) (Syn.shift q) (Syn.shift R))
    (error : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] projectionPacketDistances
      (ap2 a (var 1) (Syn.shift (Syn.shift z))) (ap2 a (var 0) (Syn.shift (Syn.shift z)))
      (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift q))
      (Syn.shift (Syn.shift A)*(unit (var 1)+unit (var 0))) (Syn.shift (Syn.shift B)*(unit (var 1)+unit (var 0)))
      (unit (var 1)*unit (var 0))) :
    let d := projectionObserverData c N k q z
    (Γ.map Fm.shift ⊢[PRAAx] classEntriesBounded (ap2 (projectionObserverF a) (var 0) (Syn.shift d))
      (Syn.shift c) (Syn.shift N) (Syn.shift k) (Syn.shift (q*(R*q)))) ∧
    ((Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] classEntriesClose
      (ap2 (projectionObserverF a) (var 1) (Syn.shift (Syn.shift d)))
      (ap2 (projectionObserverF a) (var 0) (Syn.shift (Syn.shift d)))
      (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift k))
      (Syn.shift (Syn.shift (q*(A*q+R*B)))*(unit (var 1)+unit (var 0))) (unit (var 1)*unit (var 0))) := by
  intro d
  constructor
  · simpa only [d, Syn.shift, subst_projectionObserverData, PTm.subst_mul] using
      projection_observer_bound a (var 0) (Syn.shift c) (Syn.shift N) (Syn.shift k) (Syn.shift q)
        (Syn.shift R) (Syn.shift z) bound
  · let Δ := (Γ.map Fm.shift).map Fm.shift
    let sh (v : PTm n) := Syn.shift (Syn.shift v)
    let p : PTm (n+2) := var 1
    let t : PTm (n+2) := var 0
    have first : Δ ⊢[PRAAx] projectionPacketBounds (ap2 a p (sh z)) (sh c) (sh N) (sh k) (sh q) (sh R) := by
      simpa only [Δ, p, sh, Fm.shift, Syn.shift, subst_projectionPacketBounds, subst_ap2, Syn.subst_var,
        Fin.succ_zero_eq_one] using bound.shift
    have second : Δ ⊢[PRAAx] projectionPacketBounds (ap2 a t (sh z)) (sh c) (sh N) (sh k) (sh q) (sh R) := by
      have all : Γ ⊢[PRAAx] .all (projectionPacketBounds (ap2 a (var 0) (Syn.shift z))
        (Syn.shift c) (Syn.shift N) (Syn.shift k) (Syn.shift q) (Syn.shift R)) := .allI bound
      have h' := all.shift.allOpen
      simp only [Fm.shift, Fm.subst_all, subst_projectionPacketBounds, subst_ap2,
        Syn.subst_var, Foundations.BoundedFormulas.subst_up_shift', Syn.up_zero] at h'
      simpa only [Δ, sh, t, Syn.shift] using h'
    simpa only [Δ, sh, d, p, t, Syn.shift, subst_projectionObserverData, PTm.subst_mul, PTm.subst_add] using
      projection_observer_distance a p t (sh c) (sh N) (sh k) (sh q) (sh R) (sh A) (sh B) (sh z) first second error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectedCoordinateVariation
