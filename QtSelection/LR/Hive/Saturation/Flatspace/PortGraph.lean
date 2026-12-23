import QtSelection.LR.Hive.Saturation.Flatspace.Circulation
import QtSelection.LR.Hive.Saturation.Flatspace.Forest

/-!
# The bipartite graph of flatspace sides and ports

A retained grid side meets one or two piece ports. A triangular piece has
one port, and a paired rhombus can carry two ports for its two channels.
Subdivision at the sides turns a cycle into compatible changes of the
oriented increments on those sides.
-/

namespace QtSelection.LR.Hive.Saturation

/-- Each retained edge meets one port on its up side and, unless it is a
boundary edge, a distinct port on its down side. -/
structure PiecePorts (E P : Type*) where
  up : E → P
  down : E → Option P
  down_ne_up : ∀ e, down e ≠ some (up e)

namespace PiecePorts

variable {E P A : Type*} (g : PiecePorts E P)

/-- Incidence of a retained side with an adjacent piece port. -/
def incident (e : E) (p : P) : Prop := g.up e = p ∨ g.down e = some p

/-- The subdivision graph, with side vertices on the left. -/
def graph : SimpleGraph (E ⊕ P) where
  Adj
    | .inl e, .inr p => g.incident e p
    | .inr p, .inl e => g.incident e p
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨by rintro (e | p) (e' | p') h <;> exact h⟩
  loopless := ⟨by rintro (e | p) h <;> exact h⟩

@[simp] theorem adj_side_port (e : E) (p : P) :
    g.graph.Adj (.inl e) (.inr p) ↔ g.incident e p := Iff.rfl

@[simp] theorem adj_port_side (e : E) (p : P) :
    g.graph.Adj (.inr p) (.inl e) ↔ g.incident e p := Iff.rfl

@[simp] theorem not_adj_sides (e e' : E) : ¬ g.graph.Adj (.inl e) (.inl e') := id

@[simp] theorem not_adj_ports (p p' : P) : ¬ g.graph.Adj (.inr p) (.inr p') := id

instance [DecidableEq P] (e : E) (p : P) : Decidable (g.incident e p) :=
  inferInstanceAs (Decidable (g.up e = p ∨ g.down e = some p))

instance [DecidableEq P] : DecidableRel g.graph.Adj := by
  rintro (e | p) (e' | p') <;> dsimp [graph] <;> infer_instance

variable [Fintype E] [Fintype P] [DecidableEq E] [DecidableEq P]

omit [DecidableEq E] in
/-- Boundary side vertices have a single incident port. -/
theorem neighborFinset_side_none (e : E) (h : g.down e = none) :
    g.graph.neighborFinset (.inl e) = {Sum.inr (g.up e)} := by
  ext u
  cases u with
  | inl x => simp
  | inr p => simp [incident, h, eq_comm]

/-- Interior side vertices have two distinct incident ports. -/
theorem neighborFinset_side_some (e : E) {p : P} (h : g.down e = some p) :
    g.graph.neighborFinset (.inl e) = {Sum.inr (g.up e), Sum.inr p} := by
  ext u
  cases u with
  | inl x => simp
  | inr q => simp [incident, h, eq_comm]

omit [DecidableEq E] in
/-- A port has one neighbor for each side incident to it. -/
theorem neighborFinset_port (p : P) :
    g.graph.neighborFinset (.inr p) =
      (Finset.univ.filter (fun e ↦ g.incident e p)).map Function.Embedding.inl := by
  ext u
  cases u <;> simp

/-- The side increment is the circulation from the side to its up port. -/
def sideFlow (F : (E ⊕ P) → (E ⊕ P) → A) (e : E) : A :=
  F (.inl e) (.inr (g.up e))

variable [AddCommGroup A] {F : (E ⊕ P) → (E ⊕ P) → A}

omit [DecidableEq E] in
/-- A balanced circulation vanishes on a side incident to a single port. -/
theorem sideFlow_eq_zero_of_down_none (hBalance : ∀ u, ∑ v ∈ g.graph.neighborFinset u, F u v = 0)
    {e : E} (h : g.down e = none) : g.sideFlow F e = 0 := by
  simpa [g.neighborFinset_side_none e h, sideFlow] using hBalance (.inl e)

/-- The outgoing circulation at the down port is the negative of the
increment read at the up port. -/
theorem flow_down_eq_neg_sideFlow (hBalance : ∀ u, ∑ v ∈ g.graph.neighborFinset u, F u v = 0)
    {e : E} {p : P} (h : g.down e = some p) : F (.inl e) (.inr p) = -g.sideFlow F e := by
  have hne : g.up e ≠ p := fun heq ↦ g.down_ne_up e (heq ▸ h)
  have hsum := hBalance (.inl e)
  rw [g.neighborFinset_side_some e h, Finset.sum_pair (by simpa)] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

/-- Recover every incidence flow from its side increment. -/
theorem flow_side_port_eq (hSupport : ∀ u v, ¬ g.graph.Adj u v → F u v = 0)
    (hBalance : ∀ u, ∑ v ∈ g.graph.neighborFinset u, F u v = 0) (e : E) (p : P) :
    F (.inl e) (.inr p) =
      (if g.up e = p then g.sideFlow F e else 0) -
      (if g.down e = some p then g.sideFlow F e else 0) := by
  by_cases hUp : g.up e = p
  · subst p
    simp [g.down_ne_up e, sideFlow]
  · by_cases hDown : g.down e = some p
    · simpa [hUp, hDown] using g.flow_down_eq_neg_sideFlow hBalance hDown
    · have h := hSupport (.inl e) (.inr p) (by simp [incident, hUp, hDown])
      simp [h, hUp, hDown]

/-- Kirchhoff balance at a port reads as equality of the total increments
on sides for which it is the up port and those for which it is the down port. -/
theorem sum_sideFlow_at_port (hAnti : ∀ u v, F v u = -F u v)
    (hSupport : ∀ u v, ¬ g.graph.Adj u v → F u v = 0)
    (hBalance : ∀ u, ∑ v ∈ g.graph.neighborFinset u, F u v = 0) (p : P) :
    (∑ e : E, if g.up e = p then g.sideFlow F e else 0) =
      ∑ e : E, if g.down e = some p then g.sideFlow F e else 0 := by
  have hSum : (∑ e : E, F (.inr p) (.inl e)) = 0 := by
    calc
      _ = ∑ e ∈ Finset.univ.filter (fun e ↦ g.incident e p), F (.inr p) (.inl e) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun e _ he ↦ ?_)
        exact hSupport (.inr p) (.inl e) (by simpa using he)
      _ = ∑ u ∈ g.graph.neighborFinset (.inr p), F (.inr p) u := by
        rw [g.neighborFinset_port p, Finset.sum_map]
        rfl
      _ = 0 := hBalance (.inr p)
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [← g.flow_side_port_eq hSupport hBalance, hAnti (.inr p), Finset.sum_neg_distrib, hSum, neg_zero]

/-- A nonzero circulation supported on the edges changes at least one side
increment. -/
theorem exists_sideFlow_ne_zero_of_nonzero (hAnti : ∀ u v, F v u = -F u v)
    (hSupport : ∀ u v, ¬ g.graph.Adj u v → F u v = 0)
    (hBalance : ∀ u, ∑ v ∈ g.graph.neighborFinset u, F u v = 0)
    (hF : ∃ u v, g.graph.Adj u v ∧ F u v ≠ 0) : ∃ e, g.sideFlow F e ≠ 0 := by
  have hCross {e : E} {p : P} (h : F (.inl e) (.inr p) ≠ 0) : g.sideFlow F e ≠ 0 := by
    intro he
    apply h
    rw [g.flow_side_port_eq hSupport hBalance, he]
    simp
  obtain ⟨e | p, e' | p', hEdge, hNe⟩ := hF
  · exact False.elim (g.not_adj_sides e e' hEdge)
  · exact ⟨e, hCross hNe⟩
  · refine ⟨e', hCross (p := p) ?_⟩
    intro hZero
    exact hNe (by rw [hAnti (.inl e') (.inr p), hZero, neg_zero])
  · exact False.elim (g.not_adj_ports p p' hEdge)

/-- A cycle in the subdivided graph produces nonzero increments on the
retained sides, satisfying the boundary and port balance equations. -/
theorem exists_sideFlow_of_not_isAcyclic (hG : ¬ g.graph.IsAcyclic) {c : A} (hc : c ≠ 0) :
    ∃ δ : E → A,
      (∀ e, g.down e = none → δ e = 0) ∧
      (∀ p, (∑ e : E, if g.up e = p then δ e else 0) =
        ∑ e : E, if g.down e = some p then δ e else 0) ∧
      ∃ e, δ e ≠ 0 := by
  obtain ⟨F, hAnti, hSupport, hBalance, hF⟩ := exists_circulation_of_not_isAcyclic hG hc
  exact ⟨g.sideFlow F, fun _ ↦ g.sideFlow_eq_zero_of_down_none hBalance,
    g.sum_sideFlow_at_port hAnti hSupport hBalance,
    g.exists_sideFlow_ne_zero_of_nonzero hAnti hSupport hBalance hF⟩

/-- In an acyclic subdivision, all side labels lie in `L` if the boundary
side labels lie in `L`, every relay port identifies its two side labels,
and the side labels around each remaining port sum to zero. A relay label
records the common label of the two sides through that channel. -/
theorem sideLabel_mem_of_acyclic (hG : g.graph.IsAcyclic) (L : AddSubgroup A)
    (sideLabel : E → A) (relayLabel : P → A) (relay : P → Prop)
    (hBoundary : ∀ e, g.down e = none → sideLabel e ∈ L)
    (hEq : ∀ p, relay p → ∀ e, g.incident e p → sideLabel e = relayLabel p)
    (hRelayDegree : ∀ p, relay p → 2 ≤ g.graph.degree (.inr p))
    (hTriangle : ∀ p, ¬ relay p →
      ∑ e ∈ Finset.univ.filter (fun e ↦ g.incident e p), sideLabel e = 0) :
    ∀ e, sideLabel e ∈ L := by
  let side : E ⊕ P → Prop := Sum.elim (fun _ ↦ True) relay
  let label : E ⊕ P → A := Sum.elim sideLabel relayLabel
  have h : ∀ u, side u → label u ∈ L := by
    apply sideLabel_mem_of_flatspace_forest g.graph L side label hG
    · rintro (e | p) (e' | p') hAdj h₁ h₂
      · exact False.elim (g.not_adj_sides e e' hAdj)
      · exact hEq p' h₂ e hAdj
      · exact (hEq p h₁ e' hAdj).symm
      · exact False.elim (g.not_adj_ports p p' hAdj)
    · rintro (e | p) (e' | p') hAdj hn
      · exact (hn trivial).elim
      · exact (hn trivial).elim
      · trivial
      · exact False.elim (g.not_adj_ports p p' hAdj)
    · rintro (e | p) hn
      · exact (hn trivial).elim
      · rw [g.neighborFinset_port p, Finset.sum_map]
        exact hTriangle p hn
    · rintro (e | p) hSide hBad
      · cases hd : g.down e with
        | none => exact (hBad (hBoundary e hd)).elim
        | some q =>
          have hne : g.up e ≠ q := fun heq ↦ g.down_ne_up e (heq ▸ hd)
          rw [SimpleGraph.degree, g.neighborFinset_side_some e hd, Finset.card_pair (by simpa)]
      · exact hRelayDegree p hSide
  exact fun e ↦ h (.inl e) trivial

end PiecePorts

end QtSelection.LR.Hive.Saturation
