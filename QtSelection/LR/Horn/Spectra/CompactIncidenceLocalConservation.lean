import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Local conservation for closed incidence families

A finite fibre of a closed projection is locally constant when the
projection restricts to a homeomorphism near each point of that fibre.
For a closed incidence relation, compactness of the space of candidate
solutions makes the projection closed.
-/

noncomputable section

open Set Filter Topology

namespace QtSelection.LR.Horn

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def partialHomeomorphOfEqOn (e : OpenPartialHomeomorph X Y) (p : X → Y)
    (h : EqOn e p e.source) : OpenPartialHomeomorph X Y where
  toFun := p
  invFun := e.symm
  source := e.source
  target := e.target
  map_source' _ hx := h hx ▸ e.map_source hx
  map_target' _ := e.map_target
  left_inv' _ hx := (congrArg e.symm (h hx)).symm.trans (e.left_inv hx)
  right_inv' _ hy := (h (e.map_target hy)).symm.trans (e.right_inv hy)
  continuousOn_toFun := e.continuousOn.congr (fun _ hx ↦ (h hx).symm)
  continuousOn_invFun := e.continuousOn_symm
  open_source := e.open_source
  open_target := e.open_target

/-- Around a finite fibre of a closed map, local inverse charts at the
central points give a discrete trivialization of the projection. -/
theorem isEvenlyCovered_of_closedMap_of_localInverses [T2Space X]
    (p : X → Y) (hp : IsClosedMap p) (y₀ : Y) (hFin : (p ⁻¹' {y₀}).Finite)
    (hLocal : ∀ z ∈ p ⁻¹' {y₀}, ∃ e : OpenPartialHomeomorph X Y, z ∈ e.source ∧ EqOn e p e.source) :
    IsEvenlyCovered p y₀ (p ⁻¹' {y₀}) := by
  apply hp.isEvenlyCovered_of_openPartialHomeomorph hFin
  intro z hz
  obtain ⟨e, hze, he⟩ := hLocal z hz
  exact ⟨partialHomeomorphOfEqOn e p he, hze, rfl⟩

/-- A central fibre over an evenly covered point is equivalent to every
fibre over a sufficiently close parameter. -/
theorem eventually_nonempty_equiv_fiber_of_isEvenlyCovered (p : X → Y) (y₀ : Y)
    (h : IsEvenlyCovered p y₀ (p ⁻¹' {y₀})) :
    ∀ᶠ y in 𝓝 y₀, Nonempty ((p ⁻¹' {y₀}) ≃ (p ⁻¹' {y})) := by
  obtain ⟨hDiscrete, U, hy₀, hU, hOpen, H, hH⟩ := h
  filter_upwards [hU.mem_nhds hy₀] with y hy
  let hyCover : IsEvenlyCovered p y (p ⁻¹' {y₀}) := ⟨hDiscrete, U, hy, hU, hOpen, H, hH⟩
  exact ⟨hyCover.fiberHomeomorph.toEquiv⟩

/-- The solutions to an incidence relation at the given parameter. -/
abbrev CompactIncidenceFiber (C : Set (X × Y)) (y : Y) := {x : X // (x, y) ∈ C}

private abbrev incidenceProjection (C : Set (X × Y)) : C → Y := fun z ↦ z.val.2

private def incidenceFiberEquiv (C : Set (X × Y)) (y : Y) :
    CompactIncidenceFiber C y ≃ (incidenceProjection C ⁻¹' {y}) where
  toFun x := ⟨⟨(x.val, y), x.property⟩, rfl⟩
  invFun z := ⟨z.val.val.1, by
    have h : z.val.val.2 = y := z.property
    exact Eq.mp (congrArg (fun t ↦ (z.val.val.1, t) ∈ C) h) z.val.property⟩
  left_inv _ := rfl
  right_inv z := by
    have h : z.val.val.2 = y := z.property
    exact Subtype.ext (Subtype.ext (Prod.ext rfl h.symm))

/-- In a closed incidence relation over a compact Hausdorff space of
candidate solutions, local inverse charts at every central solution
give a local equivalence of all nearby fibres with the finite central fibre. -/
theorem eventually_nonempty_equiv_compactIncidenceFiber [CompactSpace X] [T2Space X] [T2Space Y]
    (C : Set (X × Y)) (hC : IsClosed C) (y₀ : Y) (hFin : Finite (CompactIncidenceFiber C y₀))
    (hLocal : ∀ z : C, z.val.2 = y₀ → ∃ e : OpenPartialHomeomorph C Y,
      z ∈ e.source ∧ EqOn e (fun w : C ↦ w.val.2) e.source) :
    ∀ᶠ y in 𝓝 y₀, Nonempty (CompactIncidenceFiber C y₀ ≃ CompactIncidenceFiber C y) := by
  have hClosed : IsClosedMap (incidenceProjection C) :=
    isClosedMap_snd_of_compactSpace.comp hC.isClosedMap_subtype_val
  have hFinite : (incidenceProjection C ⁻¹' {y₀}).Finite :=
    Finite.of_equiv _ (incidenceFiberEquiv C y₀)
  have hEven := isEvenlyCovered_of_closedMap_of_localInverses (incidenceProjection C) hClosed y₀ hFinite
    (fun z hz ↦ hLocal z hz)
  filter_upwards [eventually_nonempty_equiv_fiber_of_isEvenlyCovered _ _ hEven] with y hy
  exact ⟨(incidenceFiberEquiv C y₀).trans (hy.some.trans (incidenceFiberEquiv C y).symm)⟩

/-- Local cardinality conservation for a closed compact incidence relation. -/
theorem eventually_card_compactIncidenceFiber_eq [CompactSpace X] [T2Space X] [T2Space Y]
    (C : Set (X × Y)) (hC : IsClosed C) (y₀ : Y) (hFin : Finite (CompactIncidenceFiber C y₀))
    (hLocal : ∀ z : C, z.val.2 = y₀ → ∃ e : OpenPartialHomeomorph C Y,
      z ∈ e.source ∧ EqOn e (fun w : C ↦ w.val.2) e.source) :
    ∀ᶠ y in 𝓝 y₀, Finite (CompactIncidenceFiber C y) ∧
      Nat.card (CompactIncidenceFiber C y) = Nat.card (CompactIncidenceFiber C y₀) := by
  filter_upwards [eventually_nonempty_equiv_compactIncidenceFiber C hC y₀ hFin hLocal] with y hy
  exact ⟨Finite.of_equiv _ hy.some, Nat.card_congr hy.some.symm⟩

/-- A finite special fibre with local inverse charts has the same count
as a dense family of fibres with constant cardinality. -/
theorem card_compactIncidenceFiber_eq_of_dense [CompactSpace X] [T2Space X] [T2Space Y]
    (C : Set (X × Y)) (hC : IsClosed C) (y₀ : Y) (hFin : Finite (CompactIncidenceFiber C y₀))
    (hLocal : ∀ z : C, z.val.2 = y₀ → ∃ e : OpenPartialHomeomorph C Y,
      z ∈ e.source ∧ EqOn e (fun w : C ↦ w.val.2) e.source)
    {G : Set Y} (hG : Dense G) {m : ℕ} (hCount : ∀ y ∈ G, Nat.card (CompactIncidenceFiber C y) = m) :
    Nat.card (CompactIncidenceFiber C y₀) = m := by
  have hNear := eventually_card_compactIncidenceFiber_eq C hC y₀ hFin hLocal
  obtain ⟨y, hyG, hyNear⟩ := hG.inter_nhds_nonempty hNear
  exact hyNear.2.symm.trans (hCount y hyG)

end QtSelection.LR.Horn
