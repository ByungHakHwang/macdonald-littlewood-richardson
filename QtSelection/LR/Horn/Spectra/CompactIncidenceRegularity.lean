import QtSelection.LR.Horn.Spectra.CompactIncidenceLocalConservation

/-!
# Finiteness of a compact regular fibre

When every point of a fibre has a local inverse chart, the fibre is
discrete. A closed fibre in a compact space therefore has finite
cardinality.
-/

noncomputable section

open Set Topology

namespace QtSelection.LR.Horn

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A closed incidence with compact solution space has finite fibre
at every parameter where the projection is locally invertible. -/
theorem finite_compactIncidenceFiber_of_localInverses [CompactSpace X]
    (C : Set (X × Y)) (hC : IsClosed C) (y₀ : Y)
    (hLocal : ∀ z : C, z.val.2 = y₀ → ∃ e : OpenPartialHomeomorph C Y,
      z ∈ e.source ∧ EqOn e (fun w : C ↦ w.val.2) e.source) :
    Finite (CompactIncidenceFiber C y₀) := by
  let F := CompactIncidenceFiber C y₀
  have hF : IsClosed {x : X | (x,y₀) ∈ C} := hC.preimage (continuous_id.prodMk continuous_const)
  let _ : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let j (x : F) : C := ⟨(x.val,y₀),x.property⟩
  have hJ : Continuous j := ((continuous_subtype_val : Continuous (Subtype.val : F → X)).prodMk
    continuous_const).subtype_mk _
  have hJInj : Function.Injective j := fun x z h ↦ Subtype.ext (congrArg (fun q : C ↦ q.val.1) h)
  have hDisc : DiscreteTopology F := discreteTopology_iff_isOpen_singleton.mpr (fun x ↦ by
    obtain ⟨e,hx,he⟩ := hLocal (j x) rfl
    have hOpen : IsOpen (j ⁻¹' e.source) := e.open_source.preimage hJ
    have hEq : j ⁻¹' e.source = {x} := by
      ext z
      constructor
      · intro hz
        have hzo : j z ∈ e.source := hz
        have hz' : e (j z) = e (j x) := (he hzo).trans (he hx).symm
        exact Set.mem_singleton_iff.mpr (hJInj (e.injOn hzo hx hz'))
      · rintro rfl
        exact hx
    exact hEq ▸ hOpen)
  let _ : DiscreteTopology F := hDisc
  exact finite_of_compact_of_discrete

end QtSelection.LR.Horn
