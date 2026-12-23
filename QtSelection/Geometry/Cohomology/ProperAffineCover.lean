import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Extending an affine-open cover of a proper fibre

After shrinking the affine base to a principal neighborhood of the point,
the same family of affine opens covers the preimage. This preserves the
cardinality of the cover.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace QtSelection.Geometry.Cohomology

universe u v

variable {X Y : Scheme.{u}}

/-- Affine opens covering the fibre over `y` restrict to affine opens
covering the preimage of a principal neighborhood of `y`. -/
theorem exists_principal_affine_cover_preimage_of_fiber_below (f : X ⟶ Y)
    [UniversallyClosed f] [IsAffine Y] (y : Y) (W : Y.Opens) (hy : y ∈ W)
    {ι : Type v} (V : ι → X.Opens) (hAffine : ∀ i, IsAffineOpen (V i))
    (hCover : ∀ x : f.fiber y, ∃ i, f.fiberι y x ∈ V i) :
    ∃ s : Γ(Y, ⊤), y ∈ Y.basicOpen s ∧ Y.basicOpen s ≤ W ∧
      (⨆ i, V i ⊓ f ⁻¹ᵁ (Y.basicOpen s)) = f ⁻¹ᵁ (Y.basicOpen s) ∧
      ∀ i, IsAffineOpen (V i ⊓ f ⁻¹ᵁ (Y.basicOpen s)) := by
  let Z := ((⨆ i, V i : X.Opens) : Set X)ᶜ
  have hClosed : IsClosed Z := (⨆ i, V i : X.Opens).isOpen.isClosed_compl
  let W' : Y.Opens := ⟨(f '' Z)ᶜ, (f.isClosedMap _ hClosed).isOpen_compl⟩
  have hyW : y ∈ W' := by
    intro h
    obtain ⟨x, hx, hxy⟩ := h
    have hxf : x ∈ Set.range (f.fiberι y) := by
      rw [f.range_fiberι]
      exact hxy
    obtain ⟨x', rfl⟩ := hxf
    obtain ⟨i, hi⟩ := hCover x'
    exact hx (Opens.mem_iSup.mpr ⟨i, hi⟩)
  obtain ⟨s, hs, hys⟩ := (isAffineOpen_top Y).exists_basicOpen_le (V := W ⊓ W')
    ⟨y, ⟨hy, hyW⟩⟩ (by trivial)
  refine ⟨s, hys, hs.trans inf_le_left, le_antisymm (iSup_le (fun _ ↦ inf_le_right)) ?_, ?_⟩
  · intro x hx
    have hxW : f x ∈ W' := (hs.trans inf_le_right) hx
    have hxC : x ∈ (⨆ i, V i : X.Opens) := by
      by_contra h
      exact hxW ⟨x, h, rfl⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxC
    exact Opens.mem_iSup.mpr ⟨i, hi, hx⟩
  · intro i
    rw [← Scheme.basicOpen_appLE f (V i) ⊤ (by simp) s]
    exact (hAffine i).basicOpen _

end QtSelection.Geometry.Cohomology
