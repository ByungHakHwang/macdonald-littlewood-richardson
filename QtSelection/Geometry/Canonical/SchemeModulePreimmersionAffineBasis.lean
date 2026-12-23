import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Detecting scheme-module morphisms along a preimmersion
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

section PreimmersionBasis

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsPreimmersion f]

/-- Inverse images of affine opens form a basis on a preimmersion. -/
theorem preimmersion_isBasis_preimage_affineOpens :
    TopologicalSpace.Opens.IsBasis (Set.range (fun U : X.affineOpens ↦ f ⁻¹ᵁ U.val)) := by
  apply TopologicalSpace.Opens.isBasis_iff_nbhd.mpr
  intro W y hy
  obtain ⟨V, hV, hW⟩ := f.isEmbedding.isInducing.isOpen_iff.mp W.isOpen
  have hyV : f y ∈ V := by
    change y ∈ f ⁻¹' V
    rwa [hW]
  obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨V, hV⟩) hyV
  refine ⟨f ⁻¹ᵁ U, ⟨⟨U, hU⟩, rfl⟩, hyU, ?_⟩
  intro z hz
  have hzV : z ∈ f ⁻¹' V := hUV hz
  rwa [hW] at hzV

/-- A morphism on the localized scheme is determined by its section maps
on inverse images of affine opens of the original scheme. -/
theorem schemeModule_hom_ext_of_preimmersionAffineOpens {M N : Y.Modules} (a b : M ⟶ N)
    (h : ∀ (U : X.affineOpens) (x : Γ(M, f ⁻¹ᵁ U.val)),
      a.app (f ⁻¹ᵁ U.val) x = b.app (f ⁻¹ᵁ U.val) x) : a = b := by
  let F := SheafOfModules.toSheaf Y.ringCatSheaf
  apply F.map_injective
  apply ObjectProperty.hom_ext
  apply TopCat.Sheaf.hom_ext (F.obj M).obj (F.obj N) (preimmersion_isBasis_preimage_affineOpens f)
  intro U
  apply ConcreteCategory.hom_ext
  exact h U

end PreimmersionBasis

end QtSelection.Geometry.Canonical
