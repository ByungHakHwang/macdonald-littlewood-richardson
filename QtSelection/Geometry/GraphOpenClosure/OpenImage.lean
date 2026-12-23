import QtSelection.Geometry.GraphOpenClosure
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# The original graph as a dense open of its closure

The morphism to the schematic image identifies the graph with the
open restriction above its original domain.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace QtSelection.Geometry

universe u

section Graph

variable {U X Y S : Scheme.{u}} (i : U ⟶ X) (s : X ⟶ S) (t : Y ⟶ S)
variable (g : U ⟶ Y) (h : i ≫ s = g ≫ t)
variable [Y.IsSeparated] [IsOpenImmersion i] [QuasiCompact (openGraph i s t g h)]

/-- An open graph is an open subscheme of its schematic closure. -/
theorem openGraph_toImage_isOpenImmersion : IsOpenImmersion (openGraph i s t g h).toImage := by
  let k : U ⟶ pullback (i ≫ s) t := pullback.lift (𝟙 U) g (by simpa using h)
  have hk : k ≫ graphDomainMap i s t = openGraph i s t g h :=
    graphOnDomain_comp_graphDomainMap i s t g h
  let : IsClosedImmersion k := relativeGraph_isClosedImmersion (i ≫ s) t g h
  let : IsImmersion (openGraph i s t g h) := by
    rw [← hk]
    infer_instance
  infer_instance

end Graph

/-- The preimage of the dense image-factor range in any open chart is dense. -/
theorem dense_preimage_range_toImage_of_isOpenImmersion {U X V : Scheme.{u}}
    (f : U ⟶ X) [QuasiCompact f] (a : V ⟶ f.image) [IsOpenImmersion a] :
    Dense (a ⁻¹' Set.range f.toImage) := by
  apply dense_iff_inter_open.mpr
  intro W hW hne
  have hV : Dense (Set.range f.toImage) := f.toImage.denseRange
  obtain ⟨y, hy, hyW⟩ := hV.exists_mem_open
    (a.isOpenEmbedding.isOpenMap W hW) (hne.image a)
  obtain ⟨x, hxW, rfl⟩ := hyW
  exact ⟨x, hxW, hy⟩

end QtSelection.Geometry
