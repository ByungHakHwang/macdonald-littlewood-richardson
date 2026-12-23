module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import QtSelection.Upstream.Stacks.Cohomology.LocalVanishing

/-!
# Higher direct image vanishing from local section cohomology

Cofinal vanishing on neighborhoods in the base is enough. The proof tests
surjectivity into the cycles sheaf locally, using the sections of the same
injective resolution over the inverse image of each neighborhood.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace QtSelection.Geometry.Cohomology

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Cofinal pointwise section exactness implies exactness of the short
complex of sheaves. -/
theorem sheaf_exact_of_sections_cofinal {Y : Type u} [TopologicalSpace Y]
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}))
    (h : ∀ (U : Opens Y) (y : Y), y ∈ U →
      ∃ (V : Opens Y), V ≤ U ∧ y ∈ V ∧
        (S.map ((sheafSections (Opens.grothendieckTopology Y) AddCommGrpCat).obj (op V))).Exact) :
    S.Exact := by
  refine S.exact_iff_epi_toCycles.2 ?_
  apply (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat S.toCycles).mp
  change CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) S.toCycles.hom
  apply (TopCat.Presheaf.isLocallySurjective_iff (X := TopCat.of Y) S.toCycles.hom).mpr
  intro U z y hy
  obtain ⟨V, hVU, hyV, hV⟩ := h U y hy
  refine ⟨V, hVU, ?_, hyV⟩
  let E := (sheafSections (Opens.grothendieckTopology Y) AddCommGrpCat).obj (op V)
  let z' : E.obj S.cycles := S.cycles.obj.map (homOfLE hVU).op z
  have hz : (E.map S.g) ((E.map S.iCycles) z') = 0 := by
    rw [← ConcreteCategory.comp_apply, ← E.map_comp, S.iCycles_g, E.map_zero]
    rfl
  obtain ⟨s, hs⟩ := (S.map E).ab_exact_iff.mp hV ((E.map S.iCycles) z') hz
  refine ⟨s, ?_⟩
  change (E.map S.toCycles) s = z'
  have hE : PreservesFiniteLimits E := by
    change PreservesFiniteLimits
      (sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat ⋙
        (evaluation _ _).obj (op V))
    infer_instance
  have hmono : Function.Injective (E.map S.iCycles) :=
    (AddCommGrpCat.mono_iff_injective _).mp (by infer_instance)
  apply hmono
  rw [← ConcreteCategory.comp_apply, ← E.map_comp, S.toCycles_i]
  exact hs

set_option backward.isDefEq.respectTransparency false in
/-- If all points have cofinally many open neighborhoods with vanishing section
cohomology on their inverse images, the corresponding higher direct image is zero. -/
theorem isZero_rightDerivedPushforward_of_localSectionVanishing {X Y : Scheme.{u}}
    (f : X ⟶ Y) (F : X.Modules) (n : ℕ)
    (h : ∀ (U : Y.Opens) (y : Y), y ∈ U →
      ∃ (V : Y.Opens), V ≤ U ∧ y ∈ V ∧ IsZero (Hgroup X.ringCatSheaf (f ⁻¹ᵁ V) n F)) :
    IsZero (((Scheme.Modules.pushforward f).rightDerived n).obj F) := by
  let I := InjectiveResolution.of F
  let P := Scheme.Modules.pushforward f
  let D := (P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj P n)
  change IsZero (D.homology n)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff]
  let S : ShortComplex (SheafOfModules.{u} Y.ringCatSheaf) := D.sc n
  change S.Exact
  apply (S.exact_map_iff_of_faithful (SheafOfModules.toSheaf Y.ringCatSheaf)).mp
  apply sheaf_exact_of_sections_cofinal
  intro U y hy
  obtain ⟨V, hVU, hyV, hV⟩ := h U y hy
  refine ⟨V, hVU, hyV, ?_⟩
  let G := secF X.ringCatSheaf (f ⁻¹ᵁ V)
  let : G.Additive := secFAdditive X.ringCatSheaf (f ⁻¹ᵁ V)
  let C := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  have e := I.isoRightDerivedObj G n
  have hC : IsZero (C.homology n) := hV.of_iso e.symm
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff] at hC
  exact hC

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing of section cohomology over all affine opens of the base suffices. -/
theorem isZero_rightDerivedPushforward_of_affineSectionVanishing {X Y : Scheme.{u}}
    (f : X ⟶ Y) (F : X.Modules) (n : ℕ)
    (h : ∀ (U : Y.Opens), IsAffineOpen U → IsZero (Hgroup X.ringCatSheaf (f ⁻¹ᵁ U) n F)) :
    IsZero (((Scheme.Modules.pushforward f).rightDerived n).obj F) := by
  apply isZero_rightDerivedPushforward_of_localSectionVanishing f F n
  intro U y hy
  obtain ⟨V, ⟨W, hW, rfl⟩, hyW, hWU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hy U.isOpen
  exact ⟨W, hWU, hyW, h W hW⟩

end QtSelection.Geometry.Cohomology
