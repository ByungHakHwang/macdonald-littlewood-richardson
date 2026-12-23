import QtSelection.Geometry.Canonical.SchemeModuleReflectedInternalHom
import QtSelection.Geometry.Canonical.SchemeModuleDualHomRestriction
import QtSelection.Geometry.Cohomology.OpenRestrictionInjective

/-!
# Restriction of reflected internal-Hom complexes

The internal-Hom comparison for an open immersion yields the comparison
of the reflected complexes and of their cohomology sheaves.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex
open QtSelection.Geometry.Cohomology

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "F" => Scheme.Modules.restrictFunctor j
local notation "Krestrict" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" => schemeModuleReflectedInternalHom
set_option hygiene true

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

/-- The canonical internal-Hom complex commutes with open restriction. -/
def schemeModuleReflectedInternalHomRestrictIso
    (K : CochainComplex X.Modules ℤ) (N : X.Modules) :
    (Krestrict).obj (D K N) ≅ D ((Krestrict).obj K) (N.restrict j) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i => schemeModuleInternalHomRestrictIso j (K.X (-i)) N) ?_
  intro i k hik
  have hk : i + 1 = k := hik
  subst k
  change (schemeModuleInternalHomRestrictIso j (K.X (-i)) N).hom ≫
      (D ((Krestrict).obj K) (N.restrict j)).d i (i + 1) =
    (F).map ((D K N).d i (i + 1)) ≫
      (schemeModuleInternalHomRestrictIso j (K.X (-(i + 1))) N).hom
  rw [schemeModuleReflectedInternalHom_d, schemeModuleReflectedInternalHom_d]
  exact (schemeModuleInternalHomRestrictMap_precomp j (K.X (-i)) N
    (K.d (-(i + 1)) (-i))).symm

/-- Open restriction commutes with cohomology of the actual canonical internal-Hom complex. -/
def schemeModuleReflectedInternalHomRestrictHomologyIso
    (K : CochainComplex X.Modules ℤ) (N : X.Modules) (i : ℤ) :
    ((D K N).homology i).restrict j ≅ (D ((Krestrict).obj K) (N.restrict j)).homology i :=
  (((D K N).sc i).mapHomologyIso (F)).symm ≪≫
    homologyMapIso (schemeModuleReflectedInternalHomRestrictIso j K N) i

/-- The open restriction comparison intertwines precomposition by a sheaf cochain map. -/
@[reassoc]
theorem schemeModuleReflectedInternalHomRestrictIso_naturality
    {K L : CochainComplex X.Modules ℤ} (g : K ⟶ L) (N : X.Modules) :
    (Krestrict).map (schemeModuleReflectedInternalHomMap g N) ≫
        (schemeModuleReflectedInternalHomRestrictIso j K N).hom =
      (schemeModuleReflectedInternalHomRestrictIso j L N).hom ≫
        schemeModuleReflectedInternalHomMap ((Krestrict).map g) (N.restrict j) := by
  apply HomologicalComplex.hom_ext
  intro i
  exact schemeModuleInternalHomRestrictMap_precomp j (L.X (-i)) N (g.f (-i))

end QtSelection.Geometry.Canonical
