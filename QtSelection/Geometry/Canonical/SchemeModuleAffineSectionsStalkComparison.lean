import QtSelection.Geometry.Canonical.SchemeModuleAffineSectionsStalkComplex
import QtSelection.Geometry.Cohomology.ShortComplexMappedHomology

/-!
# Naturality of the affine section-to-stalk maps
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CochainComplex HomologicalComplex QtSelection.Geometry.Cohomology
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

variable {R : CommRingCat.{u}} (x : PrimeSpectrum R)
set_option quotPrecheck false in
local notation "StalkRing" => (Spec R).presheaf.stalk x
local notation "F" => schemeModuleStalkFunctor (Spec R) x
local notation "E" => ModuleCat.extendScalars (algebraMap R StalkRing)

@[reassoc]
private theorem tildeNativeStalkEquiv_naturality {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    (E).map f ≫ (tildeNativeStalkEquiv N x).toModuleIso.hom =
      (tildeNativeStalkEquiv M x).toModuleIso.hom ≫ (F).map (tilde.map f) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.AlgebraTensorModule.ext (R := R) (A := StalkRing)
    (M := StalkRing) (N := M) (P := schemeModuleStalk (tilde N) x)
  intro r m
  exact (tildeNativeStalkMap_tmul M x f r m).symm

end QtSelection.Geometry.Canonical
