import QtSelection.Geometry.Canonical.SchemeModuleAffineSectionsStalkComparison
import Mathlib.Algebra.Category.ModuleCat.Descent

/-!
# Localizing affine sections of native cohomology sheaves
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CochainComplex HomologicalComplex QtSelection.Geometry.Cohomology

namespace QtSelection.Geometry.Canonical

universe u

variable {R : CommRingCat.{u}} (x : PrimeSpectrum R)
set_option quotPrecheck false in
local notation "StalkRing" => (Spec R).presheaf.stalk x
local notation "G" => moduleSpecΓFunctor (R := R)

private instance : (G).IsRightAdjoint := (tilde.adjunction (R := R)).isRightAdjoint
private instance specStalkFlat : Module.Flat R StalkRing := IsLocalization.flat StalkRing x.asIdeal.primeCompl
private instance : PreservesFiniteLimits (ModuleCat.extendScalars.{u,u,u} (algebraMap R StalkRing)) := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
  ((RingHom.flat_algebraMap_iff (R := R) (S := StalkRing)).mpr (specStalkFlat x))

end QtSelection.Geometry.Canonical
