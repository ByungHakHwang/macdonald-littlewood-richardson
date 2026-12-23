import QtSelection.Geometry.Cohomology.DerivedComposition
import QtSelection.Geometry.Cohomology.DerivedLowerBound
import QtSelection.Geometry.Cohomology.OpenDirectImage
import QtSelection.Geometry.Cohomology.StructureDirectImagePlus

/-!
# Structure-sheaf support triangles for open immersions

The homotopy fibre of the structure-sheaf restriction is a support object
in the bounded-below derived category. Its triangle can be pushed forward
along a scheme morphism and the composition along the open immersion is
the derived direct image of the composite.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace QtSelection.Geometry.Cohomology

universe u z

variable {W X Y : Scheme.{u}} [HasDerivedCategory.{z} W.Modules]
  [HasDerivedCategory.{z} X.Modules] [HasDerivedCategory.{z} Y.Modules]

/-- The structure sheaf in degree zero, in the bounded-below derived category. -/
abbrev derivedStructureModulePlus (X : Scheme.{u}) [HasDerivedCategory.{z} X.Modules] :=
  (DerivedCategory.Plus.singleFunctor X.Modules 0).obj (structureModule X)

/-- The derived direct image of the source structure sheaf. -/
abbrev structurePushforwardPlus (f : Y ⟶ X) :=
  (Scheme.Modules.pushforward f).rightDerivedFunctorPlus.obj (derivedStructureModulePlus Y)

/-- The canonical map to the derived direct image in the bounded-below
derived category. -/
def structurePushforwardComparisonPlus (f : Y ⟶ X) :
    derivedStructureModulePlus X ⟶ structurePushforwardPlus f :=
  let I := injectiveResolution (structureModule Y)
  DerivedCategory.Plus.ι.preimage
    (structureDirectImageComparison f I ≫ (structureDirectImagePlusIso f I).inv)

end QtSelection.Geometry.Cohomology
