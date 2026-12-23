import QtSelection.Geometry.Cohomology.DerivedExtension
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# The derived direct image comparison for the structure sheaf

Apply direct image to an injective resolution of the structure sheaf and
extend to integer cochain degrees. The comparison is induced by pullback
of regular functions and the augmentation of the resolution.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex

namespace QtSelection.Geometry.Cohomology

universe u z

variable {X Y : Scheme.{u}}

/-- The structure sheaf viewed as a sheaf of modules over itself. -/
abbrev structureModule (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- The direct-image cochain complex associated with a resolution of the
structure sheaf. -/
def structureDirectImageComplex (f : Y ⟶ X)
    (I : InjectiveResolution (structureModule Y)) : CochainComplex X.Modules ℤ :=
  (((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    I.cocomplex).extend ComplexShape.embeddingUpNat

/-- The canonical comparison on complexes for a chosen injective resolution. -/
def structureDirectImageComparisonComplex (f : Y ⟶ X)
    (I : InjectiveResolution (structureModule Y)) :
    (single X.Modules (ComplexShape.up ℤ) 0).obj (structureModule X) ⟶
      structureDirectImageComplex f I :=
  (extendSingleIso ComplexShape.embeddingUpNat (structureModule X) 0 0 rfl).inv ≫
    (ComplexShape.embeddingUpNat.extendFunctor X.Modules).map
      ((CochainComplex.single₀ X.Modules).map
        (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
        ((singleMapHomologicalComplex (Scheme.Modules.pushforward f)
          (ComplexShape.up ℕ) 0).inv.app (structureModule Y)) ≫
        ((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι)

variable [HasDerivedCategory.{z} X.Modules]

/-- The structure sheaf regarded as an object of the derived category. -/
abbrev derivedStructureModule (X : Scheme.{u}) [HasDerivedCategory.{z} X.Modules] :
    DerivedCategory X.Modules :=
  DerivedCategory.Q.obj ((single X.Modules (ComplexShape.up ℤ) 0).obj (structureModule X))

/-- The chosen injective-resolution model for the derived direct image of
the structure sheaf. -/
def structureDirectImage (f : Y ⟶ X) (I : InjectiveResolution (structureModule Y)) :
    DerivedCategory X.Modules := DerivedCategory.Q.obj (structureDirectImageComplex f I)

/-- The canonical map from the structure sheaf to its derived direct image
from the source. -/
def structureDirectImageComparison (f : Y ⟶ X) (I : InjectiveResolution (structureModule Y)) :
    derivedStructureModule X ⟶ structureDirectImage f I :=
  DerivedCategory.Q.map (structureDirectImageComparisonComplex f I)

/-- In nonnegative degrees the cohomology of the model computes the
corresponding higher direct image. -/
def structureDirectImageHomologyIso (f : Y ⟶ X)
    (I : InjectiveResolution (structureModule Y)) (i : ℕ) :
    (DerivedCategory.homologyFunctor X.Modules i).obj (structureDirectImage f I) ≅
      ((Scheme.Modules.pushforward f).rightDerived i).obj (structureModule Y) :=
  (DerivedCategory.homologyFunctorFactors X.Modules i).app _ ≪≫
    extendHomologyIso _ ComplexShape.embeddingUpNat (j := i) rfl ≪≫
    (I.isoRightDerivedObj (Scheme.Modules.pushforward f) i).symm

/-- Negative cohomology of this model vanishes. -/
theorem isZero_structureDirectImageHomology_of_neg (f : Y ⟶ X)
    (I : InjectiveResolution (structureModule Y)) (i : ℤ) (hi : i < 0) :
    IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj (structureDirectImage f I)) := by
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctorFactors X.Modules i).app _)
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    (isZero_extend_X _ ComplexShape.embeddingUpNat i (by intro j; change (j : ℤ) ≠ i; omega))

end QtSelection.Geometry.Cohomology
