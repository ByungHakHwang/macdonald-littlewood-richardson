import QtSelection.Geometry.Cohomology.CechCoverComparison
import QtSelection.Geometry.Cohomology.IncreasingCechCoefficientChange
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.CategoryTheory.CechComplex

namespace QtSelection.Geometry.Cohomology.CechSupport

universe u

private abbrev integerModuleEquivalence : ModuleCat.{u} (ULift.{u} ℤ) ≌ AddCommGrpCat.{u} :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).symm).trans
    (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence

variable {ι X : Type u} [Finite ι] [LinearOrder ι] [TopologicalSpace X]
variable (U : ι → Opens X) (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u})

/-- The ordinary and increasing Čech complexes of a finite open family are homotopy equivalent
for presheaves of abelian groups. -/
def addCommCoverHomotopyEquiv :
    HomotopyEquiv ((cechComplexFunctor U).obj P) (IncreasingCech.complex U P) := by
  let E := integerModuleEquivalence.{u}
  letI : E.functor.Additive := by
    change ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).symm).functor ⋙
        forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).Additive
    infer_instance
  let Q := P ⋙ E.inverse
  let α : Q ⋙ E.functor ≅ P :=
    Functor.associator P E.inverse E.functor ≪≫ Functor.isoWhiskerLeft P E.counitIso ≪≫ P.rightUnitor
  let e₁ := mapFiniteCechComplexIso U Q E.functor ≪≫ (cechComplexFunctor U).mapIso α
  let e₂ := IncreasingCech.mapFiniteIncreasingCechComplexIso U Q E.functor ≪≫
    (IncreasingCech.complexFunctor U).mapIso α
  exact (HomotopyEquiv.ofIso e₁.symm).trans
    ((E.functor.mapHomotopyEquiv (coverHomotopyEquiv U Q)).trans (HomotopyEquiv.ofIso e₂))

/-- Increasing tuples compute the Čech cohomology of a finite open family with abelian-group
coefficients. -/
def addCommCoverCohomologyIso (n : ℕ) :
    ((cechComplexFunctor U).obj P).homology n ≅ (IncreasingCech.complex U P).homology n :=
  (addCommCoverHomotopyEquiv U P).toHomologyIso n

/-- Forgetting the scalar action on increasing Čech cohomology agrees with first
forgetting the scalar action on the section presheaf. -/
def moduleToAddCommIncreasingCechHomologyIso {R : Type u} [CommRing R]
    (Q : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) (n : ℕ) :
    (IncreasingCech.complex U (Q ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).homology n ≅
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj ((IncreasingCech.complex U Q).homology n) :=
  IncreasingCech.mapFiniteIncreasingCechHomologyIso U Q _ n

end QtSelection.Geometry.Cohomology.CechSupport
