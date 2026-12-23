import QtSelection.Geometry.Canonical.ProjectiveOrderedCechHomology
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Cohomology.CechCoverComparison
import QtSelection.Geometry.Cohomology.FiniteCechFunctor

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.CategoryTheory.CechComplex
open AlgebraicGeometry.ProjSpace
open QtSelection.Geometry.Cohomology.IncreasingCech
open QtSelection.Geometry.Cohomology.CechSupport

namespace QtSelection.Geometry.Cohomology.IncreasingCech

universe u

/-- Forgetting the structural base action recovers the sheaf's original additive presheaf. -/
def nativeSectionForgetIso {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (M : X.Modules) :
    sectionFunctor (Scheme.Modules.toOModulePresheaf f M) ⋙
      forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ≅ M.presheaf :=
  NatIso.ofComponents (fun U ↦ Iso.refl (M.presheaf.obj U)) fun {U V} g ↦ by
    simp only [Iso.refl_hom]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change M.presheaf.map (homOfLE (leOfHom g.unop)).op x = M.presheaf.map g x
    rfl

end QtSelection.Geometry.Cohomology.IncreasingCech

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

variable (R : Type u) [CommRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Cover" => stdCoverPullback (𝟙 (projectiveSpace R (m + 1)))

end QtSelection.Geometry.Canonical.ProjectiveSpace
