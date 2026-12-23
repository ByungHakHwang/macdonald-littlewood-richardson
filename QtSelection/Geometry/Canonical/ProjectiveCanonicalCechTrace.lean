import QtSelection.Geometry.Canonical.ProjectiveCanonicalLine
import QtSelection.Geometry.Canonical.ProjectiveOrderedCechHomology
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# The projective Čech trace on top relative differentials

The geometric canonical line has a trace on standard-cover Čech
homology. The canonical line isomorphism transports the normalized
Laurent coefficient trace to its actual top exterior differentials.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace
open CategoryTheory CategoryTheory.Limits Opposite
open QtSelection.Geometry.Cohomology.IncreasingCech
open Scheme.Modules

namespace QtSelection.Geometry.Cohomology.IncreasingCech

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

/-- Scheme module sections viewed as a presheaf of modules over the affine base. -/
def schemeModuleSectionFunctor : X.Modules ⥤ (X.Opensᵒᵖ ⥤ ModuleCat R) where
  obj M := sectionFunctor (toOModulePresheaf f M)
  map φ :=
    { app := fun U => ModuleCat.ofHom ((toOModulePresheafHom f φ).app U.unop)
      naturality U V g := by
        apply ModuleCat.hom_ext
        exact (toOModulePresheafHom f φ).naturality (leOfHom g.unop) }
  map_id M := by
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (Scheme.Modules.Hom.app (𝟙 M) U.unop) x = x
    rw [Scheme.Modules.Hom.id_app]
    rfl
  map_comp φ ψ := by
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (Scheme.Modules.Hom.app (φ ≫ ψ) U.unop) x =
      (Scheme.Modules.Hom.app φ U.unop ≫ Scheme.Modules.Hom.app ψ U.unop) x
    rw [Scheme.Modules.Hom.comp_app]

end QtSelection.Geometry.Cohomology.IncreasingCech

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "P" => projectiveSpace R (n + 1)
local notation "f" => (𝟙 P) ≫ projectiveSpaceToSpec R (n + 1)

end QtSelection.Geometry.Canonical.ProjectiveSpace
