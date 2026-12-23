import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistInternalHom
import QtSelection.Geometry.Canonical.ProjectiveTwistSheafMatrices
import QtSelection.Geometry.Canonical.SchemeModuleInternalHomBiproduct

/-!
# Internal Hom of complementary projective twist families
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.Limits

universe u i

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

variable (R : Type u) [CommRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

local notation "K" => (m + 1 + 1)
local notation "Neg" => negativeTwistingSheaf R (m + 1)
local notation "Pos" => positiveTwistingSheaf R (m + 1)
local notation "ω" => relativeExteriorCotangentSheaf R (projectiveSpaceToSpec R (m + 1)) (m + 1)

/-- The complementary positive twist isomorphism for a prescribed degree. -/
def projectiveTwistComplementInternalHomIso {a c : ℕ} (ha : a = K + c) :
    Pos c ≅ schemeModuleInternalHom (Neg a) ω := by
  subst a
  exact projectiveTwistInternalHomIso R m c

variable {I : Type i} [Fintype I]

/-- The internal Hom into the canonical line of a finite negative-twist biproduct. -/
def projectiveTwistSheafComplementInternalHomIso (a c : I → ℕ) (ha : ∀ i, a i = K + c i) :
    finiteSheafBiproduct (Pos ∘ c) ≅ schemeModuleInternalHom (projectiveTwistSheafBiproduct R m a) ω :=
  (biproduct.mapIso fun i => projectiveTwistComplementInternalHomIso R m (ha i)) ≪≫
    (schemeModuleInternalHomBiproductIso ω (Neg ∘ a)).symm

end QtSelection.Geometry.Canonical.ProjectiveSpace
