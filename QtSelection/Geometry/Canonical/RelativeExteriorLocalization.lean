import QtSelection.Geometry.Canonical.LocalizationAffineOpenSections
import QtSelection.Geometry.Canonical.RelativeExteriorCotangentPullback
import QtSelection.Geometry.Canonical.SchemeModulePullbackOfBasis

/-!
# Exterior cotangent sheaves under coefficient localization
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

variable {K A : Type u} [CommRing K] [CommRing A] {X : Scheme.{u}}
  (π : X ⟶ Spec (CommRingCat.of A)) (M : Submonoid A)
  (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ)

local notation "g" => Spec.algebraMap A (Localization M)
local notation "Y" => pullback g π
local notation "j" => pullback.snd g π
local notation "P" => relativeExteriorCotangentPresheaf K f n
local notation "Q" => relativeExteriorCotangentPresheaf K ((j) ≫ f) n
local notation "η" => relativeExteriorCotangentPresheafToPushforward K (j) f n

/-- The canonical pullback map for absolute exterior cotangents along a
coefficient localization is an isomorphism. -/
theorem relativeExteriorCotangentPullbackMap_isIso_of_localization :
    IsIso (relativeExteriorCotangentPullbackMap K (j) f n) := by
  let ι := {U : X.Opens // IsAffineOpen U}
  let B : ι → X.Opens := Subtype.val
  have hBX : Opens.IsBasis (Set.range B) := by
    rw [show Set.range B = X.affineOpens from Subtype.range_coe]
    exact X.isBasis_affineOpens
  have hBY : Opens.IsBasis (Set.range (fun i ↦ (j) ⁻¹ᵁ B i)) := by
    convert hBX.of_isInducing (pullbackLocalization_isInducing π M) using 1
    ext V
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨B i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨U, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  change IsIso (schemeModulePullbackSheafificationComparison (j) P Q η)
  apply schemeModulePullbackSheafificationComparison_isIso (j) P Q η B hBX hBY
  intro i N
  let U := B i
  let V := (j) ⁻¹ᵁ U
  let R := Γ(X, U)
  let T := Γ(Y, V)
  let gU := (j).app U
  let D := (Q).obj (op V)
  let _ : Algebra R T := gU.hom.toAlgebra
  let _ : Module R D := Module.compHom D gU.hom
  let _ : IsScalarTower R T D := IsScalarTower.of_compHom R T D
  let M' := M.map ((affineBaseSections A π).app (op U)).hom
  let _ : IsLocalization M' T := pullbackLocalization_app_isLocalization π M U i.property
  let φ := (η).app (op U)
  let u : (P).obj (op U) →ₗ[R] D := φ.hom
  let _ : IsLocalizedModule M' u :=
    relativeExteriorCotangentPresheafToPushforward_app_isLocalizedModule K (j) f n U M' inferInstance
  exact moduleCat_precomp_restrictScalars_bijective_of_isBaseChange gU φ N (IsLocalizedModule.isBaseChange M' T u)

/-- The absolute exterior cotangent sheaf on a coefficient localization
is the actual pullback of the original exterior cotangent sheaf. -/
def relativeExteriorCotangentPullbackLocalizationIso :
    (Scheme.Modules.pullback (j)).obj (relativeExteriorCotangentSheaf K f n) ≅
      relativeExteriorCotangentSheaf K ((j) ≫ f) n :=
  let _ : IsIso (relativeExteriorCotangentPullbackMap K (j) f n) :=
    relativeExteriorCotangentPullbackMap_isIso_of_localization π M f n
  asIso (relativeExteriorCotangentPullbackMap K (j) f n)

end QtSelection.Geometry.Canonical
