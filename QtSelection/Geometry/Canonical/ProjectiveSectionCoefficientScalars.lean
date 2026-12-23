import QtSelection.Geometry.Canonical.ProjectiveChartSectionAlgebra
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistMultiplicationLaws

/-!
# Base constants in projective local polynomial ratios
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory HomogeneousLocalization Opposite

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u


attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "I" => Fin (n + 1)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "P" => projectiveSpace R n
local notation "U" => standardOpen R n
local notation "π₀" => projectiveSpaceToSpec R n

/-- A coefficient ring element viewed as a homogeneous polynomial of degree zero. -/
def projectiveHomogeneousConstant (r : R) : 𝒜 0 :=
  ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C I r⟩

/-- On each actual coordinate chart the ratio formed from a polynomial
constant is the section induced by the affine base map. -/
theorem homogeneousRatioSection_constant (r : R) (i : I) :
    homogeneousRatioSection R n 0 (projectiveHomogeneousConstant R n r) i =
      ((π₀).constToPresheaf.app (op (U i))).hom r := by
  have h := congrArg (fun f : CommRingCat.of R ⟶ Γ(P, U i) ↦ f r)
    (projectiveChart_affineBaseSections R n i)
  have hb : ((π₀).constToPresheaf.app (op (U i))).hom r =
      (Proj.awayToSection 𝒜 (MvPolynomial.X i)).hom
        (algebraMap R (Away 𝒜 (MvPolynomial.X i)) r) := h
  rw [hb, homogeneousRatioSection]
  apply congrArg (Proj.awayToSection 𝒜 (MvPolynomial.X i)).hom
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, ProjSpace.val_algebraMap]
  change Localization.mk (MvPolynomial.C r : MvPolynomial I R)
    ⟨MvPolynomial.X i ^ (0 : ℕ), _⟩ = algebraMap (MvPolynomial I R) _ (MvPolynomial.C r)
  rw [← Localization.mk_one_eq_algebraMap]
  congr 1

end QtSelection.Geometry.Canonical.ProjectiveSpace
