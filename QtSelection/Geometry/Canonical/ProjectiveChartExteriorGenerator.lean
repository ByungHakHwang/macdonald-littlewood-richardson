import QtSelection.Geometry.Canonical.ProjectiveChartCotangent
import QtSelection.Geometry.Canonical.ProjectiveChartSectionAlgebra
import QtSelection.Geometry.Canonical.ProjectiveExteriorSections
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Volume generators of the actual relative exterior section modules

The normalized form on each standard projective chart generates the
top exterior power of its section-ring differentials.
-/

noncomputable section

open MvPolynomial HomogeneousLocalization
open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite
open Scheme.Modules.GlueOfCocycle Module KaehlerDifferential

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] projectiveSectionAlgebra

variable (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1))

local notation "𝒜" => homogeneousSubmodule (Fin (n + 1)) R
local notation "P" => projectiveSpace R n
local notation "V" => standardOpen R n
local notation "A" => Away 𝒜 (X i)
set_option quotPrecheck false in
local notation "C" => Γ(P, V i)

private local instance chartSectionCoordinateAlgebra : Algebra A C :=
  (projectiveChartSectionAlgebraEquiv R n i).toRingHom.toAlgebra

private local instance chartSectionCoordinateTower :
    @IsScalarTower R A C (ProjSpace.algebraAway R n i).toSMul
      (chartSectionCoordinateAlgebra R n i).toSMul (projectiveSectionAlgebra R n (V i)).toSMul :=
  @IsScalarTower.of_algebraMap_eq R A C _ _ _ _ _ _ fun r =>
    ((projectiveChartSectionAlgebraEquiv R n i).commutes r).symm

private def chartSectionCoordinateEquiv : A ≃ₐ[A] C :=
  { projectiveChartSectionAlgebraEquiv R n i with
    commutes' := fun _ => rfl }

private local instance chartSectionCoordinateEtale : Algebra.FormallyEtale A C :=
  Algebra.FormallyEtale.of_equiv (chartSectionCoordinateEquiv R n i)

/-- The differentials of the native ratio sections are a basis for the
relative cotangent module of the actual chart section ring. -/
def projectiveChartSectionCotangentBasis : Basis {j : Fin (n + 1) // j ≠ i} C Ω[C⁄R] :=
  ((ProjectiveCech.projectiveChartCotangentBasis R n i).baseChange C).map
    (tensorKaehlerEquivOfFormallyEtale R A C)

@[simp] theorem projectiveChartSectionCotangentBasis_apply (j : {j : Fin (n + 1) // j ≠ i}) :
    projectiveChartSectionCotangentBasis R n i j = D R C (coordinateRatioSection R n i j.1) := by
  dsimp only [projectiveChartSectionCotangentBasis]
  rw [Basis.map_apply, Basis.baseChange_apply, ProjectiveCech.projectiveChartCotangentBasis_apply,
    ← tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearEquiv.apply_symm_apply]
  congr 1

variable {n}

/-- The chart basis in the order of the oriented coordinate frame. -/
theorem projectiveChartSectionCotangentBasis_reindex_apply (j : Fin (n + 1 + 1)) (k : Fin (n + 1)) :
    (projectiveChartSectionCotangentBasis R (n + 1) j).reindex (projectiveChartFrame j).symm k =
      D R _ (rO (le_refl (standardOpen R (n + 1) j))
        (coordinateRatioSection R (n + 1) j (projectiveChartFrame j k).val)) :=
  (Basis.reindex_apply _ _ _).trans <|
    (projectiveChartSectionCotangentBasis_apply R (n + 1) j _).trans
      (congrArg (D R _) (rO_refl _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The exterior volume generates the actual section module on its
standard chart. -/
theorem projectiveExteriorForm_bijective_smul (j : Fin (n + 1 + 1)) :
    Function.Bijective (fun r : Γ(projectiveSpace R (n + 1),
        standardOpen R (n + 1) j) => r • projectiveExteriorForm R n j le_rfl) :=
  relativeVolumeForm_bijective_smul R (projectiveSpaceToSpec R (n + 1)) _
    (funext (projectiveChartSectionCotangentBasis_reindex_apply R j))
    (Equiv.Perm.sign (Equiv.swap 0 j))

end QtSelection.Geometry.Canonical.ProjectiveSpace
