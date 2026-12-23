import QtSelection.Geometry.Canonical.ProjectiveChartPolynomial
import QtSelection.Geometry.Canonical.TopExteriorCoordinate
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Standard cotangent frames on projective charts

The relative cotangent basis consists of the differentials of the
standard coordinate ratios. The top exterior coordinate is normalized
by their wedge in the increasing order of the remaining indices.
-/

noncomputable section

open MvPolynomial HomogeneousLocalization
open AlgebraicGeometry Module KaehlerDifferential

namespace QtSelection.Geometry.Canonical.ProjectiveCech

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type*) [CommRing R] (n : ℕ) (i : Fin (n + 1))

local notation "B" => MvPolynomial {j : Fin (n + 1) // j ≠ i} R
local notation "A" => Away (homogeneousSubmodule (Fin (n + 1)) R)
  (X i : MvPolynomial (Fin (n + 1)) R)

private local instance chartCoordinateAlgebra : Algebra B A :=
  (projectiveChartPolynomialEquiv R n i).toRingHom.toAlgebra

private local instance chartCoordinateTower :
    @IsScalarTower R B A (Algebra.toSMul) (chartCoordinateAlgebra R n i).toSMul
      (ProjSpace.algebraAway R n i).toSMul :=
  @IsScalarTower.of_algebraMap_eq R B A _ _ _ _ _ _ fun r =>
    ((projectiveChartPolynomialEquiv R n i).commutes r).symm

private def chartCoordinateEquiv : B ≃ₐ[B] A :=
  { projectiveChartPolynomialEquiv R n i with
    commutes' := fun b => by
      change (projectiveChartPolynomialEquiv R n i) b = algebraMap B A b
      rfl }

private local instance chartCoordinateFormallyEtale : Algebra.FormallyEtale B A :=
  Algebra.FormallyEtale.of_equiv (chartCoordinateEquiv R n i)

/-- Coordinate-ratio differentials form a basis on the standard chart. -/
def projectiveChartCotangentBasis : Basis {j : Fin (n + 1) // j ≠ i} A Ω[A⁄R] :=
  ((mvPolynomialBasis R _).baseChange A).map
    (tensorKaehlerEquivOfFormallyEtale R B A)

@[simp] theorem projectiveChartCotangentBasis_apply (j : {j : Fin (n + 1) // j ≠ i}) :
    projectiveChartCotangentBasis R n i j = D R A (ProjSpace.ratio R n i j.1) := by
  dsimp only [projectiveChartCotangentBasis]
  rw [Basis.map_apply, Basis.baseChange_apply, mvPolynomialBasis_apply,
    ← tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearEquiv.apply_symm_apply]
  congr 1
  exact projectiveChartPolynomialEquiv_X R n i j

/-- The coefficient of the wedge of the ordered coordinate-ratio differentials. -/
def projectiveChartTopCotangentCoordinate : (⋀[A]^n Ω[A⁄R]) ≃ₗ[A] A :=
  topExteriorCoordinate ((projectiveChartCotangentBasis R n i).reindex (finSuccAboveEquiv i).symm)

@[simp] theorem projectiveChartTopCotangentCoordinate_wedge :
    projectiveChartTopCotangentCoordinate R n i
      (exteriorPower.ιMulti A n (fun j => D R A (ProjSpace.ratio R n i (i.succAbove j)))) =
        1 := by
  let b := (projectiveChartCotangentBasis R n i).reindex (finSuccAboveEquiv i).symm
  change topExteriorCoordinate b _ = 1
  have hb : (fun j => D R A (ProjSpace.ratio R n i (i.succAbove j))) = b := by
    funext j
    rw [Basis.reindex_apply, Equiv.symm_symm, finSuccAboveEquiv_apply,
      projectiveChartCotangentBasis_apply]
  rw [hb, topExteriorCoordinate_ιMulti, Basis.det_self]

end QtSelection.Geometry.Canonical.ProjectiveCech
