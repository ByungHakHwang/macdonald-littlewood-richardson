import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedPoint

/-!
# The distinguished module line is the actual residual kernel
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix MonomialChart
open QuadraticChart (Plane)

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
variable {e : Option ι → ℕ × ℕ} (P : AdaptedNestedPoint R e)

local notation "Mat" => Matrix (Option ι) (Option ι) R
local notation "V" => Option ι → R
local notation "Qb" => (Plane (R := R) ⧸ P.largerPoint.toOperators.ideal)
local notation "Qs" => (Plane (R := R) ⧸ P.smallerPoint.toOperators.ideal)

/-- The residual quotient map between the two actual coordinate algebras. -/
abbrev adaptedResidualQuotient : Qb →ₐ[R] Qs :=
  Ideal.Quotient.factorₐ R P.ideal_contained

/-- The residual line as the kernel of the actual quotient map. -/
abbrev AdaptedResidualLine :=
  LinearMap.ker (adaptedResidualQuotient P).toLinearMap

private def unitMatrixEquiv (U : Matˣ) : V ≃ₗ[R] V :=
  LinearEquiv.ofLinearMap ((U : Mat).mulVecLin) ((↑U⁻¹ : Mat).mulVecLin)
    (LinearMap.ext fun x ↦ by
      change (U : Mat) *ᵥ ((↑U⁻¹ : Mat) *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec])
    (LinearMap.ext fun x ↦ by
      change (↑U⁻¹ : Mat) *ᵥ ((U : Mat) *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec])

/-- The larger quotient in its adapted coordinate basis. -/
def adaptedLargeCoordinateEquiv : Qb ≃ₗ[R] V :=
  P.largerPoint.toOperators.quotientEquiv.trans
    (unitMatrixEquiv (shearFrame P.lastCoordinate)⁻¹)

theorem quotientVector_adaptedLargeCoordinateEquiv (z : Qb) :
    quotientVector (adaptedLargeCoordinateEquiv P z) =
      P.smallerPoint.toOperators.quotientEquiv (adaptedResidualQuotient P z) := by
  change P.canonicalProjection (P.largerPoint.toOperators.quotientEquiv z) = _
  rw [← coordinateProjection_eq_of_intertwining _ _ _ P.canonicalProjection_vector
    P.canonicalProjection_operators P.ideal_contained]
  change P.smallerPoint.toOperators.quotientEquiv (adaptedResidualQuotient P
    (P.largerPoint.toOperators.quotientEquiv.symm (P.largerPoint.toOperators.quotientEquiv z))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Taking the distinguished coordinate identifies the actual residual line
with the coordinate line of the adapted frame. -/
def adaptedResidualLineEquivScalar : AdaptedResidualLine P ≃ₗ[R] R where
  toFun z := adaptedLargeCoordinateEquiv P z.val none
  invFun r := ⟨(adaptedLargeCoordinateEquiv P).symm (Pi.single none r), by
    apply LinearMap.mem_ker.mpr
    apply P.smallerPoint.toOperators.quotientEquiv.injective
    change P.smallerPoint.toOperators.quotientEquiv (adaptedResidualQuotient P
      ((adaptedLargeCoordinateEquiv P).symm (Pi.single none r))) =
        P.smallerPoint.toOperators.quotientEquiv 0
    rw [map_zero, ← quotientVector_adaptedLargeCoordinateEquiv,
      LinearEquiv.apply_symm_apply]
    funext i
    simp⟩
  left_inv z := by
    apply Subtype.ext
    apply (adaptedLargeCoordinateEquiv P).injective
    change adaptedLargeCoordinateEquiv P
      ((adaptedLargeCoordinateEquiv P).symm
        (Pi.single none (adaptedLargeCoordinateEquiv P z.val none))) = _
    rw [LinearEquiv.apply_symm_apply]
    funext i
    cases i with
    | none => exact Pi.single_eq_same _ _
    | some i =>
      have hz : quotientVector (adaptedLargeCoordinateEquiv P z.val) = 0 := by
        rw [quotientVector_adaptedLargeCoordinateEquiv]
        change P.smallerPoint.toOperators.quotientEquiv ((adaptedResidualQuotient P).toLinearMap z.val) = 0
        rw [LinearMap.mem_ker.mp z.property, map_zero]
      exact (Pi.single_eq_of_ne (by simp) _).trans (congrFun hz i).symm
  right_inv r := by
    change adaptedLargeCoordinateEquiv P
      ((adaptedLargeCoordinateEquiv P).symm (Pi.single none r)) none = r
    rw [LinearEquiv.apply_symm_apply, Pi.single_eq_same]
  map_add' z w := by
    change adaptedLargeCoordinateEquiv P (z.val + w.val) none =
      adaptedLargeCoordinateEquiv P z.val none + adaptedLargeCoordinateEquiv P w.val none
    rw [map_add, Pi.add_apply]
  map_smul' r z := by
    change adaptedLargeCoordinateEquiv P (r • z.val) none =
      r • adaptedLargeCoordinateEquiv P z.val none
    rw [map_smul, Pi.smul_apply]

private def adaptedVectorScalarSplit : V ≃ₗ[R] R × Qs :=
  LinearEquiv.piOptionEquivProd R ≪≫ₗ
    (LinearEquiv.refl R R).prodCongr P.smallerPoint.toOperators.quotientEquiv.symm

/-- The split exact sequence of the larger coordinate module by its
actual residual line and the smaller coordinate algebra. -/
def adaptedResidualSplitEquiv : V ≃ₗ[R] AdaptedResidualLine P × Qs :=
  (adaptedVectorScalarSplit P).trans
    ((adaptedResidualLineEquivScalar P).symm.prodCongr (LinearEquiv.refl R Qs))

theorem adaptedResidualSplitEquiv_snd (z : Qb) :
    (adaptedResidualSplitEquiv P (adaptedLargeCoordinateEquiv P z)).2 =
      adaptedResidualQuotient P z := by
  change P.smallerPoint.toOperators.quotientEquiv.symm
    (quotientVector (adaptedLargeCoordinateEquiv P z)) = _
  rw [quotientVector_adaptedLargeCoordinateEquiv, LinearEquiv.symm_apply_apply]

end QtSelection.Geometry.NestedCommutator
