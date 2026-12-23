import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedFrameConjugation
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.CanonicalTrace

/-!
# Covariance of the trace tests on nested chart overlaps
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix MonomialChart MonomialChart.Representable
open QuadraticChart (Plane)

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {e : Option ι → ℕ × ℕ} {d : Option κ → ℕ × ℕ}
  (P : AdaptedNestedPoint R e) (Q : AdaptedNestedPoint R d)

local notation "Par[" index "]" => linePreserving (R := R) (ι := index)
local notation "bigIdeal[" P "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.largerPoint P))
local notation "smallOperators[" P "]" => MatrixPoint.toOperators (AdaptedNestedPoint.smallerPoint P)
local notation "smallIdeal[" P "]" => Operators.ideal smallOperators[P]
local notation "smallQuotient[" P "]" => Plane (R := R) ⧸ smallIdeal[P]

variable (h : bigIdeal[P] = bigIdeal[Q]) (k : smallIdeal[P] = smallIdeal[Q])

private theorem adaptedSmallFrameTransition_coordinates (z : smallQuotient[P]) :
    adaptedSmallFrameTransition P Q k (smallOperators[P].quotientEquiv z) =
      smallOperators[Q].quotientEquiv (Ideal.quotientEquivAlgOfEq R k z) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [adaptedSmallFrameTransition_mk, Ideal.quotientEquivAlgOfEq_mk]

private theorem adaptedSmallFrameTransition_action (z : smallQuotient[P]) :
    matrixFrameConjugation (adaptedSmallFrameTransition P Q k)
      (LinearMap.toMatrixAlgEquiv' (smallOperators[P].quotientAction z)) =
        LinearMap.toMatrixAlgEquiv'
          (smallOperators[Q].quotientAction (Ideal.quotientEquivAlgOfEq R k z)) := by
  let u := adaptedSmallFrameTransition P Q k
  let g := Ideal.quotientEquivAlgOfEq R k
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨a, ha⟩ := u.surjective (Pi.single j 1)
  obtain ⟨w, rfl⟩ := smallOperators[P].quotientEquiv.surjective a
  have hp :
      LinearMap.toMatrixAlgEquiv' (smallOperators[P].quotientAction z) *ᵥ
        smallOperators[P].quotientEquiv w = smallOperators[P].quotientEquiv (z * w) := by
    rw [← Matrix.toLinAlgEquiv'_apply, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv',
      Operators.quotientEquiv_mul]
  have hq :
      LinearMap.toMatrixAlgEquiv' (smallOperators[Q].quotientAction (g z)) *ᵥ
        smallOperators[Q].quotientEquiv (g w) = smallOperators[Q].quotientEquiv (g z * g w) := by
    rw [← Matrix.toLinAlgEquiv'_apply, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv',
      Operators.quotientEquiv_mul]
  rw [← ha, matrixFrameConjugation_mulVec, hp]
  change u (smallOperators[P].quotientEquiv (z * w)) =
    LinearMap.toMatrixAlgEquiv' (smallOperators[Q].quotientAction (g z)) *ᵥ
      u (smallOperators[P].quotientEquiv w)
  rw [adaptedSmallFrameTransition_coordinates P Q k (z * w),
    adaptedSmallFrameTransition_coordinates P Q k w, hq, map_mul]

/-- The scalar action on the residual line is unchanged by transport. -/
@[simp] theorem lineScalar_adaptedFrameConjugation (M : Par[ι]) :
    lineScalar (adaptedFrameConjugation P Q h k M) = lineScalar M := by
  have ht := adaptedFrameConjugation_trace P Q h k M
  rw [trace_linePreserving, trace_linePreserving, quotientMatrix_adaptedFrameConjugation,
    matrixFrameConjugation_trace] at ht
  exact add_left_cancel ht

/-- The trace pairing of an endomorphism with the action of the smaller
coordinate algebra is intrinsic to that algebra. -/
theorem quotientTraceFunctional_adaptedFrameConjugation (M : Par[ι]) (z : smallQuotient[P]) :
    quotientTraceFunctional Q.smallerPoint (quotientMatrix (adaptedFrameConjugation P Q h k M))
        (Ideal.quotientEquivAlgOfEq R k z) =
      quotientTraceFunctional P.smallerPoint (quotientMatrix M) z := by
  change (LinearMap.toMatrixAlgEquiv'
      (smallOperators[Q].quotientAction (Ideal.quotientEquivAlgOfEq R k z)) *
        quotientMatrix (adaptedFrameConjugation P Q h k M)).trace =
    (LinearMap.toMatrixAlgEquiv' (smallOperators[P].quotientAction z) * quotientMatrix M).trace
  rw [← adaptedSmallFrameTransition_action P Q k z, quotientMatrix_adaptedFrameConjugation,
    ← map_mul, matrixFrameConjugation_trace]

end QtSelection.Geometry.NestedCommutator
