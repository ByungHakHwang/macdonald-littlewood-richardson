import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedResidualLine

/-!
# Change of adapted frame on nested chart overlaps

Two adapted presentations of the same pair of ideals identify the larger
coordinate algebra, its smaller quotient, and the line in the kernel of
that quotient.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix MonomialChart MonomialChart.Representable
open QuadraticChart (Plane)

variable {R ι κ τ : Type*} [CommRing R]
  [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
  {e : Option ι → ℕ × ℕ} {d : Option κ → ℕ × ℕ} {c : Option τ → ℕ × ℕ}

local notation "bigIdeal[" P "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.largerPoint P))
local notation "smallIdeal[" P "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.smallerPoint P))
local notation "bigCoordinates" => adaptedLargeCoordinateEquiv
local notation "smallCoordinates[" P "]" => Operators.quotientEquiv
  (MatrixPoint.toOperators (AdaptedNestedPoint.smallerPoint P))
local notation "mk" => Ideal.Quotient.mk

variable (P : AdaptedNestedPoint R e)

/-- Multiplication by either plane variable in the adapted basis. -/
private theorem adaptedLargeCoordinateEquiv_variable_mul
    (a : QuadraticChart.PlaneVar) (z : Plane (R := R) ⧸ bigIdeal[P]) :
    bigCoordinates P (mk (bigIdeal[P]) (MvPolynomial.X a) * z) =
      (match a with
        | .x => P.x.val
        | .y => P.y.val) *ᵥ bigCoordinates P z := by
  let U := shearFrame P.lastCoordinate
  have h (M : Matrix (Option ι) (Option ι) R) (v : Option ι → R) :
      (↑U⁻¹ : Matrix (Option ι) (Option ι) R) *ᵥ (frameConjugation U⁻¹ M *ᵥ v) =
        M *ᵥ ((↑U⁻¹ : Matrix (Option ι) (Option ι) R) *ᵥ v) := by
    rw [frameConjugation_mulVec, inv_inv, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  cases a
  · change (↑U⁻¹ : Matrix (Option ι) (Option ι) R) *ᵥ
        (P.largerPoint.toOperators.quotientEquiv (mk (bigIdeal[P]) (MvPolynomial.X .x) * z)) = _
    rw [Operators.quotientEquiv_x_mul]
    exact h _ _
  · change (↑U⁻¹ : Matrix (Option ι) (Option ι) R) *ᵥ
        (P.largerPoint.toOperators.quotientEquiv (mk (bigIdeal[P]) (MvPolynomial.X .y) * z)) = _
    rw [Operators.quotientEquiv_y_mul]
    exact h _ _

private theorem adaptedLargeCoordinateEquiv_one : bigCoordinates P 1 = P.vector := by
  let U := shearFrame P.lastCoordinate
  change (↑U⁻¹ : Matrix (Option ι) (Option ι) R) *ᵥ
    (P.largerPoint.toOperators.quotientEquiv 1) = _
  rw [Operators.quotientEquiv_one]
  change (↑U⁻¹ : Matrix (Option ι) (Option ι) R) *ᵥ
    ((U : Matrix (Option ι) (Option ι) R) *ᵥ P.vector) = _
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

variable (Q : AdaptedNestedPoint R d)

/-- The canonical change of adapted frame between presentations of the same
larger ideal. -/
def adaptedFrameTransition (h : bigIdeal[P] = bigIdeal[Q]) :
    (Option ι → R) ≃ₗ[R] (Option κ → R) :=
  ((bigCoordinates P).symm.trans (Ideal.quotientEquivAlgOfEq R h).toLinearEquiv).trans
    (bigCoordinates Q)

/-- The induced change of frame for the smaller quotient algebra. -/
def adaptedSmallFrameTransition (h : smallIdeal[P] = smallIdeal[Q]) :
    (ι → R) ≃ₗ[R] (κ → R) :=
  ((smallCoordinates[P]).symm.trans (Ideal.quotientEquivAlgOfEq R h).toLinearEquiv).trans
    (smallCoordinates[Q])

theorem adaptedFrameTransition_coordinates (h : bigIdeal[P] = bigIdeal[Q])
    (z : Plane (R := R) ⧸ bigIdeal[P]) :
    adaptedFrameTransition P Q h (bigCoordinates P z) =
      bigCoordinates Q (Ideal.quotientEquivAlgOfEq R h z) := by
  change bigCoordinates Q (Ideal.quotientEquivAlgOfEq R h
    ((bigCoordinates P).symm (bigCoordinates P z))) = _
  rw [LinearEquiv.symm_apply_apply]

@[simp] theorem adaptedFrameTransition_mk (h : bigIdeal[P] = bigIdeal[Q]) (p : Plane (R := R)) :
    adaptedFrameTransition P Q h (bigCoordinates P (mk (bigIdeal[P]) p)) =
      bigCoordinates Q (mk (bigIdeal[Q]) p) := by
  rw [adaptedFrameTransition_coordinates, Ideal.quotientEquivAlgOfEq_mk]

@[simp] theorem adaptedSmallFrameTransition_mk
    (h : smallIdeal[P] = smallIdeal[Q]) (p : Plane (R := R)) :
    adaptedSmallFrameTransition P Q h (smallCoordinates[P] (mk (smallIdeal[P]) p)) =
      smallCoordinates[Q] (mk (smallIdeal[Q]) p) := by
  change smallCoordinates[Q] (Ideal.quotientEquivAlgOfEq R h
    ((smallCoordinates[P]).symm (smallCoordinates[P] (mk (smallIdeal[P]) p)))) = _
  rw [LinearEquiv.symm_apply_apply, Ideal.quotientEquivAlgOfEq_mk]

theorem adaptedFrameTransition_vector (h : bigIdeal[P] = bigIdeal[Q]) :
    adaptedFrameTransition P Q h P.vector = Q.vector := by
  simpa only [map_one, adaptedLargeCoordinateEquiv_one] using adaptedFrameTransition_mk P Q h 1

private theorem adaptedFrameTransition_variable (h : bigIdeal[P] = bigIdeal[Q])
    (a : QuadraticChart.PlaneVar) (z : Option ι → R) :
    adaptedFrameTransition P Q h
      ((match a with
        | .x => P.x.val
        | .y => P.y.val) *ᵥ z) =
      (match a with
        | .x => Q.x.val
        | .y => Q.y.val) *ᵥ adaptedFrameTransition P Q h z := by
  obtain ⟨z, rfl⟩ := (bigCoordinates P).surjective z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← adaptedLargeCoordinateEquiv_variable_mul, ← map_mul, adaptedFrameTransition_mk,
    adaptedFrameTransition_mk, map_mul, adaptedLargeCoordinateEquiv_variable_mul]

theorem adaptedFrameTransition_x (h : bigIdeal[P] = bigIdeal[Q]) (z : Option ι → R) :
    adaptedFrameTransition P Q h (P.x.val *ᵥ z) =
      Q.x.val *ᵥ adaptedFrameTransition P Q h z :=
  adaptedFrameTransition_variable P Q h .x z

theorem adaptedFrameTransition_y (h : bigIdeal[P] = bigIdeal[Q]) (z : Option ι → R) :
    adaptedFrameTransition P Q h (P.y.val *ᵥ z) =
      Q.y.val *ᵥ adaptedFrameTransition P Q h z :=
  adaptedFrameTransition_variable P Q h .y z

/-- The larger change of frame induces the smaller change on the quotient. -/
theorem quotientVector_adaptedFrameTransition (h : bigIdeal[P] = bigIdeal[Q])
    (k : smallIdeal[P] = smallIdeal[Q]) (z : Option ι → R) :
    quotientVector (adaptedFrameTransition P Q h z) =
      adaptedSmallFrameTransition P Q k (quotientVector z) := by
  obtain ⟨z, rfl⟩ := (bigCoordinates P).surjective z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [adaptedFrameTransition_mk, quotientVector_adaptedLargeCoordinateEquiv,
    quotientVector_adaptedLargeCoordinateEquiv, Ideal.Quotient.factorₐ_apply_mk,
    Ideal.Quotient.factorₐ_apply_mk, adaptedSmallFrameTransition_mk]

/-- The distinguished coordinate line is preserved by the transition. -/
theorem adaptedFrameTransition_mem_coordinateLine (h : bigIdeal[P] = bigIdeal[Q])
    (k : smallIdeal[P] = smallIdeal[Q]) (z : Option ι → R) :
    adaptedFrameTransition P Q h z ∈ LinearMap.ker (quotientVector (R := R) (ι := κ)) ↔
      z ∈ LinearMap.ker (quotientVector (R := R) (ι := ι)) := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, quotientVector_adaptedFrameTransition P Q h k]
  exact (adaptedSmallFrameTransition P Q k).map_eq_zero_iff

/-- Restrict the transition to the coordinate line of the residual kernel. -/
def adaptedResidualCoordinateTransition (h : bigIdeal[P] = bigIdeal[Q])
    (k : smallIdeal[P] = smallIdeal[Q]) :
    LinearMap.ker (quotientVector (R := R) (ι := ι)) ≃ₗ[R]
      LinearMap.ker (quotientVector (R := R) (ι := κ)) :=
  (adaptedFrameTransition P Q h).ofSubmodules _ _ (by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (adaptedFrameTransition_mem_coordinateLine P Q h k v).2 hv
    · intro hz
      obtain ⟨v, rfl⟩ := (adaptedFrameTransition P Q h).surjective z
      exact ⟨v, (adaptedFrameTransition_mem_coordinateLine P Q h k v).1 hz, rfl⟩)

@[simp] theorem adaptedResidualCoordinateTransition_apply (h : bigIdeal[P] = bigIdeal[Q])
    (k : smallIdeal[P] = smallIdeal[Q]) (z : LinearMap.ker (quotientVector (R := R) (ι := ι))) :
    (adaptedResidualCoordinateTransition P Q h k z : Option κ → R) =
      adaptedFrameTransition P Q h z :=
  LinearEquiv.ofSubmodules_apply _ _ _

/-- Equality of ideals transports the residual quotient map. -/
theorem adaptedResidualQuotient_transport (h : bigIdeal[P] = bigIdeal[Q])
    (k : smallIdeal[P] = smallIdeal[Q]) (z : Plane (R := R) ⧸ bigIdeal[P]) :
    adaptedResidualQuotient Q (Ideal.quotientEquivAlgOfEq R h z) =
      Ideal.quotientEquivAlgOfEq R k (adaptedResidualQuotient P z) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [Ideal.quotientEquivAlgOfEq_mk, Ideal.Quotient.factorₐ_apply_mk]

/-- Transport the actual kernel of the residual quotient on the overlap. -/
def adaptedResidualLineTransition (h : bigIdeal[P] = bigIdeal[Q])
    (k : smallIdeal[P] = smallIdeal[Q]) : AdaptedResidualLine P ≃ₗ[R] AdaptedResidualLine Q := by
  let u := (Ideal.quotientEquivAlgOfEq R h).toLinearEquiv
  have hz (z : Plane (R := R) ⧸ bigIdeal[P]) :
      u z ∈ AdaptedResidualLine Q ↔ z ∈ AdaptedResidualLine P := by
    change adaptedResidualQuotient Q (Ideal.quotientEquivAlgOfEq R h z) = 0 ↔
      adaptedResidualQuotient P z = 0
    rw [adaptedResidualQuotient_transport P Q h k]
    exact (Ideal.quotientEquivAlgOfEq R k).toLinearEquiv.map_eq_zero_iff
  refine u.ofSubmodules _ _ (Submodule.ext fun z ↦ ?_)
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (hz v).2 hv
  · intro hv
    obtain ⟨v, rfl⟩ := u.surjective z
    exact ⟨v, (hz v).1 hv, rfl⟩

@[simp] theorem adaptedResidualLineTransition_apply (h : bigIdeal[P] = bigIdeal[Q])
    (k : smallIdeal[P] = smallIdeal[Q]) (z : AdaptedResidualLine P) :
    (adaptedResidualLineTransition P Q h k z : Plane (R := R) ⧸ bigIdeal[Q]) =
      Ideal.quotientEquivAlgOfEq R h z :=
  rfl

/-- The change of adapted coordinates realizes the natural transport of the
actual residual line. -/
theorem adaptedFrameTransition_residualLine (h : bigIdeal[P] = bigIdeal[Q])
    (k : smallIdeal[P] = smallIdeal[Q]) (z : AdaptedResidualLine P) :
    adaptedFrameTransition P Q h (bigCoordinates P z.val) =
      bigCoordinates Q (adaptedResidualLineTransition P Q h k z).val := by
  rw [adaptedFrameTransition_coordinates]
  rfl

end QtSelection.Geometry.NestedCommutator
