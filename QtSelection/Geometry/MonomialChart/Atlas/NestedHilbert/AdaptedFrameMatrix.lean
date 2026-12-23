import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedFrameBaseChange
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedFrameConjugation

/-!
# The invertible matrix of an adapted frame change
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix MonomialChart MonomialChart.Representable

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix (Option ι) (Option ι) R
local notation "bigIdeal[" P "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.largerPoint P))
local notation "smallIdeal[" P "]" => Operators.ideal (MatrixPoint.toOperators (AdaptedNestedPoint.smallerPoint P))

variable {e d : Option ι → ℕ × ℕ}
  (P : AdaptedNestedPoint R e) (Q : AdaptedNestedPoint R d)
  (h : bigIdeal[P] = bigIdeal[Q])

/-- The matrix of the canonical frame transition for equal indexing types
is invertible over the coefficient ring. -/
def adaptedFrameTransitionAsMatrix : Matˣ where
  val := LinearMap.toMatrixAlgEquiv' (adaptedFrameTransition P Q h).toLinearMap
  inv := LinearMap.toMatrixAlgEquiv' (adaptedFrameTransition P Q h).symm.toLinearMap
  val_inv := by
    let u := adaptedFrameTransition P Q h
    have hu : u.toLinearMap * u.symm.toLinearMap = (1 : Module.End R (Option ι → R)) :=
      LinearMap.ext u.apply_symm_apply
    rw [← map_mul, hu, map_one]
  inv_val := by
    let u := adaptedFrameTransition P Q h
    have hu : u.symm.toLinearMap * u.toLinearMap = (1 : Module.End R (Option ι → R)) :=
      LinearMap.ext u.symm_apply_apply
    rw [← map_mul, hu, map_one]

theorem adaptedFrameTransitionAsMatrix_mulVec (z : Option ι → R) :
    (adaptedFrameTransitionAsMatrix P Q h : Mat) *ᵥ z = adaptedFrameTransition P Q h z := by
  rw [← Matrix.toLinAlgEquiv'_apply]
  change Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv'
    (adaptedFrameTransition P Q h).toLinearMap) z = _
  rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  rfl

theorem adaptedFrameTransitionAsMatrix_inv_mulVec (z : Option ι → R) :
    (↑(adaptedFrameTransitionAsMatrix P Q h)⁻¹ : Mat) *ᵥ z =
      (adaptedFrameTransition P Q h).symm z := by
  rw [← Matrix.toLinAlgEquiv'_apply]
  change Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv'
    (adaptedFrameTransition P Q h).symm.toLinearMap) z = _
  rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  rfl

theorem adaptedFrameTransitionAsMatrix_mul_x :
    (adaptedFrameTransitionAsMatrix P Q h : Mat) * P.x.val =
      Q.x.val * (adaptedFrameTransitionAsMatrix P Q h : Mat) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  simp only [← Matrix.mulVec_mulVec, adaptedFrameTransitionAsMatrix_mulVec,
    adaptedFrameTransition_x]

theorem adaptedFrameTransitionAsMatrix_mul_y :
    (adaptedFrameTransitionAsMatrix P Q h : Mat) * P.y.val =
      Q.y.val * (adaptedFrameTransitionAsMatrix P Q h : Mat) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  simp only [← Matrix.mulVec_mulVec, adaptedFrameTransitionAsMatrix_mulVec,
    adaptedFrameTransition_y]

theorem adaptedFrameTransitionAsMatrix_mulVec_vector :
    (adaptedFrameTransitionAsMatrix P Q h : Mat) *ᵥ P.vector = Q.vector := by
  rw [adaptedFrameTransitionAsMatrix_mulVec, adaptedFrameTransition_vector]

omit [Fintype ι] in
private theorem single_none_mem_coordinateLine :
    (Pi.single none (1 : R) : Option ι → R) ∈
      LinearMap.ker (quotientVector (R := R) (ι := ι)) := by
  rw [LinearMap.mem_ker]
  funext i
  simp

/-- The transition matrix preserves the coordinate line. -/
theorem adaptedFrameTransitionAsMatrix_mem_linePreserving (k : smallIdeal[P] = smallIdeal[Q]) :
    (adaptedFrameTransitionAsMatrix P Q h : Mat) ∈ linePreserving := by
  let z : Option ι → R := Pi.single none 1
  have hz : adaptedFrameTransition P Q h z ∈ LinearMap.ker quotientVector :=
    (adaptedFrameTransition_mem_coordinateLine P Q h k z).2 single_none_mem_coordinateLine
  rw [← adaptedFrameTransitionAsMatrix_mulVec, LinearMap.mem_ker] at hz
  apply (mem_linePreserving_iff _).2
  intro i
  have hz' := congrFun hz i
  change ((adaptedFrameTransitionAsMatrix P Q h : Mat) *ᵥ Pi.single none 1) (some i) = 0 at hz'
  rw [Matrix.mulVec_single_one] at hz'
  exact hz'

/-- The inverse transition matrix preserves the same coordinate line. -/
theorem adaptedFrameTransitionAsMatrix_inv_mem_linePreserving
    (k : smallIdeal[P] = smallIdeal[Q]) :
    (↑(adaptedFrameTransitionAsMatrix P Q h)⁻¹ : Mat) ∈ linePreserving := by
  let z : Option ι → R := Pi.single none 1
  have hz : (adaptedFrameTransition P Q h).symm z ∈ LinearMap.ker quotientVector := by
    apply (adaptedFrameTransition_mem_coordinateLine P Q h k _).1
    rw [LinearEquiv.apply_symm_apply]
    exact single_none_mem_coordinateLine
  rw [← adaptedFrameTransitionAsMatrix_inv_mulVec, LinearMap.mem_ker] at hz
  apply (mem_linePreserving_iff _).2
  intro i
  have hz' := congrFun hz i
  change ((↑(adaptedFrameTransitionAsMatrix P Q h)⁻¹ : Mat) *ᵥ Pi.single none 1) (some i) = 0 at hz'
  rw [Matrix.mulVec_single_one] at hz'
  exact hz'

/-- The constant part of the matrix between lifted frames is the special-fiber
transition matrix. -/
theorem adaptedFrameTransitionAsMatrix_dualLifts_fst
    (p : AdaptedDualLifts P) (q : AdaptedDualLifts Q)
    (h' : bigIdeal[Subtype.val p] = bigIdeal[Subtype.val q]) :
    (Matrix.dualNumberEquiv
      (adaptedFrameTransitionAsMatrix p.val q.val h' :
        Matrix (Option ι) (Option ι) (DualNumber R))).fst =
      (adaptedFrameTransitionAsMatrix P Q h : Mat) := by
  apply Matrix.ext
  intro i j
  have hj : TrivSqZeroExt.fst ∘ (Pi.single j (1 : DualNumber R) : Option ι → DualNumber R) =
      (Pi.single j (1 : R) : Option ι → R) := by
    funext k
    by_cases hk : k = j <;> simp [hk]
  have hz := adaptedFrameTransition_dualLifts_reduce P Q p q h h'
    (Pi.single j (1 : DualNumber R))
  rw [hj] at hz
  change (LinearMap.toMatrixAlgEquiv' (adaptedFrameTransition p.val q.val h').toLinearMap i j).fst =
    LinearMap.toMatrixAlgEquiv' (adaptedFrameTransition P Q h).toLinearMap i j
  rw [LinearMap.toMatrixAlgEquiv'_apply, LinearMap.toMatrixAlgEquiv'_apply]
  exact congrFun hz i

/-- The first-order logarithmic derivative of the transition still preserves
the residual line. -/
theorem adaptedFrameTransitionAsMatrix_dualLifts_logDerivative_mem_linePreserving
    (k : smallIdeal[P] = smallIdeal[Q])
    (p : AdaptedDualLifts P) (q : AdaptedDualLifts Q)
    (h' : bigIdeal[Subtype.val p] = bigIdeal[Subtype.val q])
    (k' : smallIdeal[Subtype.val p] = smallIdeal[Subtype.val q]) :
    (Matrix.dualNumberEquiv
      (adaptedFrameTransitionAsMatrix p.val q.val h' :
        Matrix (Option ι) (Option ι) (DualNumber R))).snd *
      (↑(adaptedFrameTransitionAsMatrix P Q h)⁻¹ : Mat) ∈ linePreserving := by
  apply mul_mem _ (adaptedFrameTransitionAsMatrix_inv_mem_linePreserving P Q h k)
  apply (mem_linePreserving_iff _).2
  intro i
  exact congrArg TrivSqZeroExt.snd ((mem_linePreserving_iff _).mp
    (adaptedFrameTransitionAsMatrix_mem_linePreserving p.val q.val h' k') i)

end QtSelection.Geometry.NestedCommutator
