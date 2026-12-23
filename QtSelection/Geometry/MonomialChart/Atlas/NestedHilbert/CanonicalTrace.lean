import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedPoint

/-!
# Trace tests written in the dual of the smaller coordinate algebra

The line scalar and the trace on the smaller quotient are independent.
Replacing the trace on the larger quotient by these tests is a shear in
the test module.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix MonomialChart MonomialChart.Representable
open QuadraticChart (Plane)

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

local notation "Par" => linePreserving (R := R) (ι := ι)

/-- The trace of a map that preserves a line is the quotient trace plus
its action on the line. -/
theorem trace_linePreserving (C : Par) :
    C.val.trace = (quotientMatrix C).trace + lineScalar C := by
  unfold Matrix.trace
  rw [Fintype.sum_option, add_comm]
  rfl

theorem trace_mul_linePreserving (A C : Par) :
    (A.val * C.val).trace = (quotientMatrix A * quotientMatrix C).trace +
      lineScalar A * lineScalar C := by
  change (A * C).val.trace = _
  rw [trace_linePreserving, map_mul, map_mul]

section QuotientTrace

variable {d : ι → ℕ × ℕ} (Q : MatrixPoint R d)

local notation "W" => (Plane (R := R) ⧸ Q.toOperators.ideal)

/-- A matrix on the smaller quotient gives the trace functional on its
coordinate algebra. -/
def quotientTraceFunctional (C : Matrix ι ι R) : Module.Dual R W :=
  (Matrix.traceLinearMap ι R R).comp ((LinearMap.mulRight R C).comp
    ((LinearMap.toMatrixAlgEquiv').toAlgHom.comp Q.toOperators.quotientAction).toLinearMap)

theorem quotientTraceFunctional_word (C : Matrix ι ι R) (w : ℕ × ℕ) :
    quotientTraceFunctional Q C (Ideal.Quotient.mk Q.toOperators.ideal (MonomialChart.word w)) =
      ((Q.x ^ w.1 * Q.y ^ w.2) * C).trace := by
  change (LinearMap.toMatrixAlgEquiv'
    (Q.toOperators.quotientAction (Ideal.Quotient.mk Q.toOperators.ideal (MonomialChart.word w))) *
      C).trace = _
  rw [Operators.quotientAction_mk, Operators.evaluate_word, map_mul, map_pow, map_pow]
  change ((LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' Q.x) ^ w.1 *
    LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' Q.y) ^ w.2) * C).trace = _
  rw [LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv', LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']

end QuotientTrace

variable {e : Option ι → ℕ × ℕ} (P : AdaptedNestedPoint R e)

local notation "W" => (Plane (R := R) ⧸ P.smallerPoint.toOperators.ideal)

/-- The natural test space is the dual of the smaller coordinate algebra and
the scalar component on the line. -/
def canonicalLineMomentTest : Par →ₗ[R] (Module.Dual R W × R) :=
  (LinearMap.lcomp R R ((LinearMap.toMatrixAlgEquiv').toAlgHom.comp
      P.smallerPoint.toOperators.quotientAction).toLinearMap ∘ₗ
    LinearMap.llcomp R (Matrix ι ι R) (Matrix ι ι R) R (Matrix.traceLinearMap ι R R) ∘ₗ
    (LinearMap.mul R (Matrix ι ι R)).flip ∘ₗ quotientMatrix.toLinearMap).prod
    lineScalar.toLinearMap

theorem canonicalLineMomentTest_word (C : Par) (w : ℕ × ℕ) :
    (canonicalLineMomentTest P C).1 (Ideal.Quotient.mk P.smallerPoint.toOperators.ideal
      (MonomialChart.word w)) =
      ((word P.x P.y w).val * C.val).trace - lineScalar (word P.x P.y w) * lineScalar C := by
  change quotientTraceFunctional P.smallerPoint (quotientMatrix C)
    (Ideal.Quotient.mk P.smallerPoint.toOperators.ideal (MonomialChart.word w)) = _
  rw [quotientTraceFunctional_word, trace_mul_linePreserving, add_sub_cancel_right]
  change (((quotientMatrix P.x) ^ w.1 * (quotientMatrix P.y) ^ w.2) * quotientMatrix C).trace =
    (quotientMatrix (P.x ^ w.1 * P.y ^ w.2) * quotientMatrix C).trace
  rw [map_mul, map_pow, map_pow]

private def canonicalTestCoordinates : (Module.Dual R W × R) →ₗ[R] (Option ι → R) :=
  LinearMap.pi fun
    | none => LinearMap.snd R _ R
    | some i => LinearMap.applyₗ (P.smallerPoint.toOperators.quotientBasis i) ∘ₗ
        LinearMap.fst R _ R + lineScalar (word P.x P.y (e (some i))) • LinearMap.snd R _ R

private theorem canonicalTestCoordinates_injective : Function.Injective (canonicalTestCoordinates P) := by
  intro a b h
  have hLine : a.2 = b.2 := congrFun h none
  apply Prod.ext ?_ hLine
  apply P.smallerPoint.toOperators.quotientBasis.ext
  intro i
  have hw := congrFun h (some i)
  change a.1 _ + lineScalar (word P.x P.y (e (some i))) * a.2 =
    b.1 _ + lineScalar (word P.x P.y (e (some i))) * b.2 at hw
  rw [hLine] at hw
  exact add_right_cancel hw

theorem canonicalTestCoordinates_comp :
    (canonicalTestCoordinates P).comp (canonicalLineMomentTest P) = lineMomentTest P.x P.y e := by
  apply LinearMap.ext
  intro C
  funext j
  cases j with
  | none => rfl
  | some i =>
    change (canonicalLineMomentTest P C).1 (P.smallerPoint.toOperators.quotientBasis i) +
      lineScalar (word P.x P.y (e (some i))) * lineScalar C =
      ((word P.x P.y (e (some i))).val * C.val).trace
    rw [Operators.quotientBasis_apply, canonicalLineMomentTest_word, Function.comp_apply, sub_add_cancel]

/-- The smaller-quotient test and line scalar have a simultaneous linear section. -/
def canonicalLineMomentSection : (Module.Dual R W × R) →ₗ[R] Par :=
  (lineMomentSection P.x P.y P.vector e).comp (canonicalTestCoordinates P)

theorem canonicalLineMomentTest_comp_section :
    (canonicalLineMomentTest P).comp (canonicalLineMomentSection P) = LinearMap.id := by
  apply LinearMap.ext
  intro b
  apply canonicalTestCoordinates_injective P
  change ((canonicalTestCoordinates P).comp (canonicalLineMomentTest P))
    (lineMomentSection P.x P.y P.vector e (canonicalTestCoordinates P b)) =
      canonicalTestCoordinates P b
  rw [canonicalTestCoordinates_comp, ← LinearMap.comp_apply,
    lineMomentTest_comp_lineMomentSection P.x P.y P.vector e P.someWord, LinearMap.id_apply]

theorem ker_canonicalLineMomentTest :
    LinearMap.ker (canonicalLineMomentTest P) = LinearMap.ker (lineMomentTest P.x P.y e) := by
  ext C
  simp only [LinearMap.mem_ker]
  rw [← canonicalTestCoordinates_comp, LinearMap.comp_apply,
    ← (canonicalTestCoordinates_injective P).eq_iff, map_zero]

/-- Exactness at the endomorphisms in the nested commutator complex. -/
theorem range_lineMoment_eq_canonicalLineTestKer :
    LinearMap.range (lineMoment P.x P.y) =
      (LinearMap.ker (canonicalLineMomentTest P)).map (Par).toSubmodule.subtype := by
  rw [range_lineMoment_eq_ker_fullTest P.x P.y P.commute P.vector e P.someWord P.lastWord,
    ker_canonicalLineMomentTest]
  ext C
  rw [mem_ker_lineMomentFullTest_iff]
  constructor
  · rintro ⟨hC, hLine, hTrace⟩
    refine ⟨⟨C, hC⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
    funext i
    cases i with
    | none => exact hLine
    | some i => exact hTrace i
  · rintro ⟨A, hA, rfl⟩
    have h := LinearMap.mem_ker.mp hA
    exact ⟨A.property, congrFun h none, fun i ↦ congrFun h (some i)⟩

end QtSelection.Geometry.NestedCommutator
