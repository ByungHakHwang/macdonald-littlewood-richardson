import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.LocalProperties.Reduced

/-!
# Reducedness from the trace discriminant

Over a reduced coefficient ring, the trace pairs every nilpotent element to
zero. A unit discriminant makes the trace pairing nondegenerate. The
discriminant commutes with coefficient extension, so the base change to
its principal open is reduced.
-/

open scoped Matrix TensorProduct

namespace QtSelection.Geometry.DeterminantLaw

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Fintype ι] [DecidableEq ι]

/-- A finite free algebra over a reduced ring is reduced when its trace
discriminant is a unit. -/
theorem isReduced_of_isUnit_discr [IsReduced R] (b : Module.Basis ι R A)
    (h : IsUnit (Algebra.discr R b)) : IsReduced A := by
  constructor
  intro a ha
  have hmatrix : IsUnit (Algebra.traceMatrix R b) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr h
  apply b.equivFun.injective
  apply Matrix.mulVec_injective_of_isUnit hmatrix
  rw [Algebra.traceMatrix_of_basis_mulVec, map_zero, Matrix.mulVec_zero]
  funext i
  change Algebra.trace R A (a * b i) = 0
  exact (Algebra.isNilpotent_trace_of_isNilpotent
    ((Commute.all a (b i)).isNilpotent_mul_right ha)).eq_zero

/-- The trace discriminant of a finite basis commutes with arbitrary base change. -/
theorem discr_baseChange (b : Module.Basis ι R A) (T : Type*) [CommRing T] [Algebra R T] :
    Algebra.discr T (b.baseChange T) = algebraMap R T (Algebra.discr R b) := by
  let _ : Module.Free R A := Module.Free.of_basis b
  let _ : Module.Finite R A := Module.Finite.of_basis b
  rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply, Module.Basis.baseChange_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.trace_apply]
  rw [← Algebra.baseChange_lmul, LinearMap.trace_baseChange]

/-- After restriction to the principal open of the trace discriminant, a finite
free algebra over a reduced ring is reduced. -/
theorem isReduced_localization_discr_tensor [IsReduced R] (b : Module.Basis ι R A) :
    IsReduced (Localization.Away (Algebra.discr R b) ⊗[R] A) := by
  let T := Localization.Away (Algebra.discr R b)
  have h : IsUnit (Algebra.discr T (b.baseChange T)) := by
    rw [discr_baseChange]
    exact IsLocalization.Away.algebraMap_isUnit (Algebra.discr R b)
  exact isReduced_of_isUnit_discr (b.baseChange T) h

end QtSelection.Geometry.DeterminantLaw
