import QtSelection.Geometry.Character.KoszulComplex
import QtSelection.Geometry.Character.ExteriorTrace

/-!
# Exterior powers of the Koszul terms
-/

noncomputable section

universe u

namespace QtSelection.Geometry.Koszul

variable (R : Type u) [CommRing R] (ι : Type u) [Fintype ι] [LinearOrder ι]

/-- Present the exterior basis with the same subset index as the Koszul basis. -/
def exteriorGradeBasis (p : ℕ) :
    Module.Basis {s : Finset ι // s.card = p} R (⋀[R]^p (ι → R)) :=
  ((Pi.basisFun R ι).exteriorPower p).reindex (Equiv.refl _)

/-- The degree `p` term is the `p`th exterior power of the coordinate module. -/
def gradeExteriorEquiv (p : ℕ) : grade R ι p ≃ₗ[R] ⋀[R]^p (ι → R) :=
  (gradeBasis R ι p).equiv (exteriorGradeBasis R ι p) (Equiv.refl _)

@[simp]
theorem gradeExteriorEquiv_basis (p : ℕ) (s : {s : Finset ι // s.card = p}) :
    gradeExteriorEquiv R ι p (gradeBasis R ι p s) = exteriorGradeBasis R ι p s :=
  Module.Basis.equiv_apply (gradeBasis R ι p) s (exteriorGradeBasis R ι p) (Equiv.refl _)

/-- Transport the exterior action on a coordinate endomorphism to a Koszul term. -/
def gradeMap (p : ℕ) (f : (ι → R) →ₗ[R] (ι → R)) : grade R ι p →ₗ[R] grade R ι p :=
  let b := exteriorGradeBasis R ι p
  Matrix.toLin (gradeBasis R ι p) (gradeBasis R ι p)
    (LinearMap.toMatrix b b (exteriorPower.map p f))

@[simp]
theorem trace_gradeMap (p : ℕ) (f : (ι → R) →ₗ[R] (ι → R)) :
    LinearMap.trace R (grade R ι p) (gradeMap R ι p f) =
      LinearMap.trace R (⋀[R]^p (ι → R)) (exteriorPower.map p f) := by
  let source := gradeBasis R ι p
  let target := exteriorGradeBasis R ι p
  calc
    _ = (LinearMap.toMatrix source source (gradeMap R ι p f)).trace :=
      LinearMap.trace_eq_matrix_trace R source (gradeMap R ι p f)
    _ = (LinearMap.toMatrix target target (exteriorPower.map p f)).trace := by
      unfold gradeMap
      change (LinearMap.toMatrix source source
        (Matrix.toLin source source (LinearMap.toMatrix target target (exteriorPower.map p f)))).trace = _
      rw [LinearMap.toMatrix_toLin]
    _ = _ := (LinearMap.trace_eq_matrix_trace R target (exteriorPower.map p f)).symm

/-- The alternating trace of the termwise coordinate action is its determinant formula. -/
theorem alternating_gradeTrace_eq_det (f : (ι → R) →ₗ[R] (ι → R)) :
    (∑ p ∈ Finset.range (Fintype.card ι + 1),
      (-1 : R) ^ p * LinearMap.trace R (grade R ι p) (gradeMap R ι p f)) =
      (1 - LinearMap.toMatrix (Pi.basisFun R ι) (Pi.basisFun R ι) f).det := by
  simpa only [trace_gradeMap] using Character.alternating_exteriorTrace_eq_det (Pi.basisFun R ι) f

end QtSelection.Geometry.Koszul
