import QtSelection.Algebra.SplitComplexBaseChange
import QtSelection.Geometry.Canonical.TopExteriorCoordinate

/-!
# Top exterior coordinates under change of coefficients
-/

noncomputable section

namespace QtSelection.Geometry.Canonical

open Module QtSelection.Algebra

variable {R T M N : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module T N] [IsScalarTower R T N]

/-- Compatible frames have compatible top exterior coordinates after
changing the coefficient ring. -/
theorem topExteriorCoordinate_coefficient {n : ℕ} (b : Basis (Fin n) R M) (c : Basis (Fin n) T N)
    (u : M →ₗ[R] N) (hu : ∀ i, u (b i) = c i) (z : ⋀[R]^n M) :
    topExteriorCoordinate c (exteriorCoefficientMap (A := T) n u z) =
      algebraMap R T (topExteriorCoordinate b z) := by
  let t := exteriorPower.ιMulti R n b
  let a := topExteriorCoordinate b z
  have ht : topExteriorCoordinate b t = 1 := (topExteriorCoordinate_ιMulti b b).trans b.det_self
  have hz : z = a • t := by
    apply (topExteriorCoordinate b).injective
    change a = topExteriorCoordinate b (a • t)
    rw [map_smul, ht, smul_eq_mul, mul_one]
  have hu' : u ∘ b = c := funext hu
  have hct : topExteriorCoordinate c (exteriorCoefficientMap (A := T) n u t) = 1 := by
    rw [show t = exteriorPower.ιMulti R n b from rfl, exteriorCoefficientMap_ιMulti,
      hu', topExteriorCoordinate_ιMulti, c.det_self]
  calc
    _ = topExteriorCoordinate c (exteriorCoefficientMap (A := T) n u (a • t)) :=
      congrArg (fun x ↦ topExteriorCoordinate c (exteriorCoefficientMap (A := T) n u x)) hz
    _ = _ := by
      rw [map_smul]
      change topExteriorCoordinate c ((algebraMap R T a) • exteriorCoefficientMap (A := T) n u t) = _
      rw [map_smul, hct, smul_eq_mul, mul_one]

end QtSelection.Geometry.Canonical
