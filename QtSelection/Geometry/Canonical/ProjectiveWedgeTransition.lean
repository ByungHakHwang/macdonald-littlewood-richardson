import QtSelection.Geometry.Canonical.ProjectiveJacobian
import QtSelection.Geometry.Canonical.TopExteriorCoordinate

/-!
# Projective coordinate changes on exterior differentials

The signed Jacobian computes the corresponding exterior-form identity in
any derivation target. This applies to actual overlap rings without a
separate basis assumption on their sectionwise differential modules.
-/

noncomputable section

open Module exteriorPower

namespace QtSelection.Geometry.Canonical.ProjectiveCech

variable {R C M : Type*} [CommRing R] [CommRing C] [Algebra R C]
  [AddCommGroup M] [Module C M] [Module R M] {n : ℕ}

/-- The wedge of the transformed columns is the signed inverse pivot
power times the wedge of the original columns. -/
theorem projectiveCotangentColumns_wedge (v : Fin (n + 1) → M)
    (z : Fin (n + 1) → C) (p : Fin (n + 1)) (t : C) :
    ιMulti C (n + 1) (projectiveCotangentColumns v z p t) =
      (-(t ^ (n + 2))) • ιMulti C (n + 1) v := by
  let b := Pi.basisFun C (Fin (n + 1))
  have hb : ιMulti C (n + 1) (projectiveCotangentColumns b z p t) =
      (-(t ^ (n + 2))) • ιMulti C (n + 1) b := by
    apply (topExteriorCoordinate b).injective
    rw [topExteriorCoordinate_ιMulti, projectiveCotangentColumns_det, map_smul,
      topExteriorCoordinate_ιMulti, Basis.det_self, smul_eq_mul, mul_one]
  let f : (Fin (n + 1) → C) →ₗ[C] M := b.constr C v
  have hf : f ∘ b = v := funext (b.constr_basis C v)
  have hw : f ∘ projectiveCotangentColumns b z p t =
      projectiveCotangentColumns v z p t := by
    funext j
    by_cases hj : j = p
    · subst j
      simpa [projectiveCotangentColumns] using
        congrArg ((-(t ^ 2)) • ·) (congrFun hf p)
    · simp only [Function.comp_apply, projectiveCotangentColumns, ite_eq_right hj,
        map_add, map_smul]
      rw [show f (b p) = v p from congrFun hf p, show f (b j) = v j from congrFun hf j]
  have h := congrArg (exteriorPower.map (n + 1) f) hb
  rwa [map_smul, map_apply_ιMulti, map_apply_ιMulti, hf, hw] at h

theorem projectiveChartCoordinates_wedge (D : Derivation R C M)
    (z : Fin (n + 1) → C) (p : Fin (n + 1)) (u : Cˣ) (hu : (u : C) = z p) :
    ιMulti C (n + 1) (fun i => D (projectiveChartCoordinates z p u i)) =
      (-(↑u⁻¹ : C) ^ (n + 2)) • ιMulti C (n + 1) (D ∘ z) := by
  rw [projectiveChartCoordinates_deriv D z p u hu, projectiveCotangentColumns_wedge]

end QtSelection.Geometry.Canonical.ProjectiveCech
