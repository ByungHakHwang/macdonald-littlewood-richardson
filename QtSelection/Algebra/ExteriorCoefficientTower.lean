import QtSelection.Algebra.SplitComplexBaseChange

/-!
# Composition of exterior powers under scalar extension in a tower
-/

noncomputable section

namespace QtSelection.Algebra

variable {B R T M N P : Type*} [CommRing B] [CommRing R] [CommRing T]
  [Algebra B R] [Algebra B T] [Algebra R T] [IsScalarTower B R T]
  [AddCommGroup M] [Module B M]
  [AddCommGroup N] [Module B N] [Module R N] [IsScalarTower B R N]
  [AddCommGroup P] [Module B P] [Module R P] [Module T P]
  [IsScalarTower B R P] [IsScalarTower R T P] [IsScalarTower B T P]

/-- The semilinear exterior maps for two successive coefficient
homomorphisms compose to the map for their composite. -/
theorem exteriorCoefficientMap_tower (n : ℕ) (u : M →ₗ[B] N) (v : N →ₗ[R] P)
    (z : ⋀[B]^n M) :
    exteriorCoefficientMap (A := T) n v (exteriorCoefficientMap (A := R) n u z) =
      exteriorCoefficientMap (A := T) n ((v.restrictScalars B).comp u) z := by
  let a := exteriorCoefficientMap (A := R) n u
  let b := exteriorCoefficientMap (A := T) n v
  let c := exteriorCoefficientMap (A := T) n ((v.restrictScalars B).comp u)
  have h : (b.restrictScalars B).comp a = c := by
    apply LinearMap.ext_on_range (exteriorPower.ιMulti_span B n M)
    intro x
    change exteriorCoefficientMap (A := T) n v
        (exteriorCoefficientMap (A := R) n u (exteriorPower.ιMulti B n x)) =
      exteriorCoefficientMap (A := T) n ((v.restrictScalars B).comp u) (exteriorPower.ιMulti B n x)
    rw [exteriorCoefficientMap_ιMulti, exteriorCoefficientMap_ιMulti, exteriorCoefficientMap_ιMulti]
    rfl
  exact LinearMap.congr_fun h z

end QtSelection.Algebra
