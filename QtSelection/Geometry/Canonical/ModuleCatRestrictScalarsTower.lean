import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Comparing the two module structures in a scalar tower
-/

noncomputable section

open CategoryTheory

namespace QtSelection.Geometry.Canonical

universe u v

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  (M : Type v) [AddCommGroup M] [Module A M] [mR : Module R M] [IsScalarTower R A M]

/-- The prescribed module structure in a scalar tower agrees with ordinary
restriction of scalars, by the identity on elements. -/
def moduleCatRestrictScalarsTowerIso :
    (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A M) ≅ ModuleCat.of R M := by
  have hs (r : R) (x : M) : (algebraMap R A r) • x = r • x := algebraMap_smul A r x
  let V := (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A M)
  exact (show V ≃ₗ[R] M from
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ hs r x }).toModuleIso

@[simp]
theorem moduleCatRestrictScalarsTowerIso_hom_apply
    (x : (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A M)) :
    (moduleCatRestrictScalarsTowerIso R A M).hom x = x := rfl

end QtSelection.Geometry.Canonical
