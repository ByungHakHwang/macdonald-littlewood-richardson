import QtSelection.Geometry.Canonical.ModuleCatRestrictScalarsTower

/-!
# The coefficient module of a scalar-extended tensor product
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (W : ModuleCat.{u} R)

/-- The native coefficient action on the tensor product agrees with
restricting the extension-ring action. -/
def moduleCatTensorProductRestrictScalarsIso :
    (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A (A ⊗[R] W)) ≅
      ModuleCat.of R (A ⊗[R] W) :=
  moduleCatRestrictScalarsTowerIso R A (A ⊗[R] W)

@[simp]
theorem moduleCatTensorProductRestrictScalarsIso_hom_apply
    (x : (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A (A ⊗[R] W))) :
    (moduleCatTensorProductRestrictScalarsIso R A W).hom x = x := rfl

end QtSelection.Geometry.Canonical
