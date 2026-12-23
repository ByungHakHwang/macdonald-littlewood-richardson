import QtSelection.Geometry.Character.KoszulBaseChange

/-!
# Changing the coefficients of a Koszul complex by an algebra homomorphism

The subset basis is fixed while the coefficients and equations are mapped
through the algebra homomorphism. This also describes the tensor-product
map on the coefficient factor after scalar extension.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

universe u

variable {K A B : Type u} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {ι : Type u}

private theorem mapScalarTower (f : A →ₐ[K] B) :
    let _ : Algebra A B := f.toRingHom.toAlgebra
    IsScalarTower K A B := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm

/-- Apply an algebra homomorphism to the coefficients in the subset basis. -/
def gradeMapCoefficients (f : A →ₐ[K] B) (p : ℕ) : grade A ι p →ₗ[K] grade B ι p := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  let _ : IsScalarTower K A B := mapScalarTower f
  exact (gradeCoefficientMap B p).restrictScalars K

@[simp]
theorem gradeMapCoefficients_val (f : A →ₐ[K] B) (p : ℕ) (z : grade A ι p) :
    (gradeMapCoefficients f p z).val = Finsupp.mapRange f (map_zero f) z.val :=
  rfl

/-- Applying the homomorphism to coefficients intertwines the differentials
for the original and mapped lists of equations. -/
theorem gradeMapCoefficients_gradeBoundary [LinearOrder ι] (f : A →ₐ[K] B) (a : ι → A) (p : ℕ)
    (z : grade A ι (p + 1)) :
    gradeMapCoefficients f p (gradeBoundary a p z) =
      gradeBoundary (f ∘ a) p (gradeMapCoefficients f (p + 1) z) := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  exact gradeCoefficientMap_gradeBoundary B a p z

private theorem gradeMapCoefficients_smul (f : A →ₐ[K] B) (p : ℕ)
    (a : A) (z : grade A ι p) :
    gradeMapCoefficients f p (a • z) = f a • gradeMapCoefficients f p z := by
  apply Subtype.ext
  ext s
  simp only [gradeMapCoefficients_val, Submodule.coe_smul, Finsupp.mapRange_apply,
    Finsupp.smul_apply, smul_eq_mul, map_mul]

private theorem gradeMapCoefficients_gradeCoefficientMap (f : A →ₐ[K] B) (p : ℕ) (z : grade K ι p) :
    gradeMapCoefficients f p (gradeCoefficientMap A p z) = gradeCoefficientMap B p z := by
  apply Subtype.ext
  ext s
  simp only [gradeMapCoefficients_val, gradeCoefficientMap_val, Finsupp.mapRange_apply, AlgHom.commutes]

theorem gradeBaseChangeEquiv_tmul (p : ℕ) (a : A) (z : grade K ι p) :
    gradeBaseChangeEquiv A p (a ⊗ₜ[K] z) = a • gradeCoefficientMap A p z := by
  rw [← gradeBaseChangeEquiv_tmul_one, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Under scalar extension the map on coefficients is the tensor-product
map that changes the coefficient factor and fixes the subset factor. -/
theorem gradeBaseChangeEquiv_mapCoefficients (f : A →ₐ[K] B) (p : ℕ) (z : A ⊗[K] grade K ι p) :
    gradeBaseChangeEquiv B p (TensorProduct.map f.toLinearMap LinearMap.id z) =
      gradeMapCoefficients f p (gradeBaseChangeEquiv A p z) := by
  let e₁ := (gradeBaseChangeEquiv (R := K) (ι := ι) A p).restrictScalars K
  let e₂ := (gradeBaseChangeEquiv (R := K) (ι := ι) B p).restrictScalars K
  suffices h : e₂.toLinearMap.comp (TensorProduct.map f.toLinearMap LinearMap.id) =
      (gradeMapCoefficients f p).comp e₁.toLinearMap from DFunLike.congr_fun h z
  apply TensorProduct.ext'
  intro a x
  change gradeBaseChangeEquiv B p (TensorProduct.map f.toLinearMap LinearMap.id (a ⊗ₜ[K] x)) =
    gradeMapCoefficients f p (gradeBaseChangeEquiv A p (a ⊗ₜ[K] x))
  rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply,
    gradeBaseChangeEquiv_tmul, gradeBaseChangeEquiv_tmul, gradeMapCoefficients_smul,
    gradeMapCoefficients_gradeCoefficientMap]

end QtSelection.Geometry.Koszul
