import QtSelection.Geometry.Character.KoszulLabelAction
import QtSelection.Geometry.Character.KoszulExteriorBaseChange

/-!
# Base change of permuted coordinate Koszul resolutions

Relabelling commutes with extension of the coefficient algebra and with
coefficient maps intertwining the original permutations.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

open Character

variable {A B C ι : Type} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] [Fintype ι] [LinearOrder ι]

omit [Fintype ι] [LinearOrder ι] in
private theorem mapCoefficients_smul (f : B →ₐ[A] C) (p : ℕ) (b : B) (z : grade B ι p) :
    gradeMapCoefficients f p (b • z) = f b • gradeMapCoefficients f p z := by
  apply Subtype.ext
  ext s
  simp only [gradeMapCoefficients_val, Submodule.coe_smul, Finsupp.mapRange_apply,
    Finsupp.smul_apply, smul_eq_mul, map_mul]

private theorem coefficientMap_gradePermutation (f : B →ₐ[A] C) (σ : Equiv.Perm ι)
    (p : ℕ) (z : grade B ι p) :
    gradeMapCoefficients f p (gradeMap B ι p (axisKoszulCoordinateMap B ι σ 1) z) =
      gradeMap C ι p (axisKoszulCoordinateMap C ι σ 1) (gradeMapCoefficients f p z) := by
  let _ : Algebra B C := f.toRingHom.toAlgebra
  have hm : ((σ⁻¹).permMatrix B).map (algebraMap B C) = (σ⁻¹).permMatrix C := by
    ext i j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  have h := gradeBaseChangeEquiv_mapGrade C ((σ⁻¹).permMatrix B) p ((1 : C) ⊗ₜ[B] z)
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, gradeBaseChangeEquiv_tmul_one, hm] at h
  have hf (y : grade B ι p) : gradeMapCoefficients f p y = gradeCoefficientMap C p y := by
    apply Subtype.ext
    ext i
    rfl
  rw [hf, hf]
  simpa only [axisKoszulCoordinateMap, one_smul] using h

/-- Maps intertwining two coefficient permutations also intertwine the
combined coefficient and exterior permutations. -/
theorem gradeMapCoefficients_gradeRelabel (f : B →ₐ[A] C) (φ : B →ₐ[A] B) (ψ : C →ₐ[A] C)
    (h : Function.Semiconj f φ ψ) (σ : Equiv.Perm ι) (p : ℕ) (z : grade B ι p) :
    gradeMapCoefficients f p (gradeRelabel φ σ p z) =
      gradeRelabel ψ σ p (gradeMapCoefficients f p z) := by
  simp only [gradeRelabel, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    coefficientMap_gradePermutation]
  congr 1
  apply Subtype.ext
  ext s
  simp only [gradeMapCoefficients_val, Finsupp.mapRange_apply]
  exact h _

variable (A C) {n : ℕ}

local notation "D" => B ⊗[A] C

/-- The action on the coefficient algebra obtained by extending a relabelling. -/
abbrev scalarBaseChangeRelabel (φ : B →ₐ[A] B) : D →ₐ[A] D :=
  Algebra.TensorProduct.map (S := A) φ (AlgHom.id A C)

private theorem baseChangeRelabel_equations (a : Fin n → B) (φ : B →ₐ[A] B)
    (σ : Equiv.Perm (KoszulFin.{0} n)) (hφ : ∀ i, φ (finEquations a i) = finEquations a (σ i))
    (i : KoszulFin.{0} n) :
    scalarBaseChangeRelabel A C φ (finEquations (algebraMap B D ∘ a) i) =
      finEquations (algebraMap B D ∘ a) (σ i) := by
  change Algebra.TensorProduct.map φ (AlgHom.id A C) ((finEquations a i) ⊗ₜ[A] 1) =
    (finEquations a (σ i)) ⊗ₜ[A] 1
  rw [Algebra.TensorProduct.map_tmul, hφ]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient extension of the restricted complex intertwines
relabelling by the same label permutation. -/
theorem scalarTensorComplexIsoBaseChange_relabel (a : Fin n → B) (φ : B →ₐ[A] B)
    (σ : Equiv.Perm (KoszulFin.{0} n)) (hφ : ∀ i, φ (finEquations a i) = finEquations a (σ i)) :
    ((tensorLeft (ModuleCat.of A C)).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (scalarComplexRelabel A a φ σ hφ) ≫ (scalarTensorComplexIsoBaseChange A C a).hom =
      (scalarTensorComplexIsoBaseChange A C a).hom ≫
        scalarComplexRelabel A (algebraMap B D ∘ a) (scalarBaseChangeRelabel A C φ) σ
          (baseChangeRelabel_equations A C a φ σ hφ) := by
  ext p : 1
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x z
  change scalarTensorGradeEquiv A C a p (x ⊗ₜ[A] gradeRelabel φ σ p z) =
    gradeRelabel (scalarBaseChangeRelabel A C φ) σ p (scalarTensorGradeEquiv A C a p (x ⊗ₜ[A] z))
  rw [scalarTensorGradeEquiv_tmul, scalarTensorGradeEquiv_tmul]
  let f := IsScalarTower.toAlgHom A B D
  let ψ := scalarBaseChangeRelabel A C φ
  have h : Function.Semiconj f φ ψ := by
    intro b
    change (φ b) ⊗ₜ[A] (1 : C) = Algebra.TensorProduct.map φ (AlgHom.id A C) (b ⊗ₜ[A] (1 : C))
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  have hf : ψ ((1 : B) ⊗ₜ[A] x) = (1 : B) ⊗ₜ[A] x := by
    change Algebra.TensorProduct.map φ (AlgHom.id A C) ((1 : B) ⊗ₜ[A] x) = _
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl
  change ((1 : B) ⊗ₜ[A] x : D) • gradeMapCoefficients f p (gradeRelabel φ σ p z) =
    gradeRelabel ψ σ p (((1 : B) ⊗ₜ[A] x : D) • gradeMapCoefficients f p z)
  rw [gradeMapCoefficients_gradeRelabel f φ ψ h]
  simp only [gradeRelabel, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    mapCoefficients_smul, hf, map_smul]

end QtSelection.Geometry.Koszul
