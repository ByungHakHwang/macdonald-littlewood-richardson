import QtSelection.Geometry.Character.KoszulTensorComparison
import QtSelection.Geometry.Character.KoszulScalarSemilinear

/-!
# Coefficients and coordinate matrices in the specialized Koszul complex
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

set_option backward.isDefEq.respectTransparency false

section Coefficients

universe u

variable {R B F : Type u} [CommRing R] [CommRing B] [CommRing F] [Algebra R B] [Algebra R F]
variable {ι : Type u} [Fintype ι] [LinearOrder ι]

/-- Mapping coefficients in a Koszul term carries the exterior map to the
exterior map of the coefficientwise specialized coordinate matrix. -/
theorem gradeMapCoefficients_gradeMap_matrix (f : B →ₐ[R] F) (M : Matrix ι ι B) (p : ℕ) (z : grade B ι p) :
    gradeMapCoefficients f p (gradeMap B ι p (Matrix.toLin (Pi.basisFun B ι) (Pi.basisFun B ι) M) z) =
      gradeMap F ι p (Matrix.toLin (Pi.basisFun F ι) (Pi.basisFun F ι) (M.map f)) (gradeMapCoefficients f p z) := by
  let : Algebra B F := f.toRingHom.toAlgebra
  have h (v : grade B ι p) : gradeMapCoefficients f p v = gradeCoefficientMap F p v := by
    apply Subtype.ext
    ext s
    rfl
  have hg := gradeBaseChangeEquiv_mapGrade F M p ((1 : F) ⊗ₜ[B] z)
  have hmap : algebraMap B F = f.toRingHom := RingHom.algebraMap_toAlgebra f.toRingHom
  simpa only [TensorProduct.map_tmul, LinearMap.id_apply, gradeBaseChangeEquiv_tmul_one, h, hmap,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hg

/-- A point specialization intertwining a semilinear coefficient action
and a fibre action also intertwines them in every Koszul degree. -/
theorem gradeMapCoefficients_gradeCoefficientTwist {n : ℕ} (f : B →ₐ[R] F) (τ : B ≃+* B) (ψ : F →ₐ[R] F)
    (h : Function.Semiconj f τ ψ) (p : ℕ) (z : grade B (KoszulFin.{u} n) p) :
    gradeMapCoefficients f p (gradeCoefficientTwist τ p z) =
      gradeMapCoefficients ψ p (gradeMapCoefficients f p z) := by
  apply Subtype.ext
  ext s
  simp only [gradeMapCoefficients_val, Finsupp.mapRange_apply]
  exact h _

end Coefficients

section Point

variable (R K B F : Type) [CommRing R] [CommRing K] [CommRing B] [CommRing F]
  [Algebra R K] [Algebra R B] [Algebra R F] [Algebra K F] [IsScalarTower R K F]
variable {n : ℕ} (a : Fin n → B) (b : Fin n → F)
variable (e : B ⊗[R] K ≃ₐ[R] F) (he : e ∘ (algebraMap B (B ⊗[R] K) ∘ a) = b)

local notation "specialize" => AlgHom.comp e.toAlgHom (IsScalarTower.toAlgHom R B (B ⊗[R] K))
local notation "comparison" => scalarTensorComplexComparison R K a b e he (Iso.refl (scalarComplex K b))

/-- On simple tensors the fibre comparison applies the point evaluation to
each subset coefficient and multiplies by the point scalar. -/
theorem scalarTensorComplexComparison_hom_f_tmul (hk : ∀ k : K, e ((1 : B) ⊗ₜ[R] k) = algebraMap K F k)
    (p : ℕ) (k : K) (z : grade B (KoszulFin.{0} n) p) :
    (comparison).hom.f p (k ⊗ₜ[R] z) = k • gradeMapCoefficients specialize p z := by
  subst b
  change gradeMapCoefficients e.toAlgHom p (scalarTensorGradeEquiv R K a p (k ⊗ₜ[R] z)) = _
  rw [scalarTensorGradeEquiv_tmul]
  apply Subtype.ext
  ext s
  simp only [gradeMapCoefficients_val, Submodule.coe_smul, Finsupp.mapRange_apply, Finsupp.smul_apply,
    smul_eq_mul, map_mul, AlgEquiv.coe_toAlgHom, hk, gradeCoefficientMap_val]
  rw [Submodule.coe_smul_of_tower, Finsupp.smul_apply, Algebra.smul_def]
  rfl

local notation "I" => KoszulFin n

/-- The comparison on terms sends the coefficient twist and equation
matrix to the native fibre coefficient map and specialized matrix. -/
theorem scalarTensorComplexComparison_weighted_term_tmul
    (hk : ∀ k : K, e ((1 : B) ⊗ₜ[R] k) = algebraMap K F k) (τ : B ≃+* B) (ψ : F →ₐ[K] F)
    (hψ : Function.Semiconj specialize τ ψ) (M : Matrix I I B)
    (p : ℕ) (k : K) (z : grade B I p) :
    (comparison).hom.f p (k ⊗ₜ[R]
      gradeMap B I p (Matrix.toLin (Pi.basisFun B I) (Pi.basisFun B I) M) (gradeCoefficientTwist τ p z)) =
    gradeMap F I p (Matrix.toLin (Pi.basisFun F I) (Pi.basisFun F I) (M.map specialize))
      (gradeMapCoefficients ψ p ((comparison).hom.f p (k ⊗ₜ[R] z))) := by
  rw [scalarTensorComplexComparison_hom_f_tmul R K B F a b e he hk,
    scalarTensorComplexComparison_hom_f_tmul R K B F a b e he hk]
  let v : grade B I p := gradeCoefficientTwist τ p z
  let m := gradeMap F I p (Matrix.toLin (Pi.basisFun F I) (Pi.basisFun F I) (M.map specialize))
  let q := gradeMapCoefficients specialize p z
  calc
    _ = k • m (gradeMapCoefficients specialize p v) :=
      congrArg (k • ·) (gradeMapCoefficients_gradeMap_matrix specialize M p v)
    _ = k • m (gradeMapCoefficients ψ p q) := congrArg (fun x ↦ k • m x)
      (gradeMapCoefficients_gradeCoefficientTwist specialize τ (ψ.restrictScalars R) hψ p z)
    _ = _ := ((m.restrictScalars K).map_smul k (gradeMapCoefficients ψ p q)).symm.trans
      (congrArg m ((gradeMapCoefficients ψ p).map_smul k q).symm)

omit [Algebra R F] [Algebra K F] [IsScalarTower R K F] in
/-- The native point tensor action of the semilinear Koszul lift applies
the coefficient twist followed by the exterior matrix to each pure tensor. -/
theorem pointTensorScalarComplexAutomorphism_f_tmul (σ : R ≃+* R) (τ : B ≃+* B)
    (hBase : τ.toRingHom.comp (algebraMap R B) = (algebraMap R B).comp σ.toRingHom)
    (hPoint : ∀ r, algebraMap R K (σ r) = algebraMap R K r)
    (M : Matrix I I B)
    (hM : (coordinateCovector (finEquations a)).comp
        (Matrix.toLin (Pi.basisFun B I) (Pi.basisFun B I) M) = coordinateCovector (finEquations (τ ∘ a)))
    (p : ℕ) (k : K) (z : grade B I p) :
    let twist := pointTensorComplexTwistIso K σ hPoint (scalarComplex R a)
    let φ := scalarComplexAutomorphism σ τ hBase a
      (Matrix.toLin (Pi.basisFun B I) (Pi.basisFun B I) M) hM
    let G := (tensorLeft (ModuleCat.of R K)).mapHomologicalComplex (ComplexShape.down ℕ)
    ((G.map φ) ≫ twist.hom).f p (k ⊗ₜ[R] z) =
      k ⊗ₜ[R] (show (scalarComplex R a).X p from
        gradeMap B I p (Matrix.toLin (Pi.basisFun B I) (Pi.basisFun B I) M) (gradeCoefficientTwist τ p z)) := by
  rfl

end Point

end QtSelection.Geometry.Koszul
