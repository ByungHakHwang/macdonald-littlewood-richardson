import QtSelection.Geometry.Character.PointKoszulCoefficientComparison

/-!
# Weighted endomorphisms of an actual fibre Koszul complex
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

set_option backward.isDefEq.respectTransparency false

private abbrev koszulMatrixLin {n : ℕ} (R : Type) [CommRing R]
    (M : Matrix (KoszulFin.{0} n) (KoszulFin.{0} n) R) :
    (KoszulFin.{0} n → R) →ₗ[R] KoszulFin.{0} n → R :=
  Matrix.toLin (Pi.basisFun R _) (Pi.basisFun R _) M

section Fibre

variable (K F : Type) [CommRing K] [CommRing F] [Algebra K F] {n : ℕ}

local notation "matrixMap[" r "," M "]" => koszulMatrixLin r M

variable (b : Fin n → F) (ψ : F →ₐ[K] F) (M : Matrix (KoszulFin.{0} n) (KoszulFin.{0} n) K)
variable (hM : (coordinateCovector (finEquations b)).comp matrixMap[F,M.map (algebraMap K F)] =
  coordinateCovector (finEquations (ψ ∘ b)))

/-- The native fibre action on coefficients and the scalar coordinate
matrix together act on the fibre Koszul complex. -/
def scalarComplexCoefficientMatrixEnd : scalarComplex K b ⟶ scalarComplex K b where
  f p := by
    let V := (scalarComplex K b).X p
    let f : grade F (KoszulFin.{0} n) p →ₗ[K] grade F (KoszulFin.{0} n) p :=
      (gradeMap F (KoszulFin.{0} n) p matrixMap[F,M.map (algebraMap K F)]).restrictScalars K ∘ₗ
        gradeMapCoefficients ψ p
    let g : V →ₗ[K] V :=
      { f.toAddMonoidHom with
        map_smul' := fun k z ↦ by
          change f ((algebraMap K F k) • (show grade F (KoszulFin.{0} n) p from z)) =
            (algebraMap K F k) • f (show grade F (KoszulFin.{0} n) p from z)
          exact (congrArg f (IsScalarTower.algebraMap_smul F k _)).trans
            ((f.map_smul k _).trans (IsScalarTower.algebraMap_smul F k _).symm) }
    exact @ModuleCat.ofHom K _ V V V.isAddCommGroup V.isModule V.isAddCommGroup V.isModule g
  comm' i j hij := by
    have hi : j + 1 = i := hij
    subst i
    rw [scalarComplex_d_succ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change gradeBoundary (finEquations b) j
        (gradeMap F (KoszulFin.{0} n) (j + 1) matrixMap[F,M.map (algebraMap K F)] (gradeMapCoefficients ψ (j + 1) z)) =
      gradeMap F (KoszulFin.{0} n) j matrixMap[F,M.map (algebraMap K F)] (gradeMapCoefficients ψ j (gradeBoundary (finEquations b) j z))
    rw [gradeBoundary_gradeMap_of_covector (finEquations (ψ ∘ b)) (finEquations b) j _ hM,
      gradeMapCoefficients_gradeBoundary]
    rfl

@[simp]
theorem scalarComplexCoefficientMatrixEnd_f_apply (p : ℕ) (z : grade F (KoszulFin.{0} n) p) :
    (scalarComplexCoefficientMatrixEnd K F b ψ M hM).f p z =
      gradeMap F (KoszulFin.{0} n) p matrixMap[F,M.map (algebraMap K F)] (gradeMapCoefficients ψ p z) := rfl

end Fibre

section Point

variable (R K B F : Type) [CommRing R] [CommRing K] [CommRing B] [CommRing F]
  [Algebra R K] [Algebra R B] [Algebra R F] [Algebra K F] [IsScalarTower R K F]
variable {n : ℕ} (a : Fin n → B) (b : Fin n → F)
variable (e : B ⊗[R] K ≃ₐ[R] F) (he : e ∘ (algebraMap B (B ⊗[R] K) ∘ a) = b)

local notation "matrixMap[" r "," M "]" => koszulMatrixLin r M
local notation "specialize" => AlgHom.comp e.toAlgHom (IsScalarTower.toAlgHom R B (B ⊗[R] K))
local notation "res" => ModuleCat.restrictScalars (algebraMap R K)
local notation "shape" => ComplexShape.down ℕ
local notation "comparison" => scalarTensorComplexComparison R K a b e he (Iso.refl (scalarComplex K b))

private theorem covector_matrix_basis (A : Type) [CommRing A] {r : ℕ}
    (c : KoszulFin.{0} r → A) (M : Matrix (KoszulFin.{0} r) (KoszulFin.{0} r) A) (i : KoszulFin.{0} r) :
    coordinateCovector c (koszulMatrixLin A M (Pi.basisFun A _ i)) =
      ∑ j, M j i * c j := by
  unfold coordinateCovector koszulMatrixLin
  rw [Module.Basis.constr_apply_fintype]
  simp only [Pi.basisFun_equivFun, LinearEquiv.refl_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply,
    Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply, smul_eq_mul]

include he in
omit [Algebra K F] [IsScalarTower R K F] in
/-- The covector identity for the geometric equation matrix descends to
the point, using the native action on the specialised coefficients. -/
theorem pointKoszul_covector_specialize
    (τ : B ≃+* B) (ψ : F →ₐ[R] F) (hψ : Function.Semiconj specialize τ ψ)
    (M : Matrix (KoszulFin.{0} n) (KoszulFin.{0} n) B)
    (hM : (coordinateCovector (finEquations a)).comp matrixMap[B,M] = coordinateCovector (finEquations (τ ∘ a))) :
    (coordinateCovector (finEquations b)).comp matrixMap[F,M.map specialize] =
      coordinateCovector (finEquations (ψ ∘ b)) := by
  have heq (i : KoszulFin.{0} n) : specialize (finEquations a i) = finEquations b i :=
    congrFun he i.down
  apply (Pi.basisFun F (KoszulFin.{0} n)).ext
  intro i
  have h := congrArg specialize (DFunLike.congr_fun hM (Pi.basisFun B (KoszulFin.{0} n) i))
  simp only [LinearMap.comp_apply, coordinateCovector_apply_basis, covector_matrix_basis, Matrix.map_apply]
  simp only [LinearMap.comp_apply, coordinateCovector_apply_basis, covector_matrix_basis, map_sum, map_mul, heq] at h
  exact h.trans ((hψ (finEquations a i)).trans (congrArg ψ (heq i)))

/-- The equivariance of point Koszul specialization follows from the
coefficient action and the reduction of the coordinate matrix. -/
theorem scalarTensorComplexComparison_weighted_chain
    (hk : ∀ k : K, e ((1 : B) ⊗ₜ[R] k) = algebraMap K F k)
    (σ : R ≃+* R) (τ : B ≃+* B)
    (hBase : τ.toRingHom.comp (algebraMap R B) = (algebraMap R B).comp σ.toRingHom)
    (hPoint : ∀ r, algebraMap R K (σ r) = algebraMap R K r)
    (ψ : F →ₐ[K] F) (hψ : Function.Semiconj specialize τ ψ)
    (M : Matrix (KoszulFin.{0} n) (KoszulFin.{0} n) B) (N : Matrix (KoszulFin.{0} n) (KoszulFin.{0} n) K) (hMN : M.map specialize = N.map (algebraMap K F))
    (hM : (coordinateCovector (finEquations a)).comp matrixMap[B,M] = coordinateCovector (finEquations (τ ∘ a)))
    (hN : (coordinateCovector (finEquations b)).comp matrixMap[F,N.map (algebraMap K F)] =
      coordinateCovector (finEquations (ψ ∘ b))) :
    let twist := pointTensorComplexTwistIso K σ hPoint (scalarComplex R a)
    let φ := scalarComplexAutomorphism σ τ hBase a matrixMap[B,M] hM
    let G := (tensorLeft (ModuleCat.of R K)).mapHomologicalComplex shape
    (G.map φ ≫ twist.hom) ≫ (comparison).hom =
      (comparison).hom ≫ ((res).mapHomologicalComplex shape).map (scalarComplexCoefficientMatrixEnd K F b ψ N hN) := by
  dsimp only
  ext p : 1
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro k z
  change (comparison).hom.f p
      ((((tensorLeft (ModuleCat.of R K)).mapHomologicalComplex shape).map
        (scalarComplexAutomorphism σ τ hBase a matrixMap[B,M] hM) ≫
        (pointTensorComplexTwistIso K σ hPoint (scalarComplex R a)).hom).f p (k ⊗ₜ[R] z)) = _
  rw [pointTensorScalarComplexAutomorphism_f_tmul R K B a σ τ hBase hPoint M hM]
  have h := scalarTensorComplexComparison_weighted_term_tmul R K B F a b e he hk τ ψ hψ M p k z
  rw [hMN] at h
  exact h

end Point

end QtSelection.Geometry.Koszul
