import QtSelection.Geometry.Character.PointKoszulWeightedChain
import QtSelection.Geometry.Character.WeightedKoszulTermTrace
import QtSelection.Geometry.Character.HaimanAxisKoszulTermComposition

/-!
# Trace of the combined fibre Koszul actions
-/

noncomputable section

open CategoryTheory

namespace QtSelection.Geometry.Koszul

open Character

set_option quotPrecheck false

variable (K F : Type) [CommRing K] [CommRing F] [Algebra K F]
variable {n : ℕ} (b : Fin n → F)
local notation "I" => KoszulFin n

/-- The term of the restricted coefficient complex has the canonical
subset-basis module structure over the point field. -/
def scalarComplexTermGradeEquiv (p : ℕ) : (scalarComplex K b).X p ≃ₗ[K] grade F I p where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' k x := by
    change (algebraMap K F k) • (show grade F I p from x) = k • (show grade F I p from x)
    exact IsScalarTower.algebraMap_smul F k _

variable (φ ψ : F →ₐ[K] F) (σ : Equiv.Perm (KoszulFin.{0} n))
variable (hφ : ∀ i : KoszulFin.{0} n, φ (finEquations b i) = finEquations b (σ i))
variable (M : Matrix (KoszulFin.{0} n) (KoszulFin.{0} n) K)

private abbrev lin (A : Type) [CommRing A] {d : ℕ}
    (N : Matrix (KoszulFin.{0} d) (KoszulFin.{0} d) A) :=
  Matrix.toLin (Pi.basisFun A (KoszulFin.{0} d)) (Pi.basisFun A (KoszulFin.{0} d)) N

variable (hM : (coordinateCovector (finEquations b)).comp (lin F (M.map (algebraMap K F))) =
  coordinateCovector (finEquations (ψ ∘ b)))

local notation "ψφ" => AlgHom.comp ψ φ
local notation "P" => (σ⁻¹).permMatrix K
local notation "N" => M * P
local notation "α" => scalarComplexRelabel K b φ σ hφ
local notation "β" => scalarComplexCoefficientMatrixEnd K F b ψ M hM

set_option maxHeartbeats 1500000 in
/-- Relabelling followed by a coefficient and matrix action acts on each term
by the composite coefficient map and the product matrix. -/
theorem scalarComplexRelabel_comp_coefficientMatrixEnd_f_apply (p : ℕ) (z : grade F I p) :
    ((α ≫ β).f p) z =
      gradeMap F I p (lin F ((N).map (algebraMap K F))) (gradeMapCoefficients ψφ p z) := by
  have hP : (P).map (algebraMap K F) = (σ⁻¹).permMatrix F := by
    ext i j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  have hψP : ((P).map (algebraMap K F)).map ψ = (P).map (algebraMap K F) := by
    ext i j
    exact ψ.commutes (P i j)
  have hc : gradeMapCoefficients ψ p (gradeMapCoefficients φ p z) = gradeMapCoefficients ψφ p z := by
    apply Subtype.ext
    ext s
    simp only [gradeMapCoefficients_val, Finsupp.mapRange_apply, AlgHom.comp_apply]
  have hAxis : axisKoszulCoordinateMap F I σ 1 = lin F ((P).map (algebraMap K F)) := by
    rw [hP]
    refine LinearMap.ext fun v => ?_
    rw [axisKoszulCoordinateMap_apply, one_smul]
    unfold lin
    rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply, Matrix.permMatrix_mulVec, Equiv.Perm.inv_def]
  change gradeMap F I p (lin F (M.map (algebraMap K F)))
      (gradeMapCoefficients ψ p (gradeMap F I p (axisKoszulCoordinateMap F I σ 1)
        (gradeMapCoefficients φ p z))) = _
  rw [hAxis]
  have hInner := gradeMapCoefficients_gradeMap_matrix ψ ((P).map (algebraMap K F)) p
    (gradeMapCoefficients φ p z)
  change gradeMapCoefficients ψ p (gradeMap F I p (lin F ((P).map (algebraMap K F)))
      (gradeMapCoefficients φ p z)) =
    gradeMap F I p (lin F (((P).map (algebraMap K F)).map ψ))
      (gradeMapCoefficients ψ p (gradeMapCoefficients φ p z)) at hInner
  rw [hInner, hψP, hc, Matrix.map_mul]
  unfold lin
  rw [Matrix.toLin_mul (Pi.basisFun F I) (Pi.basisFun F I) (Pi.basisFun F I),
    ← Module.End.mul_apply, ← gradeMap_mul]
  rfl

/-- A composite of relabelling and a coefficient and matrix action is
the single chain action with the composite coefficient map and product matrix. -/
theorem scalarComplexRelabel_comp_coefficientMatrixEnd_eq
    (hN : (coordinateCovector (finEquations b)).comp (lin F ((N).map (algebraMap K F))) =
      coordinateCovector (finEquations ((ψφ) ∘ b))) :
    α ≫ β = scalarComplexCoefficientMatrixEnd K F b ψφ N hN := by
  apply HomologicalComplex.hom_ext
  intro p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact scalarComplexRelabel_comp_coefficientMatrixEnd_f_apply K F b φ ψ σ hφ M hM p z

/-- Transporting the equations, coefficients and matrix identifies a single
coefficient and matrix action with the corresponding composite action. -/
theorem scalarComplexCoefficientMatrixEnd_transport_comp {c : Fin n → F} (h : c = b)
    (θ : F →ₐ[K] F) (T : Matrix I I K)
    (hT : (coordinateCovector (finEquations c)).comp (lin F (T.map (algebraMap K F))) =
      coordinateCovector (finEquations (θ ∘ c)))
    (hθ : θ = ψφ) (hTN : T = N) :
    scalarComplexCoefficientMatrixEnd K F c θ T hT ≫ eqToHom (congrArg (scalarComplex K) h) =
      eqToHom (congrArg (scalarComplex K) h) ≫ (α ≫ β) := by
  subst c
  subst θ
  subst T
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using
    (scalarComplexRelabel_comp_coefficientMatrixEnd_eq K F b φ ψ σ hφ M hM hT).symm

end QtSelection.Geometry.Koszul
