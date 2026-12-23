import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedResidualChartTransition
import QtSelection.Geometry.AffineFamily.ProjectiveStandardSchemeChart
import QtSelection.Geometry.AffineFamily.ProjectiveOverlapRatios

/-!
# Polynomial coordinates of the native projective overlap
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MvPolynomial HomogeneousLocalization

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable (K : Type u) [Field K]
variable {ι : Type u} [DecidableEq ι]
variable (i j : ι)

local notation "P" => MvPolynomial ι K
local notation "𝒜" => homogeneousSubmodule ι K
local notation "xᵢ" => (X i : P)
local notation "xⱼ" => (X j : P)
local notation "hi" => projectiveCoordinate_mem_degreeOne K i
local notation "hj" => projectiveCoordinate_mem_degreeOne K j
local notation "Hᵢ" => Away 𝒜 xᵢ
local notation "Hⱼ" => Away 𝒜 xⱼ
local notation "H" => Away 𝒜 (xⱼ * xᵢ)
local notation "t" => Away.isLocalizationElem hj hi
local notation "E" => projectiveDehomogenizationEquiv K j
local notation "A" => MvPolynomial {k : ι // k ≠ j} K
local notation "v" => fixedResidualChartCoordinates (K := K) j i
local notation "B" => Localization.Away v
local notation "mⱼ" => awayMap (f := xⱼ) 𝒜 hi rfl
local notation "mᵢ" => awayMap (f := xᵢ) 𝒜 hj (mul_comm xⱼ xᵢ)

private theorem dehomogenization_map_powers :
    (Submonoid.powers t).map (E).toMonoidHom = Submonoid.powers v := by
  rw [Submonoid.map_powers]
  congr 1
  exact projectiveDehomogenizationEquiv_isLocalizationElem K j i

/-- Localizing the native projective chart at the other homogeneous variable
agrees with localization of its polynomial coordinates at the corresponding ratio. -/
def fixedResidualProjectiveProductRingEquiv : H ≃+* B := by
  letI : Algebra Hⱼ H := (mⱼ).toAlgebra
  letI : IsLocalization.Away t H := Away.isLocalization_mul hj hi rfl (by decide)
  exact IsLocalization.ringEquivOfRingEquiv H B E (dehomogenization_map_powers K i j)

/-- This isomorphism identifies the map from the right homogeneous chart
with the localization map from its polynomial coordinate ring. -/
theorem fixedResidualProjectiveProductRingEquiv_awayMap_right (x : Hⱼ) :
    fixedResidualProjectiveProductRingEquiv K i j (mⱼ x) = algebraMap A B (E x) := by
  let : Algebra Hⱼ H := (mⱼ).toAlgebra
  let : IsLocalization.Away t H := Away.isLocalization_mul hj hi rfl (by decide)
  exact IsLocalization.ringEquivOfRingEquiv_eq (dehomogenization_map_powers K i j) x

/-- The projective inclusions agree with the right chart map on the common
localized polynomial ring. -/
theorem fixedResidualProjectiveProduct_right :
    Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ projectiveStandardChartInclusion K j =
      Spec.map (CommRingCat.ofHom (fixedResidualProjectiveProductRingEquiv K i j).toRingHom) ≫
        Proj.awayι 𝒜 (xⱼ * xᵢ) (SetLike.mul_mem_graded hj hi) (by decide) := by
  have hcomp : (algebraMap A B).comp (E).toRingHom =
      (fixedResidualProjectiveProductRingEquiv K i j).toRingHom.comp mⱼ := by
    ext x
    exact (fixedResidualProjectiveProductRingEquiv_awayMap_right K i j x).symm
  rw [projectiveStandardChartInclusion, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    hcomp, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  rw [Proj.SpecMap_awayMap_awayι 𝒜 hj Nat.one_pos hi rfl]

private theorem dehomogenization_ratio_eq_coordinates (k : ι) :
    (E) (projectiveCoordinateRatio K j k) = fixedResidualChartCoordinates (K := K) j k := by
  rw [projectiveCoordinateRatio, projectiveDehomogenizationEquiv_apply_mk]
  simp [projectiveDehomogenizingEval, fixedResidualChartCoordinates, normalizedVectorEquiv]

private theorem fixedResidualProjectiveProductRingEquiv_awayMap_left :
    (fixedResidualChartTransitionHom (K := K) i j).toRingHom =
      (fixedResidualProjectiveProductRingEquiv K i j).toRingHom.comp
        ((mᵢ).comp (projectiveDehomogenizationEquiv K i).symm.toRingHom) := by
  let F := fixedResidualProjectiveProductRingEquiv K i j
  apply MvPolynomial.ringHom_ext
  · intro k
    change (fixedResidualChartTransitionHom (K := K) i j) (C k) =
      F (mᵢ ((projectiveDehomogenizationEquiv K i).symm (C k)))
    rw [projectiveDehomogenizationEquiv_symm_C, ← projectiveOverlap_constant K j i k]
    change _ = fixedResidualProjectiveProductRingEquiv K i j (mⱼ (projectiveChartConstant K j k))
    rw [fixedResidualProjectiveProductRingEquiv_awayMap_right]
    rw [show (E) (projectiveChartConstant K j k) = C k from projectiveDehomogenization_constant K j k]
    change (fixedResidualChartTransitionHom (K := K) i j) (algebraMap K _ k) =
      algebraMap A B ((algebraMap K A) k)
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  · intro k
    change (fixedResidualChartTransitionHom (K := K) i j) (X k) =
      F (mᵢ ((projectiveDehomogenizationEquiv K i).symm (X k)))
    rw [projectiveDehomogenizationEquiv_symm_X]
    have h :
        F (mᵢ (projectiveCoordinateRatio K i k)) * algebraMap A B v =
          algebraMap A B (fixedResidualChartCoordinates (K := K) j k) := by
      have q := congrArg F (projectiveOverlap_ratio_transition K j i k.val)
      simpa only [map_mul, F, fixedResidualProjectiveProductRingEquiv_awayMap_right,
        dehomogenization_ratio_eq_coordinates] using q
    apply (IsLocalization.Away.algebraMap_isUnit v).mul_right_cancel
    rw [fixedResidualChartTransitionHom_X]
    let w := algebraMap A B (fixedResidualChartCoordinates (K := K) j k)
    calc
      (IsLocalization.Away.invSelf v * w) * algebraMap A B v =
          w * (algebraMap A B v * IsLocalization.Away.invSelf v) := by ring
      _ = w := by rw [IsLocalization.Away.mul_invSelf, mul_one]
      _ = _ := h.symm

/-- The other projective inclusion is recovered by re-normalizing the
localized coordinates at the first index. -/
theorem fixedResidualProjectiveProduct_left :
    Spec.map (CommRingCat.ofHom (fixedResidualChartTransitionHom (K := K) i j).toRingHom) ≫
        projectiveStandardChartInclusion K i =
      Spec.map (CommRingCat.ofHom (fixedResidualProjectiveProductRingEquiv K i j).toRingHom) ≫
        Proj.awayι 𝒜 (xⱼ * xᵢ) (SetLike.mul_mem_graded hj hi) (by decide) := by
  have hcomp : (fixedResidualChartTransitionHom (K := K) i j).toRingHom.comp
      (projectiveDehomogenizationEquiv K i).toRingHom =
      (fixedResidualProjectiveProductRingEquiv K i j).toRingHom.comp mᵢ := by
    rw [fixedResidualProjectiveProductRingEquiv_awayMap_left]
    ext x
    exact congrArg (fun h : Hᵢ ↦ fixedResidualProjectiveProductRingEquiv K i j (mᵢ h))
      ((projectiveDehomogenizationEquiv K i).symm_apply_apply x)
  rw [projectiveStandardChartInclusion, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    hcomp, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  rw [Proj.SpecMap_awayMap_awayι 𝒜 hi Nat.one_pos hj (mul_comm xⱼ xᵢ)]

end QtSelection.Geometry.MonomialChart.Atlas
