import QtSelection.Geometry.AffineFamily.ProjectiveDehomogenization
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Standard affine schemes in the polynomial projective spectrum
-/

noncomputable section

namespace QtSelection.Geometry.AffineFamily

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

variable (K : Type u) {ι : Type v} [CommRing K]

local notation "P" => MvPolynomial ι K
local notation "𝒜" => MvPolynomial.homogeneousSubmodule ι K

/-- The projective spectrum is covered by its coordinate basic opens. -/
theorem iSup_projectiveStandardBasicOpen :
    (⨆ j : ι, Proj.basicOpen 𝒜 (X j : P)) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top' 𝒜 X
    (fun j ↦ ⟨1, projectiveCoordinate_mem_degreeOne K j⟩)
  apply top_unique
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    let a₀ : 𝒜 0 :=
      ⟨C a, (mem_homogeneousSubmodule 0 (C a : P)).2 (isHomogeneous_C ι a)⟩
    exact (Algebra.adjoin (𝒜 0) (Set.range X)).algebraMap_mem a₀
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

variable [DecidableEq ι] (j : ι)

local notation "xj" => (X j : P)
local notation "Q" => MvPolynomial {i : ι // i ≠ j} K
local notation "E" => projectiveDehomogenizationEquiv K j
local notation "hX" => projectiveCoordinate_mem_degreeOne K j

/-- The standard basic open of the projective spectrum is affine space
with coordinates the ratios to the distinguished homogeneous coordinate. -/
def projectiveStandardChartIso :
    (Proj.basicOpen 𝒜 xj).toScheme ≅ Spec (CommRingCat.of Q) :=
  Proj.basicOpenIsoSpec 𝒜 xj hX Nat.one_pos ≪≫
    Scheme.Spec.mapIso (E).symm.toCommRingCatIso.op

/-- The standard affine coordinate map into the projective spectrum. -/
def projectiveStandardChartInclusion :
    Spec (CommRingCat.of Q) ⟶ Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom (E).toRingHom) ≫ Proj.awayι 𝒜 xj hX Nat.one_pos

@[reassoc (attr := simp)]
theorem projectiveStandardChartIso_inv_ι :
    (projectiveStandardChartIso K j).inv ≫ (Proj.basicOpen 𝒜 xj).ι =
      projectiveStandardChartInclusion K j := by
  simp only [projectiveStandardChartIso, Iso.trans_inv, projectiveStandardChartInclusion,
    Category.assoc]
  rfl

instance : IsOpenImmersion (projectiveStandardChartInclusion K j) := by
  rw [← projectiveStandardChartIso_inv_ι]
  infer_instance

@[simp]
theorem projectiveStandardChartInclusion_opensRange :
    (projectiveStandardChartInclusion K j).opensRange = Proj.basicOpen 𝒜 xj := by
  apply TopologicalSpace.Opens.ext
  change Set.range (projectiveStandardChartInclusion K j) = _
  rw [← projectiveStandardChartIso_inv_ι]
  exact congrArg (fun U : (Proj 𝒜).Opens ↦ (U : Set (Proj 𝒜)))
    ((Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Scheme.Opens.opensRange_ι _))

/-- The element inverted in the product-coordinate chart is the indicated
coordinate ratio, including the constant one on the diagonal. -/
@[simp]
theorem projectiveDehomogenizationEquiv_isLocalizationElem (i : ι) :
    (E) (Away.isLocalizationElem hX (projectiveCoordinate_mem_degreeOne K i)) =
      if h : i = j then 1 else (X ⟨i, h⟩ : Q) := by
  rw [Away.isLocalizationElem, projectiveDehomogenizationEquiv_apply_mk, pow_one]
  simp [projectiveDehomogenizingEval]

/-- On the (j)th affine chart the (i)th chart pulls back to the principal
open of its ratio (X_i/X_j). -/
theorem projectiveStandardChartInclusion_preimage (i : {i : ι // i ≠ j}) :
    projectiveStandardChartInclusion K j ⁻¹ᵁ Proj.basicOpen 𝒜 (X i.val : P) =
      PrimeSpectrum.basicOpen (X i : Q) := by
  rw [projectiveStandardChartInclusion, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen 𝒜 hX Nat.one_pos
      (projectiveCoordinate_mem_degreeOne K i.val) Nat.one_pos]
  rw [SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen
    ((E) (Away.isLocalizationElem hX (projectiveCoordinate_mem_degreeOne K i.val))) = _
  simp

end QtSelection.Geometry.AffineFamily
