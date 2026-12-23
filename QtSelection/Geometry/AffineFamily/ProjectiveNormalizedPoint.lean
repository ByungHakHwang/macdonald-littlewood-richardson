import QtSelection.Geometry.AffineFamily.ProjectiveOverlapRatios
import QtSelection.Geometry.AffineFamily.ProjectiveStandardSchemeChart

/-!
# Normalized vector points of the native projective spectrum
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

namespace QtSelection.Geometry.AffineFamily

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type u) [CommRing K] {ι : Type u} [DecidableEq ι]
variable {T : Type u} [CommRing T] [Algebra K T]

local notation "P" => MvPolynomial ι K
local notation "𝒜" => homogeneousSubmodule ι K

/-- An affine point of the projective coordinate chart, with its distinguished
coordinate normalized to one. -/
def projectivePointOfNormalizedVector (j : ι) (v : ι → T) :
    Spec (CommRingCat.of T) ⟶ Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom (aeval (fun i : {i : ι // i ≠ j} ↦ v i.val)).toRingHom) ≫
    projectiveStandardChartInclusion K j

private theorem normalizedCoordinate_eval_ratio (j : ι) (v : ι → T) (hv : v j = 1) (k : ι) :
    aeval (fun i : {i : ι // i ≠ j} ↦ v i.val)
      (projectiveDehomogenizationEquiv K j (projectiveCoordinateRatio K j k)) = v k := by
  rw [projectiveCoordinateRatio, projectiveDehomogenizationEquiv_apply_mk]
  by_cases h : k = j
  · subst k
    simp [projectiveDehomogenizingEval, hv]
  · simp [projectiveDehomogenizingEval, h]

/-- Rescaling two representatives so that each has its distinguished
coordinate one defines the same projective scheme point. -/
theorem projectivePointOfNormalizedVector_eq_of_mul (i j : ι) (w v : ι → T)
    (hw : w i = 1) (hv : v j = 1) (hScale : ∀ k, w k * v i = v k) :
    projectivePointOfNormalizedVector K i w = projectivePointOfNormalizedVector K j v := by
  let xi : P := X i
  let xj : P := X j
  let hi := projectiveCoordinate_mem_degreeOne K i
  let hj := projectiveCoordinate_mem_degreeOne K j
  let B := Away 𝒜 (xj * xi)
  let mⱼ := awayMap (f := xj) 𝒜 hi (rfl : xj * xi = xj * xi)
  let mᵢ := awayMap (f := xi) 𝒜 hj (mul_comm xj xi)
  let fⱼ := (aeval (fun k : {k : ι // k ≠ j} ↦ v k.val)).toRingHom.comp
    (projectiveDehomogenizationEquiv K j).toRingHom
  let fᵢ := (aeval (fun k : {k : ι // k ≠ i} ↦ w k.val)).toRingHom.comp
    (projectiveDehomogenizationEquiv K i).toRingHom
  let s : Away 𝒜 xj := Away.isLocalizationElem hj hi
  let : Algebra (Away 𝒜 xj) B := mⱼ.toAlgebra
  let : IsLocalization.Away s B := Away.isLocalization_mul hj hi rfl (by decide)
  have hvi : IsUnit (v i) := isUnit_iff_exists_inv.mpr ⟨w j, (mul_comm _ _).trans ((hScale j).trans hv)⟩
  have hs : IsUnit (fⱼ s) := by
    have he : s = projectiveCoordinateRatio K j i := by
      dsimp only [s, Away.isLocalizationElem, projectiveCoordinateRatio, xi, xj, hi, hj]
      simp only [pow_one]
    rw [he]
    rw [show fⱼ (projectiveCoordinateRatio K j i) = v i from normalizedCoordinate_eval_ratio K j v hv i]
    exact hvi
  let g : B →+* T := IsLocalization.Away.lift s hs
  have hg (z : Away 𝒜 xj) : g (mⱼ z) = fⱼ z := IsLocalization.Away.lift_eq s hs z
  have hgj : g.comp mⱼ = fⱼ := RingHom.ext hg
  have hgi : g.comp mᵢ = fᵢ := by
    apply (RingHom.cancel_right (f := (projectiveDehomogenizationEquiv K i).symm.toRingHom)
      (projectiveDehomogenizationEquiv K i).symm.surjective).mp
    apply MvPolynomial.ringHom_ext
    · intro a
      change g (mᵢ ((projectiveDehomogenizationEquiv K i).symm (C a))) =
        fᵢ ((projectiveDehomogenizationEquiv K i).symm (C a))
      rw [projectiveDehomogenizationEquiv_symm_C, ← projectiveOverlap_constant K j i a, hg]
      change aeval (fun k : {k : ι // k ≠ j} ↦ v k.val)
        (projectiveDehomogenizationEquiv K j (projectiveChartConstant K j a)) = _
      change aeval (fun k : {k : ι // k ≠ j} ↦ v k.val)
          (projectiveDehomogenizationEquiv K j (projectiveChartConstant K j a)) =
        aeval (fun k : {k : ι // k ≠ i} ↦ w k.val)
          (projectiveDehomogenizationEquiv K i (projectiveChartConstant K i a))
      rw [show (projectiveDehomogenizationEquiv K j) (projectiveChartConstant K j a) = C a from
        projectiveDehomogenization_constant K j a,
        show (projectiveDehomogenizationEquiv K i) (projectiveChartConstant K i a) = C a from
        projectiveDehomogenization_constant K i a, aeval_C, aeval_C]
    · intro k
      change g (mᵢ ((projectiveDehomogenizationEquiv K i).symm (X k))) =
        fᵢ ((projectiveDehomogenizationEquiv K i).symm (X k))
      rw [projectiveDehomogenizationEquiv_symm_X]
      have h := congrArg g (projectiveOverlap_ratio_transition K j i k.val)
      change g (mᵢ (projectiveCoordinateRatio K i k.val) * mⱼ (projectiveCoordinateRatio K j i)) =
        g (mⱼ (projectiveCoordinateRatio K j k.val)) at h
      rw [map_mul, hg, hg,
        show fⱼ (projectiveCoordinateRatio K j i) = v i from normalizedCoordinate_eval_ratio K j v hv i,
        show fⱼ (projectiveCoordinateRatio K j k.val) = v k.val from normalizedCoordinate_eval_ratio K j v hv k.val] at h
      change g (mᵢ (projectiveCoordinateRatio K i k.val)) = fᵢ (projectiveCoordinateRatio K i k.val)
      rw [show fᵢ (projectiveCoordinateRatio K i k.val) = w k.val from normalizedCoordinate_eval_ratio K i w hw k.val]
      exact hvi.mul_right_cancel (h.trans (hScale k.val).symm)
  have hLeft : projectivePointOfNormalizedVector K i w =
      Spec.map (CommRingCat.ofHom g) ≫ Proj.awayι 𝒜 (xj * xi) (SetLike.mul_mem_graded hj hi) (by decide) := by
    unfold projectivePointOfNormalizedVector projectiveStandardChartInclusion
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    change Spec.map (CommRingCat.ofHom fᵢ) ≫ _ = _
    rw [← hgi, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    exact congrArg (fun h ↦ Spec.map (CommRingCat.ofHom g) ≫ h)
      (Proj.SpecMap_awayMap_awayι 𝒜 hi Nat.one_pos hj (mul_comm xj xi))
  have hRight : projectivePointOfNormalizedVector K j v =
      Spec.map (CommRingCat.ofHom g) ≫ Proj.awayι 𝒜 (xj * xi) (SetLike.mul_mem_graded hj hi) (by decide) := by
    unfold projectivePointOfNormalizedVector projectiveStandardChartInclusion
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    change Spec.map (CommRingCat.ofHom fⱼ) ≫ _ = _
    rw [← hgj, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    exact congrArg (fun h ↦ Spec.map (CommRingCat.ofHom g) ≫ h)
      (Proj.SpecMap_awayMap_awayι 𝒜 hj Nat.one_pos hi rfl)
  exact hLeft.trans hRight.symm

/-- A line with normalized generators in two coordinate charts defines
one projective point. -/
theorem projectivePointOfNormalizedVector_eq_of_span_eq (i j : ι) (w v : ι → T)
    (hw : w i = 1) (hv : v j = 1)
    (h : Submodule.span T {w} = Submodule.span T {v}) :
    projectivePointOfNormalizedVector K i w = projectivePointOfNormalizedVector K j v := by
  have hvMem : v ∈ Submodule.span T {w} := h.symm ▸ Submodule.mem_span_singleton_self v
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hvMem
  have hA : a = v i := by
    have hAt := congrFun ha i
    change a * w i = v i at hAt
    simpa only [hw, mul_one] using hAt
  apply projectivePointOfNormalizedVector_eq_of_mul K i j w v hw hv
  intro k
  have hAt := congrFun ha k
  change a * w k = v k at hAt
  rw [hA, mul_comm] at hAt
  exact hAt

/-- The normalized projective point is natural under coefficient maps. -/
@[reassoc]
theorem projectivePointOfNormalizedVector_natural {U : Type u} [CommRing U] [Algebra K U]
    (f : T →ₐ[K] U) (j : ι) (v : ι → T) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ projectivePointOfNormalizedVector K j v =
      projectivePointOfNormalizedVector K j (f ∘ v) := by
  rw [projectivePointOfNormalizedVector, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    projectivePointOfNormalizedVector]
  congr 2
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (show f.comp (aeval (fun i : {i : ι // i ≠ j} ↦ v i.val)) =
      aeval (fun i : {i : ι // i ≠ j} ↦ (f ∘ v) i.val) by
    apply MvPolynomial.algHom_ext
    intro i
    simp)

end QtSelection.Geometry.AffineFamily
