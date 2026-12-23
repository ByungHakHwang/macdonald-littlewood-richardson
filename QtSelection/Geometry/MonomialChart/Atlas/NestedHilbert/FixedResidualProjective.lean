import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedResidualProjectiveProduct

/-!
# The fixed nested residual fibre as the projective scheme of the supported socle
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MvPolynomial HomogeneousLocalization

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily
open QuadraticChart (PlaneVar)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {K : Type u} [Field K] {n : ℕ}
variable (G : AffineFamily PlaneVar K (n + 1)) (c : PlaneVar → K)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (b : Module.Basis ι K (residualPointSocle G c))

local notation "𝒜" => homogeneousSubmodule ι K
local notation "Y" => fixedNestedResidualFiber G c
local notation "f" => fixedNestedResidualFiberChartMap G c b
local notation "p" => projectiveStandardChartInclusion K

private theorem fixedResidualToProj_overlap (i j : ι) :
    pullback.fst (f i) (f j) ≫ p i = pullback.snd (f i) (f j) ≫ p j := by
  rw [← fixedResidualChartOverlapIso_hom_comp_transition G c b i j,
    ← fixedResidualChartOverlapIso_hom_comp G c b i j, Category.assoc, Category.assoc,
    fixedResidualProjectiveProduct_left, fixedResidualProjectiveProduct_right]

private def fixedResidualProjOnCover
    (i : (fixedNestedResidualFiberStandardOpenCover G c b).I₀) :
    (fixedNestedResidualFiberStandardOpenCover G c b).X i ⟶ Proj 𝒜 :=
  projectiveStandardChartInclusion (ι := ι) K i

private theorem fixedResidualProjOnCover_compatible
    (i j : (fixedNestedResidualFiberStandardOpenCover G c b).I₀) :
    pullback.fst ((fixedNestedResidualFiberStandardOpenCover G c b).f i)
      ((fixedNestedResidualFiberStandardOpenCover G c b).f j) ≫ fixedResidualProjOnCover G c b i =
    pullback.snd ((fixedNestedResidualFiberStandardOpenCover G c b).f i)
      ((fixedNestedResidualFiberStandardOpenCover G c b).f j) ≫ fixedResidualProjOnCover G c b j :=
  fixedResidualToProj_overlap G c b i j

/-- The morphism from the fixed residual fibre to the projective space of
its supported socle, using the specified basis. -/
def fixedNestedResidualFiberToProj : Y ⟶ Proj 𝒜 :=
  (fixedNestedResidualFiberStandardOpenCover G c b).glueMorphisms
    (fixedResidualProjOnCover G c b) (fixedResidualProjOnCover_compatible G c b)

@[reassoc]
theorem fixedNestedResidualFiberChartMap_comp_toProj (i : ι) :
    f i ≫ fixedNestedResidualFiberToProj G c b = p i :=
  (fixedNestedResidualFiberStandardOpenCover G c b).ι_glueMorphisms
    (fixedResidualProjOnCover G c b) (fixedResidualProjOnCover_compatible G c b) i

omit [Fintype ι] in
private theorem projectiveChart_preimage_all (j i : ι) :
    p j ⁻¹ᵁ (p i).opensRange =
      PrimeSpectrum.basicOpen (fixedResidualChartCoordinates (K := K) j i) := by
  rw [projectiveStandardChartInclusion_opensRange, projectiveStandardChartInclusion,
    Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen 𝒜
      (projectiveCoordinate_mem_degreeOne K j) Nat.one_pos
      (projectiveCoordinate_mem_degreeOne K i) Nat.one_pos, SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (projectiveDehomogenizationEquiv K j
    (Away.isLocalizationElem (projectiveCoordinate_mem_degreeOne K j)
      (projectiveCoordinate_mem_degreeOne K i))) = _
  rw [projectiveDehomogenizationEquiv_isLocalizationElem]
  rfl

private theorem fixedResidualChart_preimage_all (j i : ι) :
    f j ⁻¹ᵁ (f i).opensRange =
      PrimeSpectrum.basicOpen (fixedResidualChartCoordinates (K := K) j i) := by
  rw [← Scheme.Hom.opensRange_pullbackSnd]
  apply TopologicalSpace.Opens.ext
  let e := fixedResidualChartOverlapIso G c b i j
  let A := MvPolynomial {k : ι // k ≠ j} K
  let v := fixedResidualChartCoordinates (K := K) j i
  let m := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away v)))
  have h : e.hom ≫ m = pullback.snd (f i) (f j) :=
    fixedResidualChartOverlapIso_hom_comp G c b i j
  change Set.range (pullback.snd (f i) (f j)) = _
  rw [← h]
  change Set.range (m ∘ e.hom) = _
  have hr : Set.range e.hom = Set.univ :=
    Set.range_eq_univ.mpr e.hom.homeomorph.surjective
  rw [Set.range_comp, hr, Set.image_univ]
  exact PrimeSpectrum.localization_away_comap_range _ _

private theorem fixedNestedResidualFiberToProj_preimage (i : ι) :
    fixedNestedResidualFiberToProj G c b ⁻¹ᵁ (p i).opensRange = (f i).opensRange := by
  ext x
  obtain ⟨j, z, rfl⟩ := fixedNestedResidualFiberChartMap_jointlySurjective G c b x
  change z ∈ f j ⁻¹ᵁ (fixedNestedResidualFiberToProj G c b ⁻¹ᵁ (p i).opensRange) ↔
    z ∈ f j ⁻¹ᵁ (f i).opensRange
  rw [← Scheme.Hom.comp_preimage, fixedNestedResidualFiberChartMap_comp_toProj,
    projectiveChart_preimage_all, fixedResidualChart_preimage_all]

private def polynomialProjectiveOpenCover : (Proj 𝒜).OpenCover := by
  refine Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) ι
    (fun i ↦ Spec (CommRingCat.of (MvPolynomial {j : ι // j ≠ i} K))) p ?_ (fun _ ↦ inferInstance)
  intro x
  have hx : x ∈ ⨆ i : ι, Proj.basicOpen 𝒜 (X i) := by
    rw [iSup_projectiveStandardBasicOpen]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  rw [← projectiveStandardChartInclusion_opensRange K i] at hi
  exact ⟨i, hi⟩

instance fixedNestedResidualFiberToProj_isIso : IsIso (fixedNestedResidualFiberToProj G c b) := by
  let F := fixedNestedResidualFiberToProj G c b
  let W := polynomialProjectiveOpenCover (K := K) (ι := ι)
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme) W).mpr
  intro i
  change ι at i
  have h : f i ≫ F = 𝟙 _ ≫ p i := by
    rw [Category.id_comp]
    exact fixedNestedResidualFiberChartMap_comp_toProj G c b i
  have hpb := IsOpenImmersion.isPullback (𝟙 _) (f i) (p i) F h
    (fixedNestedResidualFiberToProj_preimage G c b i)
  let e := hpb.isoPullback ≪≫ pullbackSymmetry (p i) F
  change IsIso (pullback.snd F (p i))
  have he : e.hom ≫ pullback.snd F (p i) = 𝟙 _ := by
    unfold e
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd, hpb.isoPullback_hom_fst]
  have : IsIso (e.hom ≫ pullback.snd F (p i)) := he.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left e.hom _

end QtSelection.Geometry.MonomialChart.Atlas
