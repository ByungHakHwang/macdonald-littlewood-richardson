import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedLargerInvariantChartOpen
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedResidualProjectiveBase
import QtSelection.Geometry.AffineFamily.ProjectiveNormalizedPoint
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Projective residual lines of the fixed-larger nested incidence
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MvPolynomial HomogeneousLocalization

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily QuadraticChart

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false

variable (S A : Type u) [CommRing S] [CommRing A] [Algebra S A] {n : ℕ}
  (G : AffineFamily PlaneVar A (n + 1))
  {ι : Type u} [Fintype ι] [DecidableEq ι]
  (basis : Module.Basis ι A (Plane (R := A) ⧸ G.ideal))

local notation "Y" => fixedLargerNested S A G
local notation "p" => fixedLargerNestedToBase S A G
local notation "U" => fixedLargerInvariantChartOpenCover S A G basis
local notation "f" => fixedLargerInvariantChartMap S A G basis
local notation "Mtx" => residualSublineShiftMatrix G (fun _ ↦ 0) basis
local notation "Coord" i => MvPolynomial {j : ι // j ≠ i} A
local notation "B" i => InvariantLineChartRing (Mtx) i
local notation "𝒜" => homogeneousSubmodule ι A

private def fixedLargerProjectiveChartQuotient (i : ι) :
    (Coord i) →+* (B i) :=
  Ideal.Quotient.mk _

local notation "q" => fixedLargerProjectiveChartQuotient A G basis
local notation "mkq" i => Spec.map (CommRingCat.ofHom (q i))
local notation "b" => projectiveStandardChartInclusion A

private def fixedLargerProjectiveOnChart (i : ι) :
    Spec (CommRingCat.of (B i)) ⟶ Proj 𝒜 := (mkq i) ≫ b i

local notation "F" => fixedLargerProjectiveOnChart A G basis

variable {T : Type u} [CommRing T] [Algebra A T]

private theorem fixedLargerProjectiveOnChart_comp (i : ι) (g : (B i) →ₐ[A] T) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ F i =
      projectivePointOfNormalizedVector A i
        (fun k ↦ g (q i (invariantLineChartCoordinate (R := A) i k))) := by
  rw [fixedLargerProjectiveOnChart, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    projectivePointOfNormalizedVector]
  refine congrArg (fun r : (Coord i) →+* T ↦ Spec.map (CommRingCat.ofHom r) ≫ b i) ?_
  have he : g.comp (Ideal.Quotient.mkₐ A _) =
      aeval (fun k : {j : ι // j ≠ i} ↦ g (q i (invariantLineChartCoordinate (R := A) i k.val))) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp [invariantLineChartCoordinate, k.property, fixedLargerProjectiveChartQuotient]
  exact congrArg AlgHom.toRingHom he

variable [Algebra S T] [IsScalarTower S A T]

private theorem fixedLargerProjectiveOnChart_eq_of_factor (i j : ι)
    (z : FixedLargerNestedPoint S A G T)
    (v : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (B i)))
    (w : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (B j)))
    (hv : v ≫ f i = z.val) (hw : w ≫ f j = z.val) :
    v ≫ F i = w ≫ F j := by
  let E := fixedLargerNestedPointEquivSubfamily S A G T
  let L := invariantResidualCoordinateLine G basis (E z)
  let g := factorChartAlgHom S A G basis T i z v hv
  let h := factorChartAlgHom S A G basis T j z w hw
  have hgMap : Spec.map (CommRingCat.ofHom g.toRingHom) = v :=
    factorChartAlgHom_map S A G basis T i z v hv
  have hhMap : Spec.map (CommRingCat.ofHom h.toRingHom) = w :=
    factorChartAlgHom_map S A G basis T j z w hw
  have span_eq (k : ι) (a : (B k) →ₐ[A] T)
      (ha : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ f k = z.val) :
      L.line = Submodule.span T {fun l ↦ a (q k (invariantLineChartCoordinate (R := A) k l))} := by
    let e := fixedLargerInvariantChartPointEquiv S A G basis T k
    have hm := fixedLargerInvariantChartMap_comp S A G basis T k a
    have hz : z = (e.symm a).val := Subtype.ext (ha.symm.trans hm)
    have hE : E z = ((invariantResidualChartPointEquiv G basis T k).symm a).val :=
      (congrArg E hz).trans (E.apply_symm_apply _)
    change (invariantResidualCoordinateLine G basis (E z)).line = _
    rw [hE]
    exact invariantResidualChartPointEquiv_symm_line G basis k a
  rw [← hgMap, ← hhMap, fixedLargerProjectiveOnChart_comp, fixedLargerProjectiveOnChart_comp]
  apply projectivePointOfNormalizedVector_eq_of_span_eq
  · simp [invariantLineChartCoordinate, fixedLargerProjectiveChartQuotient]
  · simp [invariantLineChartCoordinate, fixedLargerProjectiveChartQuotient]
  · exact (span_eq i g (hgMap.symm ▸ hv)).symm.trans (span_eq j h (hhMap.symm ▸ hw))

omit [Algebra S T] [IsScalarTower S A T] [Algebra A T] in
private theorem fixedLargerProjectiveOnChart_overlap (i j : ι) :
    pullback.fst (f i) (f j) ≫ F i = pullback.snd (f i) (f j) ≫ F j := by
  let W := (pullback (f i) (f j)).affineOpenCover
  apply W.openCover.hom_ext
  intro k
  let v := W.f k ≫ pullback.fst (f i) (f j)
  let w := W.f k ≫ pullback.snd (f i) (f j)
  let r : A →+* W.X k := (Spec.preimage ((v ≫ f i) ≫ p)).hom
  let : Algebra A (W.X k) := r.toAlgebra
  let : Algebra S (W.X k) := (r.comp (algebraMap S A)).toAlgebra
  let : IsScalarTower S A (W.X k) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let z : FixedLargerNestedPoint S A G (W.X k) := ⟨v ≫ f i, (Spec.map_preimage _).symm⟩
  have hw : w ≫ f j = z.val := by
    change (W.f k ≫ pullback.snd _ _) ≫ f j = (W.f k ≫ pullback.fst _ _) ≫ f i
    rw [Category.assoc, Category.assoc, pullback.condition]
  change W.f k ≫ (pullback.fst (f i) (f j) ≫ F i) =
    W.f k ≫ (pullback.snd (f i) (f j) ≫ F j)
  simpa only [Category.assoc, v, w] using
    fixedLargerProjectiveOnChart_eq_of_factor S A G basis i j z v w rfl hw

/-- An actual contained family determines a line in the projective space of
the larger family's coordinate algebra. -/
def fixedLargerNestedToProjective : Y ⟶ Proj 𝒜 :=
  (U).glueMorphisms (fun i ↦ F i) (fixedLargerProjectiveOnChart_overlap S A G basis)

@[reassoc]
theorem fixedLargerInvariantChartMap_comp_toProjective (i : ι) :
    f i ≫ fixedLargerNestedToProjective S A G basis = F i :=
  (U).ι_glueMorphisms (fun i ↦ F i) (fixedLargerProjectiveOnChart_overlap S A G basis) i

@[reassoc]
theorem fixedLargerNestedToProjective_overBase :
    fixedLargerNestedToProjective S A G basis ≫ polynomialProjectiveToBase (ι := ι) = p := by
  apply (U).hom_ext
  intro i
  change f i ≫ _ = f i ≫ p
  rw [fixedLargerInvariantChartMap_comp_toProjective_assoc, fixedLargerProjectiveOnChart,
    Category.assoc, projectiveStandardChartInclusion_overBase,
    fixedLargerInvariantChartMap_overBase, Spec.algebraMap, Spec.algebraMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

private theorem fixedLargerInvariantChart_preimage (j i : ι) :
    f j ⁻¹ᵁ (f i).opensRange =
      PrimeSpectrum.basicOpen (q j (invariantLineChartCoordinate (R := A) j i)) := by
  let a : FixedLargerNestedPoint S A G (B j) :=
    ((fixedLargerInvariantChartPointEquiv S A G basis (B j) j).symm (AlgHom.id A (B j))).val
  let e := fixedLargerInvariantChartPullbackIso S A G basis i a
  rw [← Scheme.Hom.opensRange_pullbackSnd]
  change (pullback.snd (f i) a.val).opensRange = _
  have hRange : (pullback.snd (f i) a.val).opensRange =
      fixedLargerInvariantChartLocus S A G basis i a := by
    apply TopologicalSpace.Opens.ext
    change Set.range (pullback.snd (f i) a.val) = _
    rw [← e.property]
    change Set.range ((fixedLargerInvariantChartLocus S A G basis i a).ι ∘ e.val.hom) = _
    have hSurj : Function.Surjective e.val.hom := e.val.hom.homeomorph.surjective
    rw [Set.range_comp, Set.range_eq_univ.mpr hSurj, Set.image_univ]
    exact congrArg SetLike.coe (Scheme.Opens.opensRange_ι _)
  rw [hRange]
  let E := fixedLargerNestedPointEquivSubfamily S A G (B j)
  have ha : E a = ((invariantResidualChartPointEquiv G basis (B j) j).symm (AlgHom.id A (B j))).val :=
    E.apply_symm_apply _
  change lineCoordinateOpen (invariantResidualCoordinateLine G basis (E a)).line i = _
  rw [ha, invariantResidualChartPointEquiv_symm_line G basis j (AlgHom.id A (B j)),
    lineCoordinateOpen_span]
  rfl

private theorem fixedLargerProjectiveChart_preimage (j i : ι) :
    F j ⁻¹ᵁ (b i).opensRange =
      PrimeSpectrum.basicOpen (q j (invariantLineChartCoordinate (R := A) j i)) := by
  rw [fixedLargerProjectiveOnChart, Scheme.Hom.comp_preimage, projectiveStandardChartInclusion_opensRange]
  by_cases h : i = j
  · subst i
    rw [← projectiveStandardChartInclusion_opensRange, Scheme.Hom.preimage_opensRange, Scheme.Hom.preimage_top]
    simp [invariantLineChartCoordinate]
  · rw [projectiveStandardChartInclusion_preimage A j ⟨i, h⟩, SpecMap_preimage_basicOpen]
    simp only [invariantLineChartCoordinate, dite_eq_right h, CommRingCat.hom_ofHom]

private theorem fixedLargerNestedToProjective_preimage (i : ι) :
    fixedLargerNestedToProjective S A G basis ⁻¹ᵁ (b i).opensRange = (f i).opensRange := by
  ext x
  obtain ⟨j, z, rfl⟩ := fixedLargerInvariantChartMap_jointlySurjective S A G basis x
  change z ∈ f j ⁻¹ᵁ (fixedLargerNestedToProjective S A G basis ⁻¹ᵁ (b i).opensRange) ↔
    z ∈ f j ⁻¹ᵁ (f i).opensRange
  rw [← Scheme.Hom.comp_preimage, fixedLargerInvariantChartMap_comp_toProjective,
    fixedLargerProjectiveChart_preimage, fixedLargerInvariantChart_preimage]

omit [Fintype ι] in
private def fixedLargerPolynomialProjectiveCover : (Proj 𝒜).OpenCover := by
  refine Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) ι
    (fun i ↦ Spec (CommRingCat.of (Coord i))) b ?_ (fun _ ↦ inferInstance)
  intro x
  have hx : x ∈ ⨆ i : ι, Proj.basicOpen 𝒜 (X i) := by
    rw [iSup_projectiveStandardBasicOpen]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  rw [← projectiveStandardChartInclusion_opensRange A i] at hi
  exact ⟨i, hi⟩

/-- The actual polynomial projective spectrum is smooth over its
coefficient ring, by the polynomial charts. -/
instance polynomialProjectiveToBase_smooth :
    Smooth (polynomialProjectiveToBase (K := A) (ι := ι)) := by
  let W := fixedLargerPolynomialProjectiveCover (ι := ι) A
  let : ∀ i, IsAffine (W.X i) := fun i ↦
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (Coord i))))
  apply HasRingHomProperty.of_source_openCover (P := @Smooth) W
  intro i
  have hChart : Smooth (W.f i ≫ polynomialProjectiveToBase (K := A) (ι := ι)) := by
    change Smooth (b i ≫ polynomialProjectiveToBase (K := A) (ι := ι))
    rw [projectiveStandardChartInclusion_overBase, Spec.algebraMap, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr (inferInstance : Algebra.Smooth A (Coord i))
  exact (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp hChart

/-- The consecutive nested incidence over an affine family with a chosen
basis is a closed subscheme of the associated projective space. -/
instance fixedLargerNestedToProjective_isClosedImmersion :
    IsClosedImmersion (fixedLargerNestedToProjective S A G basis) := by
  let g := fixedLargerNestedToProjective S A G basis
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion)
    (fixedLargerPolynomialProjectiveCover (ι := ι) A)).mpr
  intro i
  change ι at i
  have h : f i ≫ g = (mkq i) ≫ b i :=
    fixedLargerInvariantChartMap_comp_toProjective S A G basis i
  have hpb := IsOpenImmersion.isPullback (mkq i) (f i) (b i) g h
    (fixedLargerNestedToProjective_preimage S A G basis i)
  let e := hpb.isoPullback ≪≫ pullbackSymmetry (b i) g
  change IsClosedImmersion (pullback.snd g (b i))
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion e.hom]
  have he : e.hom ≫ pullback.snd g (b i) = mkq i := by
    unfold e
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd, hpb.isoPullback_hom_fst]
  rw [he]
  exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

end QtSelection.Geometry.MonomialChart.Atlas
