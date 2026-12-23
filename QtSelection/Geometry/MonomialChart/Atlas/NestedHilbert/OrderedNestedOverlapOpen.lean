import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.CompatibleChartOverlapAffine
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedChartCanonicalPushforward
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapSource

/-!
# The actual open of the common ordered Ferrers spectrum
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character Representable

universe u

set_option quotPrecheck false

section Coefficients

set_option hygiene false
local notation "B" => CoordinateRing S (ferrersWords D)
local notation "F[" Q "]" => orderedChartFiberRing S D Q
local notation "i" => ferrersChartInclusion S hn D
local notation "p" => isospectralToHilbert S hn
local notation "s[" Q "]" => Spec.algebraMap B Q
local notation "b[" Q "]" => Spec.algebraMap Q (F[Q])
local notation "c[" Q "]" => (isospectralChartFiberCoordinateIso S D Q hn).inv ≫ pullback.snd _ _
set_option hygiene true

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}
  (D : FerrersIndex.{u} n) (hn : 0 < n)
  (R T : Type u) [CommRing R] [CommRing T]
  [Algebra (CoordinateRing S (ferrersWords D)) R]
  [Algebra (CoordinateRing S (ferrersWords D)) T]

private theorem orderedOverlapFiberPullback (Q : Type u) [CommRing Q] [Algebra B Q] :
    IsPullback b[Q] c[Q] (s[Q] ≫ i) p := by
  apply (IsPullback.of_hasPullback (s[Q] ≫ i) p).of_iso'
    (isospectralChartFiberCoordinateIso S D Q hn).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simpa only [Iso.symm_hom, Iso.refl_hom, Category.comp_id] using
      isospectralChartFiberCoordinateIso_inv_fst S D Q hn
  · simp
  · simp
  · simp

include hn in
/-- Changing coefficients of an ordered Ferrers fibre is the actual
scheme pullback along the change of affine base. -/
theorem orderedChartFiberCoefficient_isPullback (f : R →ₐ[B] T) :
    IsPullback b[T]
      (Spec.map (CommRingCat.ofHom (orderedChartFiberCoefficientHom S D R T f).toRingHom))
      (Spec.map (CommRingCat.ofHom f.toRingHom)) b[R] := by
  let f₀ := Spec.map (CommRingCat.ofHom f.toRingHom)
  let f₁ := Spec.map (CommRingCat.ofHom (orderedChartFiberCoefficientHom S D R T f).toRingHom)
  have hf : f₀ ≫ s[R] = s[T] := spec_algHom_comp_algebraMap f
  have H : IsPullback b[T] (f₁ ≫ c[R]) (f₀ ≫ s[R] ≫ i) p := by
    rw [isospectralChartFiberCoordinateIso_inv_snd_naturality S D hn R T f, ← Category.assoc, hf]
    exact orderedOverlapFiberPullback S D hn T
  exact H.of_bot (orderedChartFiberCoefficientHom_specMap_algebraMap S D R T f).symm
    (orderedOverlapFiberPullback S D hn R)

end Coefficients

section Overlap

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "R" => nestedChartRing K D E
local notation "R'" => nestedChartRing K D' E'
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "A'" => nestedOrderedChartTensorRing K D' E'

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapFirstSmallerAlgebra
  orderedNestedOverlapSecondSmallerAlgebra

local notation "A₁" => orderedChartFiberRing K D T
local notation "A₂" => orderedChartFiberRing K D' T
local notation "b₁" => Spec.algebraMap T A₁
local notation "b₂" => Spec.algebraMap T A₂
local notation "a" => Spec.algebraMap R T
local notation "a'" => nestedChartOverlapSecondInclusion K D E D' E' hn hm
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "j'" => nestedChartToGlobal K D' E' hn hm
local notation "c" => orderedNestedTensorChartInclusion K k D E
local notation "c'" => orderedNestedTensorChartInclusion K k D' E'
local notation "p" => orderedNestedFirstToNested K k
local notation "f" => orderedNestedOverlapFirstCoeffOverSmaller K k D E D' E'
local notation "g" => orderedNestedOverlapSecondCoeffOverSmaller K k D E D' E'
local notation "fᵒ" => Spec.map (CommRingCat.ofHom (orderedChartFiberCoefficientHom K D R T (f)).toRingHom)
local notation "gᵒ" => Spec.map (CommRingCat.ofHom (orderedChartFiberCoefficientHom K D' R' T (g)).toRingHom)
local notation "H" => orderedNestedOverlapSmaller_classifying_eq K k D D' E E'
local notation "t" => Spec.map (CommRingCat.ofHom (orderedChartFiberOverlapEquiv K D D' hn T (H)).toRingHom)

omit [IsAlgClosed K] [Flat (isospectralToHilbert K hn)] in
/-- The ordered overlap is obtained from the first tensor chart by the
ordinary Ferrers localization. -/
theorem orderedNestedOverlapFirstCoefficient_isPullback :
    IsPullback b₁ fᵒ a (Spec.algebraMap R A) :=
  orderedChartFiberCoefficient_isPullback K D hn R T f

omit [IsAlgClosed K] [Flat (isospectralToHilbert K hn)] in
/-- The other ordered tensor chart gives the same kind of coefficient
pullback over the second map from the common affine open. -/
theorem orderedNestedOverlapSecondCoefficient_isPullback :
    IsPullback b₂ gᵒ a' (Spec.algebraMap R' A') := by
  rw [← nestedChartOverlapSecondCoeffHom_specMap K D E D' E' hn hm]
  exact orderedChartFiberCoefficient_isPullback K D' hn R' T g

/-- The actual inclusion of the ordered affine overlap into the ordered
nested Hilbert incidence. -/
def orderedNestedOverlapInclusion : Spec (CommRingCat.of A₁) ⟶ orderedNestedFirstScheme K k :=
  fᵒ ≫ c

local notation "d" => orderedNestedOverlapInclusion K k D E D' E'

/-- The ordered affine overlap is the base change of the full common
Ferrers open along the ordered forgetful morphism. -/
theorem orderedNestedOverlapInclusion_isPullback : IsPullback b₁ d (a ≫ j) p :=
  (orderedNestedOverlapFirstCoefficient_isPullback K k D E D' E').paste_vert
    (orderedNestedTensorChart_isPullback K k D E)

instance orderedNestedOverlapInclusion_isOpenImmersion : IsOpenImmersion d := by
  let : IsOpenImmersion a := Scheme.isOpenImmersion_SpecMap_localizationAway
    («R» := CommRingCat.of R) (nestedChartOverlapDeterminant K D E D' E')
  rw [← (orderedNestedOverlapInclusion_isPullback K k D E D' E').isoPullback_hom_snd]
  infer_instance

/-- The actual ordered affine overlap maps onto the inverse image of the
entire intersection of the two ordinary Ferrers charts. -/
theorem orderedNestedOverlapInclusion_opensRange :
    (d).opensRange = p ⁻¹ᵁ ((j).opensRange ⊓ (j').opensRange) := by
  rw [← nestedChartOverlap_opensRange K D E D' E' hn hm]
  simpa only [TopologicalSpace.Opens.map_top, Scheme.Hom.image_top_eq_opensRange] using
    IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
      (orderedNestedOverlapInclusion_isPullback K k D E D' E') (⊤ : (Spec (CommRingCat.of T)).Opens)

/-- In the second chart, the actual ordered overlap inclusion uses the
transition isomorphism of the ordered affine fibre algebras. -/
theorem orderedNestedOverlapInclusion_factor_second : d = t ≫ gᵒ ≫ c' :=
  orderedNestedTensorChartInclusion_overlap K k D E D' E'

end Overlap

end QtSelection.Geometry.MonomialChart.Atlas
