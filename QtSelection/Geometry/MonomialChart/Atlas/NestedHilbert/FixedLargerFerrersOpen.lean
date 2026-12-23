import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedLargerAffine
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.Smooth

/-!
# Fixed larger incidence over a Ferrers chart

The universal family on the larger Ferrers chart classifies its open inclusion
into the Hilbert scheme. The fixed-larger incidence for that family is the
corresponding open of the ordinary consecutive nested Hilbert scheme.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart Representable

universe u


variable (S : Type u) [CommRing S] {n : ℕ} (E : FerrersIndex.{u} (n + 1))

local notation "A" => CoordinateRing S (ferrersWords E)
local notation "f" => nestedHilbertSecondProjection S n (n + 1)
local notation "i" => ferrersChartInclusion S (Nat.succ_pos n) E

/-- The larger universal family over its own Ferrers coefficient ring. -/
def ferrersLargerUniversalFamily : AffineFamily PlaneVar A (n + 1) :=
  chartAffineFamily (AlgHom.id S A) (by simp)

local notation "G" => ferrersLargerUniversalFamily S E
local notation "Y" => fixedLargerNested S A G
local notation "p" => fixedLargerNestedToBase S A G
local notation "j" => fixedLargerNestedToNested S A G
private abbrev universalClassifying : Spec (CommRingCat.of A) ⟶ hilbertScheme S (n + 1) :=
  ((hilbertFamilyNaturalIso S (n + 1)).hom.app (CommAlgCat.of S A) (G)).val

local notation "x" => universalClassifying S E

/-- The larger universal family classifies the Ferrers open immersion. -/
theorem ferrersLargerUniversalFamily_classifying : x = i := by
  change familyToFerrers (Nat.succ_pos n) (chartAffineFamily (AlgHom.id S A) (by simp)) = _
  rw [chartAffineFamily_toFerrers]
  rw [show CommRingCat.ofHom (AlgHom.id S A).toRingHom = 𝟙 (CommRingCat.of A) from rfl,
    Spec.map_id, Category.id_comp]

/-- The ordinary nested open cut out by the larger Ferrers basis condition. -/
def ferrersLargerNestedOpen : (nestedHilbertScheme S n (n + 1)).Opens :=
  f ⁻¹ᵁ (i).opensRange

local notation "U" => ferrersLargerNestedOpen S E

private instance largerUniversalClassifying_isOpenImmersion : IsOpenImmersion x := by
  rw [ferrersLargerUniversalFamily_classifying]
  infer_instance

instance fixedLargerNestedToNested_ferrers_isOpenImmersion : IsOpenImmersion j := by
  change IsOpenImmersion (pullback.snd x f)
  infer_instance

theorem fixedLargerNestedToNested_ferrers_opensRange : (j).opensRange = U := by
  change (pullback.snd x f).opensRange = f ⁻¹ᵁ (i).opensRange
  rw [Scheme.Hom.opensRange_pullbackSnd]
  congr 1
  apply TopologicalSpace.Opens.ext
  rw [Scheme.Hom.coe_opensRange, Scheme.Hom.coe_opensRange,
    ferrersLargerUniversalFamily_classifying S E]

/-- The fixed-larger incidence is the ordinary nested open over the larger chart. -/
def fixedLargerNestedFerrersOpenIso : Y ≅ (U).toScheme :=
  IsOpenImmersion.isoOfRangeEq j (U).ι (by
    rw [Scheme.Opens.range_ι]
    exact congrArg (fun V : (nestedHilbertScheme S n (n + 1)).Opens ↦ V.carrier)
      (fixedLargerNestedToNested_ferrers_opensRange S E))

@[reassoc (attr := simp)]
theorem fixedLargerNestedFerrersOpenIso_hom_ι :
    (fixedLargerNestedFerrersOpenIso S E).hom ≫ (U).ι = j :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

@[reassoc (attr := simp)]
theorem fixedLargerNestedFerrersOpenIso_inv_toNested :
    (fixedLargerNestedFerrersOpenIso S E).inv ≫ j = (U).ι :=
  IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _

/-- The projection of the incidence maps to the larger chart by the
ordinary second projection. -/
@[reassoc]
theorem fixedLargerNestedToBase_comp_ferrersChartInclusion :
    p ≫ i = j ≫ f := by
  rw [← ferrersLargerUniversalFamily_classifying S E]
  exact pullback.condition

/-- The second projection on the nested open, with codomain the chart. -/
def ferrersLargerNestedOpenToChart : (U).toScheme ⟶ Spec (CommRingCat.of A) :=
  IsOpenImmersion.lift i ((U).ι ≫ f) (by
    rintro _ ⟨z, rfl⟩
    exact z.property)

@[reassoc (attr := simp)]
theorem ferrersLargerNestedOpenToChart_comp_inclusion :
    ferrersLargerNestedOpenToChart S E ≫ i = (U).ι ≫ f :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
theorem fixedLargerNestedFerrersOpenIso_hom_toChart :
    (fixedLargerNestedFerrersOpenIso S E).hom ≫ ferrersLargerNestedOpenToChart S E = p := by
  apply (cancel_mono i).mp
  rw [Category.assoc, ferrersLargerNestedOpenToChart_comp_inclusion,
    fixedLargerNestedFerrersOpenIso_hom_ι_assoc,
    fixedLargerNestedToBase_comp_ferrersChartInclusion]

/-- The structure map of the restricted ordinary nested Hilbert scheme. -/
abbrev ferrersLargerNestedOpenToCoefficientBase : (U).toScheme ⟶ Spec (CommRingCat.of S) :=
  (U).ι ≫ nestedHilbertToBase S n (n + 1)

/-- The structure map of the fixed-larger incidence over the coefficient base. -/
abbrev ferrersFixedLargerNestedToCoefficientBase : Y ⟶ Spec (CommRingCat.of S) :=
  p ≫ Spec.algebraMap S A

theorem ferrersFixedLargerNestedToCoefficientBase_eq :
    ferrersFixedLargerNestedToCoefficientBase S E = j ≫ nestedHilbertToBase S n (n + 1) := by
  have h := ((hilbertFamilyNaturalIso S (n + 1)).hom.app (CommAlgCat.of S A) G).property
  change (x) ≫ hilbertToBase S (n + 1) = Spec.algebraMap S A at h
  change p ≫ Spec.algebraMap S A = _
  rw [← h, ← Category.assoc, pullback.condition, Category.assoc,
    nestedHilbertToBase_eq_second]
  rfl

@[reassoc (attr := simp)]
theorem fixedLargerNestedFerrersOpenIso_hom_toCoefficientBase :
    (fixedLargerNestedFerrersOpenIso S E).hom ≫ ferrersLargerNestedOpenToCoefficientBase S E =
      ferrersFixedLargerNestedToCoefficientBase S E := by
  rw [ferrersFixedLargerNestedToCoefficientBase_eq]
  exact fixedLargerNestedFerrersOpenIso_hom_ι_assoc S E _

variable [Algebra ℚ S]

instance ferrersLargerNestedOpenToCoefficientBase_smooth :
    Smooth (ferrersLargerNestedOpenToCoefficientBase S E) := by
  infer_instance

instance ferrersFixedLargerNestedToCoefficientBase_smooth :
    Smooth (ferrersFixedLargerNestedToCoefficientBase S E) := by
  rw [ferrersFixedLargerNestedToCoefficientBase_eq]
  infer_instance

end QtSelection.Geometry.MonomialChart.Atlas
