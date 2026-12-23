import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.CompatibleChartOverlapCoefficients

/-!
# The common affine Ferrers chart as an actual open subscheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option quotPrecheck false

variable (S : Type u) [CommRing S] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)
  (D' : FerrersIndex.{u} n) (E' : FerrersIndex.{u} m) (hn : 0 < n) (hm : 0 < m)

local notation "R" => nestedChartRing S D E
local notation "T" => nestedChartOverlapRing S D E D' E'
local notation "a" => Spec.algebraMap R T
local notation "j" => nestedChartToGlobal S D E hn hm
local notation "j'" => nestedChartToGlobal S D' E' hn hm
local notation "U" => (j).opensRange ⊓ (j').opensRange

local instance : IsOpenImmersion a :=
  Scheme.isOpenImmersion_SpecMap_localizationAway («R» := CommRingCat.of R)
    (nestedChartOverlapDeterminant S D E D' E')

/-- The standard localization maps onto the full intersection of the
two nested Ferrers chart opens. -/
theorem nestedChartOverlap_opensRange : (a ≫ j).opensRange = U := by
  have h : (a).opensRange = (j) ⁻¹ᵁ (j').opensRange :=
    (Scheme.Hom.opensRange_localizationAway («R» := CommRingCat.of R)
      (nestedChartOverlapDeterminant S D E D' E')).trans
      (nestedChart_preimage_opensRange S D E hn hm D' E').symm
  rw [Scheme.Hom.opensRange_comp, h, Scheme.Hom.image_preimage_eq_opensRange_inf]

/-- The intersection of any two nested Ferrers chart opens is affine. -/
theorem nestedChartOverlap_isAffineOpen : IsAffineOpen U := by
  rw [← nestedChartOverlap_opensRange S D E D' E' hn hm]
  exact isAffineOpen_opensRange (a ≫ j)

/-- The actual common open subscheme is the spectrum of the coordinate localization. -/
def nestedChartOverlapIso : Spec (CommRingCat.of T) ≅ (U).toScheme :=
  (a ≫ j).isoOpensRange ≪≫ eqToIso
    (congrArg Scheme.Opens.toScheme (nestedChartOverlap_opensRange S D E D' E' hn hm))

private theorem openInclusion_eqToHom {X : Scheme.{u}} {I J : X.Opens} (h : I = J) :
    eqToHom (congrArg Scheme.Opens.toScheme h) ≫ J.ι = I.ι := by
  subst J
  simp

/-- The identification of the common affine open respects its inclusion into the incidence. -/
@[reassoc]
theorem nestedChartOverlapIso_hom_ι :
    (nestedChartOverlapIso S D E D' E' hn hm).hom ≫ (U).ι = a ≫ j := by
  change ((a ≫ j).isoOpensRange.hom ≫ eqToHom
    (congrArg Scheme.Opens.toScheme (nestedChartOverlap_opensRange S D E D' E' hn hm))) ≫ (U).ι = a ≫ j
  rw [Category.assoc, openInclusion_eqToHom (nestedChartOverlap_opensRange S D E D' E' hn hm)]
  exact Scheme.Hom.isoOpensRange_hom_ι (a ≫ j)

end QtSelection.Geometry.MonomialChart.Atlas
