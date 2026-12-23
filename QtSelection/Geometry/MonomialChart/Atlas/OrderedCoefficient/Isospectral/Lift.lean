import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral

/-!
# Lifting compatible maps to the isospectral Hilbert scheme

Over a rational algebra, equality of the characteristic coefficient maps
ensures compatibility over the symmetric product. A reduced source then
lifts uniquely to the reduced fibre product.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ} (hn : 0 < n)

@[reassoc]
theorem isospectralToHilbert_comp_ferrersCycleMap :
    isospectralToHilbert S hn ≫ ferrersCycleMap S hn =
      isospectralToOrderedPoints S hn ≫ orderedCycleMap S n := by
  rw [← ferrersHilbertChow_comp_symmetricCycleMap, ← orderedToSymmetricPointSpace_comp_symmetricCycleMap]
  simp only [isospectralToHilbert, isospectralToOrderedPoints, Category.assoc,
    pullback.condition_assoc]

/-- Compatible maps from a reduced scheme determine a map to the isospectral scheme. -/
def isospectralLift {T : Scheme.{u}} [IsReduced T]
    (f : T ⟶ ferrersScheme S hn) (g : T ⟶ orderedPointSpace S n)
    (h : f ≫ ferrersCycleMap S hn = g ≫ orderedCycleMap S n) :
    T ⟶ isospectralHilbertScheme S hn := by
  let : IsClosedImmersion (symmetricCycleMap S n) := symmetricCycleMap_isClosedImmersion S n
  have compat : f ≫ ferrersHilbertChow S hn = g ≫ orderedToSymmetricPointSpace S n := by
    apply (cancel_mono (symmetricCycleMap S n)).mp
    simpa only [Category.assoc, ferrersHilbertChow_comp_symmetricCycleMap,
      orderedToSymmetricPointSpace_comp_symmetricCycleMap] using h
  exact liftToSchemeReduction (pullback.lift f g compat)

@[reassoc (attr := simp)]
theorem isospectralLift_toHilbert {T : Scheme.{u}} [IsReduced T]
    (f : T ⟶ ferrersScheme S hn) (g : T ⟶ orderedPointSpace S n)
    (h : f ≫ ferrersCycleMap S hn = g ≫ orderedCycleMap S n) :
    isospectralLift S hn f g h ≫ isospectralToHilbert S hn = f := by
  simp [isospectralLift]

@[reassoc (attr := simp)]
theorem isospectralLift_toOrderedPoints {T : Scheme.{u}} [IsReduced T]
    (f : T ⟶ ferrersScheme S hn) (g : T ⟶ orderedPointSpace S n)
    (h : f ≫ ferrersCycleMap S hn = g ≫ orderedCycleMap S n) :
    isospectralLift S hn f g h ≫ isospectralToOrderedPoints S hn = g := by
  simp [isospectralLift]

/-- The Hilbert and ordered point maps jointly determine a morphism to the isospectral scheme. -/
theorem isospectral_hom_ext {T : Scheme.{u}} {x y : T ⟶ isospectralHilbertScheme S hn}
    (hH : x ≫ isospectralToHilbert S hn = y ≫ isospectralToHilbert S hn)
    (hP : x ≫ isospectralToOrderedPoints S hn = y ≫ isospectralToOrderedPoints S hn) : x = y := by
  apply (cancel_mono (schemeReductionι
    (pullback (ferrersHilbertChow S hn) (orderedToSymmetricPointSpace S n)))).mp
  apply pullback.hom_ext
  · simpa only [Category.assoc] using hH
  · simpa only [Category.assoc] using hP

/-- Over a field, the geometric and coefficient constructions give the same compatible lifts. -/
theorem isospectralFieldLift_iff {K : Type u} [Field K] [Algebra S K]
    (f : Spec (CommRingCat.of K) ⟶ ferrersScheme S hn) (p : OrderedLabel.{u} n → K × K) :
    (∃ q : Spec (CommRingCat.of K) ⟶ isospectralHilbertScheme S hn,
      q ≫ isospectralToHilbert S hn = f ∧ q ≫ isospectralToOrderedPoints S hn = orderedPointOf S p) ↔
      HasOrderedCoefficientLift S hn f p := by
  let e := isospectralHilbertSchemeIso S hn
  rw [← reducedOrderedLift_iff S hn f p]
  constructor
  · rintro ⟨q, hH, hP⟩
    have invH : e.inv ≫ reducedOrderedToHilbert S hn = isospectralToHilbert S hn := by
      rw [← isospectralHilbertSchemeIso_hom_toHilbert, Iso.inv_hom_id_assoc]
    have invP : e.inv ≫ reducedOrderedToPoints S hn = isospectralToOrderedPoints S hn := by
      rw [← isospectralHilbertSchemeIso_hom_toPoints, Iso.inv_hom_id_assoc]
    exact ⟨q ≫ e.inv, by simpa only [Category.assoc, invH] using hH,
      by simpa only [Category.assoc, invP] using hP⟩
  · rintro ⟨q, hH, hP⟩
    exact ⟨q ≫ e.hom,
      by simpa only [Category.assoc, e, isospectralHilbertSchemeIso_hom_toHilbert] using hH,
      by simpa only [Category.assoc, e, isospectralHilbertSchemeIso_hom_toPoints] using hP⟩

end QtSelection.Geometry.MonomialChart.Atlas
