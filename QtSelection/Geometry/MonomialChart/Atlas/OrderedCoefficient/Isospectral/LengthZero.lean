import QtSelection.Geometry.MonomialChart.Atlas.Hilbert
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral

/-!
# The length-zero isospectral Hilbert scheme

The empty ordered configuration and its symmetric quotient both have
coordinate ring `S`. The length-zero reduced Hilbert–Chow pullback is
therefore the reduction of `Spec S`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S]

private abbrev orderedZeroRingEquiv : OrderedCoordinateRing S 0 ≃+* S :=
  MvPolynomial.isEmptyRingEquiv S (OrderedLabel.{u} 0 × Bool)

private theorem orderedZero_C (p : OrderedCoordinateRing S 0) :
    MvPolynomial.C (orderedZeroRingEquiv S p) = p := by
  rw [← MvPolynomial.isEmptyRingEquiv_symm_apply]
  exact (orderedZeroRingEquiv S).symm_apply_apply p

private def symmetricZeroRingEquiv : S ≃+* orderedInvariantSubalgebra S 0 :=
  RingEquiv.ofBijective (algebraMap S (orderedInvariantSubalgebra S 0)) (by
    constructor
    · intro a b h
      exact MvPolynomial.C_injective (OrderedLabel.{u} 0 × Bool) S (congrArg Subtype.val h)
    · intro p
      exact ⟨orderedZeroRingEquiv S p.val, Subtype.ext (orderedZero_C S p.val)⟩)

instance symmetricPointToBase_zero_isIso : IsIso (symmetricPointToBase S 0) := by
  change IsIso (Spec.map (symmetricZeroRingEquiv S).toCommRingCatIso.hom)
  infer_instance

private def orderedInvariantInclusionZeroEquiv :
    orderedInvariantSubalgebra S 0 ≃+* OrderedCoordinateRing S 0 :=
  RingEquiv.ofBijective (orderedInvariantSubalgebra S 0).val.toRingHom
    ⟨Subtype.val_injective, fun p ↦ ⟨algebraMap S (orderedInvariantSubalgebra S 0)
      (orderedZeroRingEquiv S p), orderedZero_C S p⟩⟩

instance orderedToSymmetricPointSpace_zero_isIso : IsIso (orderedToSymmetricPointSpace S 0) := by
  change IsIso (Spec.map (orderedInvariantInclusionZeroEquiv S).toCommRingCatIso.hom)
  infer_instance

/-- Hilbert–Chow in length zero takes the empty family to the empty cycle. -/
def emptyHilbertChow : hilbertScheme S 0 ⟶ symmetricPointSpace S 0 :=
  inv (symmetricPointToBase S 0)

@[reassoc (attr := simp)]
theorem emptyHilbertChow_comp_toBase :
    emptyHilbertChow S ≫ symmetricPointToBase S 0 = hilbertToBase S 0 :=
  IsIso.inv_hom_id _

/-- In length zero the isospectral Hilbert scheme is still the actual reduced Hilbert–Chow pullback. -/
abbrev isospectralHilbertSchemeZero : Scheme.{u} :=
  schemeReduction (pullback (emptyHilbertChow S) (orderedToSymmetricPointSpace S 0))

/-- The Hilbert projection of the length-zero reduced pullback. -/
abbrev isospectralToHilbertZero : isospectralHilbertSchemeZero S ⟶ hilbertScheme S 0 :=
  schemeReductionι _ ≫ pullback.fst (emptyHilbertChow S) (orderedToSymmetricPointSpace S 0)

/-- The ordered-point projection of the length-zero reduced pullback. -/
abbrev isospectralToOrderedPointsZero : isospectralHilbertSchemeZero S ⟶ orderedPointSpace S 0 :=
  schemeReductionι _ ≫ pullback.snd (emptyHilbertChow S) (orderedToSymmetricPointSpace S 0)

private abbrev emptyPullbackIso :
    pullback (emptyHilbertChow S) (orderedToSymmetricPointSpace S 0) ≅ Spec (CommRingCat.of S) :=
  asIso (pullback.fst (emptyHilbertChow S) (orderedToSymmetricPointSpace S 0))

private def reductionOfReducedSpecIso [IsReduced S] :
    schemeReduction (Spec (CommRingCat.of S)) ≅ Spec (CommRingCat.of S) where
  hom := schemeReductionι _
  inv := liftToSchemeReduction (𝟙 _)
  hom_inv_id := by
    apply (cancel_mono (schemeReductionι (Spec (CommRingCat.of S)))).mp
    simp only [Category.assoc, liftToSchemeReduction_comp, Category.comp_id, Category.id_comp]
  inv_hom_id := liftToSchemeReduction_comp _

/-- Over a reduced base the length-zero isospectral scheme is the base scheme. -/
def isospectralHilbertSchemeZeroIso [IsReduced S] :
    isospectralHilbertSchemeZero S ≅ Spec (CommRingCat.of S) :=
  schemeReductionIso (emptyPullbackIso S) ≪≫ reductionOfReducedSpecIso S

@[simp]
theorem isospectralHilbertSchemeZeroIso_hom [IsReduced S] :
    (isospectralHilbertSchemeZeroIso S).hom = isospectralToHilbertZero S := by
  change schemeReductionMap (emptyPullbackIso S).hom ≫ schemeReductionι _ = _
  exact schemeReductionMap_comp _

instance isospectralToHilbertZero_isIso [IsReduced S] : IsIso (isospectralToHilbertZero S) := by
  rw [← isospectralHilbertSchemeZeroIso_hom]
  infer_instance

end QtSelection.Geometry.MonomialChart.Atlas
