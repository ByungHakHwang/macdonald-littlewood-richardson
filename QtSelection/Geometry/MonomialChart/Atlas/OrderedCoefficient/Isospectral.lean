import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.HilbertChow
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Reduced

/-!
# The isospectral Hilbert scheme

The isospectral scheme is the reduction of the fibre product over the
Hilbert–Chow morphism. The reduced coefficient construction gives its
finite projection to the plane Hilbert scheme.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ} (hn : 0 < n)

/-- The geometric definition of the isospectral Hilbert scheme of positive length. -/
abbrev isospectralHilbertScheme : Scheme.{u} :=
  schemeReduction (pullback (ferrersHilbertChow S hn) (orderedToSymmetricPointSpace S n))

/-- The isospectral map that forgets the ordering. -/
abbrev isospectralToHilbert : isospectralHilbertScheme S hn ⟶ ferrersScheme S hn :=
  schemeReductionι _ ≫ pullback.fst (ferrersHilbertChow S hn) (orderedToSymmetricPointSpace S n)

/-- The ordered coordinates on the isospectral Hilbert scheme. -/
abbrev isospectralToOrderedPoints : isospectralHilbertScheme S hn ⟶ orderedPointSpace S n :=
  schemeReductionι _ ≫ pullback.snd (ferrersHilbertChow S hn) (orderedToSymmetricPointSpace S n)

/-- The reduced coefficient scheme realizes the isospectral fibre product. -/
def isospectralHilbertSchemeIso :
    reducedOrderedFiberProduct S hn ≅ isospectralHilbertScheme S hn :=
  reducedOrderedIsospectralIso S hn (ferrersHilbertChow S hn)
    (ferrersHilbertChow_comp_symmetricCycleMap S hn)

@[reassoc (attr := simp)]
theorem isospectralHilbertSchemeIso_hom_toHilbert :
    (isospectralHilbertSchemeIso S hn).hom ≫ isospectralToHilbert S hn =
      reducedOrderedToHilbert S hn := by
  simp [isospectralHilbertSchemeIso, reducedOrderedIsospectralIso, schemeReductionIso]

@[reassoc (attr := simp)]
theorem isospectralHilbertSchemeIso_hom_toPoints :
    (isospectralHilbertSchemeIso S hn).hom ≫ isospectralToOrderedPoints S hn =
      reducedOrderedToPoints S hn := by
  simp [isospectralHilbertSchemeIso, reducedOrderedIsospectralIso, schemeReductionIso]

private theorem isospectralToHilbert_eq :
    isospectralToHilbert S hn =
      (isospectralHilbertSchemeIso S hn).inv ≫ reducedOrderedToHilbert S hn := by
  rw [← isospectralHilbertSchemeIso_hom_toHilbert, Iso.inv_hom_id_assoc]

/-- The projection of the reduced isospectral Hilbert scheme is finite. -/
instance : IsFinite (isospectralToHilbert S hn) := by
  rw [isospectralToHilbert_eq]
  infer_instance

/-- Every Hilbert point admits a point above it in the isospectral scheme. -/
instance : Surjective (isospectralToHilbert S hn) := by
  rw [isospectralToHilbert_eq]
  infer_instance

/-- Permutations of labels act on the isospectral Hilbert scheme. -/
def isospectralRelabelIso (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    isospectralHilbertScheme S hn ≅ isospectralHilbertScheme S hn :=
  (isospectralHilbertSchemeIso S hn).symm ≪≫ reducedOrderedRelabelIso S hn σ ≪≫
    isospectralHilbertSchemeIso S hn

@[reassoc (attr := simp)]
theorem isospectralRelabelIso_hom_toHilbert (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    (isospectralRelabelIso S hn σ).hom ≫ isospectralToHilbert S hn = isospectralToHilbert S hn := by
  simp only [isospectralRelabelIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    isospectralHilbertSchemeIso_hom_toHilbert, reducedOrderedRelabelIso_hom_toHilbert]
  exact (isospectralToHilbert_eq S hn).symm

end QtSelection.Geometry.MonomialChart.Atlas
