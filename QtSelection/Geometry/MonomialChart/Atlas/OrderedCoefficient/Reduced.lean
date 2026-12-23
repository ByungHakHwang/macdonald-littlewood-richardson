import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Field
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Finite
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Generation
import QtSelection.Geometry.SchemeReduction

/-!
# The reduced ordered fibre product

The reduction of the coefficient fibre product is finite and surjective over
the Hilbert scheme. A Hilbert–Chow factorization identifies it with the reduced
fibre product over the symmetric product.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

variable (S : Type u) [CommRing S] {n : ℕ} (hn : 0 < n)

/-- The reduction of the fibre product of ordered points and Hilbert points. -/
abbrev reducedOrderedFiberProduct : Scheme.{u} :=
  schemeReduction (orderedCoefficientFiberProduct S hn)

/-- Forget the labels in the reduced ordered fibre product. -/
abbrev reducedOrderedToHilbert : reducedOrderedFiberProduct S hn ⟶ ferrersScheme S hn :=
  schemeReductionι (orderedCoefficientFiberProduct S hn) ≫ pullback.fst _ _

/-- The map to the labelled coordinates. -/
abbrev reducedOrderedToPoints : reducedOrderedFiberProduct S hn ⟶ orderedPointSpace S n :=
  schemeReductionι (orderedCoefficientFiberProduct S hn) ≫ pullback.snd _ _

instance : IsFinite (reducedOrderedToHilbert S hn) := inferInstance

instance : Surjective (reducedOrderedToHilbert S hn) := inferInstance

/-- Relabelling acts on the reduction. -/
def reducedOrderedRelabelIso (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    reducedOrderedFiberProduct S hn ≅ reducedOrderedFiberProduct S hn :=
  schemeReductionIso (orderedCoefficientRelabelIso S hn σ)

@[reassoc (attr := simp)]
theorem reducedOrderedRelabelIso_hom_toHilbert (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    (reducedOrderedRelabelIso S hn σ).hom ≫ reducedOrderedToHilbert S hn =
      reducedOrderedToHilbert S hn := by
  simp [reducedOrderedRelabelIso, schemeReductionIso, orderedCoefficientRelabelIso]

@[reassoc (attr := simp)]
theorem reducedOrderedRelabelIso_hom_toPoints (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    (reducedOrderedRelabelIso S hn σ).hom ≫ reducedOrderedToPoints S hn =
      reducedOrderedToPoints S hn ≫ orderedPointRelabel S σ := by
  simp [reducedOrderedRelabelIso, schemeReductionIso, orderedCoefficientRelabelIso,
    Category.assoc]

/-- Taking the reduction leaves unchanged the ordered lifts of points over fields. -/
theorem reducedOrderedLift_iff {K : Type u} [Field K] [Algebra S K]
    (f : Spec (CommRingCat.of K) ⟶ ferrersScheme S hn) (p : OrderedLabel.{u} n → K × K) :
    (∃ q : Spec (CommRingCat.of K) ⟶ reducedOrderedFiberProduct S hn,
      q ≫ reducedOrderedToHilbert S hn = f ∧
      q ≫ reducedOrderedToPoints S hn = orderedPointOf S p) ↔
    HasOrderedCoefficientLift S hn f p := by
  constructor
  · rintro ⟨q, hH, hO⟩
    exact ⟨q ≫ schemeReductionι _, by simpa [Category.assoc] using hH,
      by simpa [Category.assoc] using hO⟩
  · rintro ⟨q, hH, hO⟩
    exact ⟨liftToSchemeReduction q, by simpa [Category.assoc] using hH,
      by simpa [Category.assoc] using hO⟩

section Symmetric

variable [Algebra ℚ S]
variable (hc : ferrersScheme S hn ⟶ symmetricPointSpace S n)
variable (h : hc ≫ symmetricCycleMap S n = ferrersCycleMap S hn)

/-- A factorization of the Hilbert cycle map through the symmetric product
identifies the two ordered fibre products, including their scheme structures. -/
def orderedSymmetricFiberProductIso :
    orderedCoefficientFiberProduct S hn ≅ pullback hc (orderedToSymmetricPointSpace S n) where
  hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    let : IsClosedImmersion (symmetricCycleMap S n) := symmetricCycleMap_isClosedImmersion S n
    apply (cancel_mono (symmetricCycleMap S n)).mp
    simpa only [Category.assoc, h, orderedToSymmetricPointSpace_comp_symmetricCycleMap] using
      (pullback.condition (f := ferrersCycleMap S hn) (g := orderedCycleMap S n)))
  inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    rw [← h, ← orderedToSymmetricPointSpace_comp_symmetricCycleMap,
      pullback.condition_assoc])
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem orderedSymmetricFiberProductIso_hom_fst :
    (orderedSymmetricFiberProductIso S hn hc h).hom ≫ pullback.fst _ _ =
      pullback.fst (ferrersCycleMap S hn) (orderedCycleMap S n) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem orderedSymmetricFiberProductIso_hom_snd :
    (orderedSymmetricFiberProductIso S hn hc h).hom ≫ pullback.snd _ _ =
      pullback.snd (ferrersCycleMap S hn) (orderedCycleMap S n) :=
  pullback.lift_snd _ _ _

/-- Under a Hilbert–Chow factorization the reduced coefficient construction is
the reduced fibre product defining the isospectral Hilbert scheme. -/
def reducedOrderedIsospectralIso :
    reducedOrderedFiberProduct S hn ≅ schemeReduction (pullback hc (orderedToSymmetricPointSpace S n)) :=
  schemeReductionIso (orderedSymmetricFiberProductIso S hn hc h)

end Symmetric

end QtSelection.Geometry.MonomialChart.Atlas
