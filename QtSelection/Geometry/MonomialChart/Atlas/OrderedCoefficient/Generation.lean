import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Invariants
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Newton
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# The coefficients generate the ordered-plane invariants

Over a rational algebra the universal characteristic-form coefficients
generate the ring of invariants under simultaneous relabelling. Thus the
symmetric product embeds into the affine coefficient space.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] (n : ℕ)

/-- The range of the ordered cycle coefficient homomorphism is the entire invariant algebra. -/
theorem orderedCycleCoefficientHom_range_eq_invariant [Algebra ℚ S] :
    (orderedCycleCoefficientHom S n).range = orderedInvariantSubalgebra S n := by
  apply le_antisymm (orderedCycleCoefficientHom_range_le_invariant S n)
  intro f hf
  exact invariant_mem_of_powerSums S _ (polarizedPowerSum_mem_orderedCycleCoefficientHom_range S n) f hf

/-- The cycle coefficient homomorphism with codomain restricted to the invariant algebra. -/
def invariantCycleCoefficientHom :
    MvPolynomial (CycleIndex.{u} n) S →ₐ[S] orderedInvariantSubalgebra S n :=
  (orderedCycleCoefficientHom S n).codRestrict _ (fun g ↦
    orderedCycleCoefficientHom_range_le_invariant S n ⟨g, rfl⟩)

theorem invariantCycleCoefficientHom_surjective [Algebra ℚ S] :
    Function.Surjective (invariantCycleCoefficientHom S n) := by
  intro f
  have h : (f : OrderedCoordinateRing S n) ∈ (orderedCycleCoefficientHom S n).range := by
    rw [orderedCycleCoefficientHom_range_eq_invariant]
    exact f.property
  obtain ⟨g, hg⟩ := h
  exact ⟨g, Subtype.ext hg⟩

/-- The symmetric product of the affine plane, defined by the ordered-plane invariant algebra. -/
abbrev symmetricPointSpace : Scheme.{u} := Spec (CommRingCat.of (orderedInvariantSubalgebra S n))

/-- Forget the ordering of the input points. -/
def orderedToSymmetricPointSpace : orderedPointSpace S n ⟶ symmetricPointSpace S n :=
  Spec.map (CommRingCat.ofHom (orderedInvariantSubalgebra S n).val.toRingHom)

/-- The universal coefficients of a point of the symmetric product. -/
def symmetricCycleMap : symmetricPointSpace S n ⟶ cycleCoefficientSpace S n :=
  Spec.map (CommRingCat.ofHom (invariantCycleCoefficientHom S n).toRingHom)

@[reassoc]
theorem orderedToSymmetricPointSpace_comp_symmetricCycleMap :
    orderedToSymmetricPointSpace S n ≫ symmetricCycleMap S n = orderedCycleMap S n := by
  unfold orderedToSymmetricPointSpace symmetricCycleMap orderedCycleMap
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- The chosen finite list of characteristic-form coefficients embeds the symmetric product. -/
theorem symmetricCycleMap_isClosedImmersion [Algebra ℚ S] :
    IsClosedImmersion (symmetricCycleMap S n) :=
  IsClosedImmersion.spec_of_surjective _ (invariantCycleCoefficientHom_surjective S n)

end QtSelection.Geometry.MonomialChart.Atlas
