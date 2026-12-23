import QtSelection.Geometry.Polygraph.SpecialArrangementUniqueSectionOpen
import QtSelection.Geometry.Polygraph.SectionSeparators
import QtSelection.Geometry.Polygraph.PartialEliminationBaseChange
import Mathlib.RingTheory.Flat.Localization

/-!
# Exact elimination after separating all vertical coordinates

The product of the section-separator values clears the global difference
between the elimination and arrangement ideals. Once all vertical
differences are units, this gives their equality under scalar extension.
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct nonZeroDivisors


namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι]

local notation "V" => VerticalRing K ι
local notation "A" => CoordinateRing K ι κ

local instance finiteAssignments : Fintype (κ → ι) := Fintype.ofFinite _

private def sectionVerticalValue (f : κ → ι) : V :=
  ∏ j : κ, ∏ i ∈ Finset.univ.erase (f j), (X (f j) - X i)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
private theorem restrict_algebraMap_vertical (f : κ → ι) (r : V) :
    restrict K ι κ f (algebraMap V A r) = rename (fun i : ι ↦ (i, true)) r :=
  DFunLike.congr_fun (restrict_originalCoordinates K ι κ f) _

/-- A section separator vanishes on every other assignment section. -/
theorem restrict_sectionSeparator_of_ne (f g : κ → ι) (h : f ≠ g) :
    restrict K ι κ g (sectionSeparator K ι κ f) = 0 := by
  classical
  have h0 := evalHorizontalSections_sectionSeparator_of_ne K ι κ h
  change MvPolynomial.map (algebraMap V (FractionRing V))
    (orderedCoordinateAxesEquiv K ι (restrict K ι κ g (sectionSeparator K ι κ f))) = 0 at h0
  apply (orderedCoordinateAxesEquiv K ι).injective
  apply (MvPolynomial.map_injective _ (IsFractionRing.injective V (FractionRing V)))
  simpa only [map_zero] using h0

private theorem restrict_sectionSeparator_value (f : κ → ι) :
    restrict K ι κ f (sectionSeparator K ι κ f) =
      rename (fun i : ι ↦ (i, true)) (sectionVerticalValue K ι κ f) := by
  simp [sectionSeparator, sectionVerticalValue, map_prod, map_sub,
    verticalGenerator, addedVerticalGenerator]

/-- A scalar clearing all assignment-supported pieces into the elimination ideal. -/
def specialArrangementEliminationDenominator : V := ∏ f : κ → ι, sectionVerticalValue K ι κ f

private theorem sum_supported_value :
    (∑ f : κ → ι, algebraMap V A (∏ g ∈ Finset.univ.erase f, sectionVerticalValue K ι κ g) *
      sectionSeparator K ι κ f) = algebraMap V A (specialArrangementEliminationDenominator K ι κ) := by
  classical
  apply toSections_injective K ι κ
  funext f
  simp only [toSections, AlgHom.pi_apply]
  rw [map_sum, Finset.sum_eq_single f]
  · rw [map_mul, restrict_algebraMap_vertical, restrict_algebraMap_vertical, restrict_sectionSeparator_value,
      ← map_mul, specialArrangementEliminationDenominator, Finset.prod_erase_mul _ _ (Finset.mem_univ f)]
  · intro g _ hg
    rw [map_mul, restrict_sectionSeparator_of_ne K ι κ g f hg, mul_zero]
  · simp

/-- After a scalar extension separating the original points, ideal inclusion
can be checked after multiplication by each assignment separator. -/
theorem ideal_map_le_of_separatedSectionMultiples (T : Type*) [CommRing T] [Algebra V T]
    (hDistinct : ∀ ⦃i j : ι⦄, i ≠ j → IsUnit (algebraMap V T (X i - X j)))
    (I L : Ideal A) (h : ∀ a ∈ I, ∀ f, sectionSeparator K ι κ f * a ∈ L) :
    I.map (Algebra.TensorProduct.includeRight : A →ₐ[V] T ⊗[V] A) ≤
      L.map (Algebra.TensorProduct.includeRight : A →ₐ[V] T ⊗[V] A) := by
  let f : A →ₐ[V] T ⊗[V] A := Algebra.TensorProduct.includeRight
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  let w := algebraMap V A (specialArrangementEliminationDenominator K ι κ)
  have hw : IsUnit (f w) := by
    change IsUnit (f (algebraMap V A _))
    rw [f.commutes, IsScalarTower.algebraMap_apply V T (T ⊗[V] A)]
    apply IsUnit.map
    simp only [specialArrangementEliminationDenominator, sectionVerticalValue, map_prod]
    apply IsUnit.prod_iff.mpr
    intro g _
    apply IsUnit.prod_iff.mpr
    intro j _
    apply IsUnit.prod_iff.mpr
    intro i hi
    exact hDistinct (Finset.mem_erase.mp hi).1.symm
  have hwa : w * a ∈ L := by
    change algebraMap V A (specialArrangementEliminationDenominator K ι κ) * a ∈ L
    rw [← sum_supported_value K ι κ, Finset.sum_mul]
    apply Ideal.sum_mem
    intro g _
    rw [mul_assoc]
    exact L.mul_mem_left _ (h a ha g)
  change f a ∈ L.map f.toRingHom
  apply (Ideal.unit_mul_mem_iff_mem _ hw).mp
  rw [← map_mul]
  exact Ideal.mem_map_of_mem f.toRingHom hwa

/-- After a scalar extension separating all vertical coordinates, the images
of the original elimination and arrangement ideals agree. -/
theorem specialArrangementElimination_map_eq_of_separated (T : Type*) [CommRing T] [Algebra V T]
    (hDistinct : ∀ ⦃i j : ι⦄, i ≠ j → IsUnit (algebraMap V T (X i - X j)))
    (m : ℕ) (original : Finset ι) (added : Finset κ) :
    (partialEliminationIdeal (specialArrangementIdeal K ι κ original added) m).map
        (Algebra.TensorProduct.includeRight : A →ₐ[V] T ⊗[V] A) =
      (arrangementIdeal K ι κ m original added).map
        (Algebra.TensorProduct.includeRight : A →ₐ[V] T ⊗[V] A) := by
  apply le_antisymm (Ideal.map_mono (specialArrangement_partialEliminationIdeal_le K ι κ m original added))
  apply ideal_map_le_of_separatedSectionMultiples K ι κ T hDistinct
  intro a ha f
  exact mul_mem_specialArrangement_partialEliminationIdeal_of_supported K ι κ f
    (sectionSeparator K ι κ f) (fun g hg ↦ restrict_sectionSeparator_of_ne K ι κ f g hg.symm) ha

/-- Equality of the mapped ideals on the generic vertical fibre. -/
theorem specialArrangementElimination_map_eq_on_generic (m : ℕ) (original : Finset ι) (added : Finset κ) :
    (partialEliminationIdeal (specialArrangementIdeal K ι κ original added) m).map
        (Algebra.TensorProduct.includeRight : A →ₐ[V] FractionRing V ⊗[V] A) =
      (arrangementIdeal K ι κ m original added).map
        (Algebra.TensorProduct.includeRight : A →ₐ[V] FractionRing V ⊗[V] A) := by
  apply specialArrangementElimination_map_eq_of_separated K ι κ
  intro i j hij
  apply isUnit_iff_ne_zero.mpr
  simpa only [map_zero] using
    (IsFractionRing.injective V (FractionRing V)).ne (sub_ne_zero.mpr (MvPolynomial.X_injective.ne hij))

end QtSelection.Geometry.Polygraph
