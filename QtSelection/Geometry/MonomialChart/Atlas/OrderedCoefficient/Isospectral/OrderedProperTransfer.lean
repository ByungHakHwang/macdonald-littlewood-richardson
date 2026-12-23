import QtSelection.Geometry.MonomialChart.Atlas.HilbertProperties
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Properties of the ordered coefficient projection

The Hilbert cycle map inherits quasi-compactness, local finite type, and
separatedness from the structural morphism of the Hilbert scheme. These
properties pass to the base change along the ordered cycle map. Properness
of this base change passes to the actual isospectral Hilbert scheme.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] {n : ℕ} (hn : 0 < n)

instance ferrersCycleMap_quasiCompact : QuasiCompact (ferrersCycleMap S hn) := by
  have : QuasiCompact (ferrersCycleMap S hn ≫ cycleCoefficientToBase S n) := by
    rw [ferrersCycleMap_comp_toBase]
    infer_instance
  have : QuasiSeparated (cycleCoefficientToBase S n) := by
    unfold cycleCoefficientToBase
    infer_instance
  exact QuasiCompact.of_comp (ferrersCycleMap S hn) (cycleCoefficientToBase S n)

instance ferrersCycleMap_locallyOfFiniteType : LocallyOfFiniteType (ferrersCycleMap S hn) := by
  have : LocallyOfFiniteType (ferrersCycleMap S hn ≫ cycleCoefficientToBase S n) := by
    rw [ferrersCycleMap_comp_toBase]
    infer_instance
  exact locallyOfFiniteType_of_comp (ferrersCycleMap S hn) (cycleCoefficientToBase S n)

instance ferrersCycleMap_isSeparated : IsSeparated (ferrersCycleMap S hn) := by
  have : IsSeparated (ferrersCycleMap S hn ≫ cycleCoefficientToBase S n) := by
    rw [ferrersCycleMap_comp_toBase]
    infer_instance
  exact IsSeparated.of_comp (ferrersCycleMap S hn) (cycleCoefficientToBase S n)

/-- It suffices to extend compatible ordered coefficient points over valuation rings. -/
theorem orderedCoefficientToPoints_isProper_of_valuativeExistence
    (h : ValuativeCriterion.Existence
      (pullback.snd (ferrersCycleMap S hn) (orderedCycleMap S n))) :
    IsProper (pullback.snd (ferrersCycleMap S hn) (orderedCycleMap S n)) :=
  IsProper.of_valuativeCriterion _ <|
    ValuativeCriterion.iff.mpr ⟨h, IsSeparated.valuativeCriterion _⟩

/-- A proper ordered coefficient projection yields a proper projection of
the actual isospectral Hilbert scheme to ordered points. -/
theorem isospectralToOrderedPoints_isProper_of_orderedCoefficientToPoints [Algebra ℚ S]
    (h : IsProper (pullback.snd (ferrersCycleMap S hn) (orderedCycleMap S n))) :
    IsProper (isospectralToOrderedPoints S hn) := by
  let _ : IsProper (pullback.snd (ferrersCycleMap S hn) (orderedCycleMap S n)) := h
  have : IsProper (reducedOrderedToPoints S hn) := inferInstance
  have hPoints : (isospectralHilbertSchemeIso S hn).inv ≫ reducedOrderedToPoints S hn =
      isospectralToOrderedPoints S hn := by
    rw [← isospectralHilbertSchemeIso_hom_toPoints, Iso.inv_hom_id_assoc]
  rw [← hPoints]
  infer_instance

end QtSelection.Geometry.MonomialChart.Atlas
