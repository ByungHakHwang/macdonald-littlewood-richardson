import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalDiagonalSourceRegularity
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalDiagonalTargetDepth

/-!
# Depth along the source vertical diagonal
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingTheory.Sequence

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)

local notation "Y" => orderedNestedFirstScheme K k
local notation "V" => orderedNestedVerticalOffDiagonalOpen K k

/-- The vertical diagonal in the actual ordered nested scheme has depth at
least one less than the larger length under flatness over the nested base. -/
theorem orderedNestedVerticalDiagonal_stalk_depth_ge [Flat (orderedNestedFirstToNested K k)]
    (y : Y) (hy : y ∉ V) :
    ((k + 1 : ℕ) : ℕ∞) ≤
      IsLocalRing.depth (ModuleCat.of ((Y).presheaf.stalk y) ((Y).presheaf.stalk y)) := by
  obtain ⟨D, E, hDE, p, rfl⟩ := exists_orderedNestedCompatibleChart_at K k y
  let c := orderedNestedCompatibleChartInclusion K k D E
  let a := orderedNestedChartVerticalDifference K k c
  have hNoetherian : IsLocallyNoetherian (Spec (CommRingCat.of (orderedNestedCompatibleChartRing K k D E))) :=
    isLocallyNoetherian_of_isOpenImmersion c
  let : IsNoetherianRing (orderedNestedCompatibleChartRing K k D E) :=
    isLocallyNoetherian_Spec.mp hNoetherian
  have hmem (i : Fin (k + 1)) : a i ∈ p.asIdeal := by
    by_contra hi
    apply hy
    change p ∈ c ⁻¹ᵁ V
    rw [orderedNestedVerticalOffDiagonalOpen_preimage_eq_iSup_basicOpen]
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, (PrimeSpectrum.mem_basicOpen _ _).mpr hi⟩
  have hxs : ∀ r ∈ List.ofFn a, r ∈ p.asIdeal := by
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact hmem i
  have hIdeal : orderedNestedChartVerticalDiagonalIdeal K k c ≤ p.asIdeal := by
    rw [orderedNestedChartVerticalDiagonalIdeal_eq_ofList]
    exact Ideal.span_le.mpr hxs
  have h := stalk_depth_ge_of_affineChart_regularList c p (List.ofFn a) hxs
    (orderedNestedCompatibleChartVerticalDifference_isRegular_atPrime_of_flat K k D E hDE
      p.asIdeal hIdeal)
  simpa only [List.length_ofFn] using h

end QtSelection.Geometry.MonomialChart.Atlas
