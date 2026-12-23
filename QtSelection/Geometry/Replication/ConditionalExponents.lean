import QtSelection.Factorization.SelectionExists
import QtSelection.FirstOrder.ExponentRecovery
import QtSelection.Geometry.Replication.ConditionalReplication
import QtSelection.Macdonald.Balance

/-!
# Bounded hook exponents and all selections in the LR-one theorem
-/

open AlgebraicGeometry

namespace QtSelection.DiagramTriple

open Geometry.Character Geometry.MonomialChart.Atlas LR.Horn QtSelection.Macdonald

/-- At a given hook the selected count is bounded by the number of cells
with that hook in the corresponding diagram. -/
theorem selectedHookCount_le_hookMultiplicity (T : DiagramTriple)
    {S : Finset (Role × (ℕ × ℕ))} (hS : S ⊆ T.taggedCells) (r : Role) (a l : ℕ) :
    T.selectedHookCount S r a l ≤ hookMultiplicity (T.diagram r) a l := by
  unfold selectedHookCount hookMultiplicity
  apply Finset.card_le_card_of_injOn Prod.snd
  · rintro ⟨s, c⟩ hp
    obtain ⟨hc, hs, hh⟩ := Finset.mem_filter.mp hp
    change s = r at hs
    subst s
    exact Finset.mem_filter.mpr ⟨(T.mem_taggedCells r c).mp (hS hc), hh⟩
  · rintro ⟨s, c⟩ hp ⟨t, d⟩ hq hEq
    have hs := (Finset.mem_filter.mp hp).2.1
    have ht := (Finset.mem_filter.mp hq).2.1
    exact Prod.ext (hs.trans ht.symm) hEq

/-- The signed exponents of a selection lie in the hook multiplicity bounds
from the two inputs and the output. -/
theorem selectedCellHookTable_bounds (T : DiagramTriple)
    {S : Finset (Role × (ℕ × ℕ))} (hS : S ⊆ T.taggedCells) (a l : ℕ) :
    -(hookMultiplicity T.left a l : ℤ) - hookMultiplicity T.right a l ≤ T.selectedCellHookTable S (a, l) ∧
      T.selectedCellHookTable S (a, l) ≤ hookMultiplicity T.output a l := by
  have hLeft := T.selectedHookCount_le_hookMultiplicity hS .left a l
  have hRight := T.selectedHookCount_le_hookMultiplicity hS .right a l
  have hOutput := T.selectedHookCount_le_hookMultiplicity hS .output a l
  simp only [diagram_left, diagram_right, diagram_output] at hLeft hRight hOutput
  rw [T.selectedCellHookTable_apply]
  omega

/-- Every selected-cell product equal to the Macdonald coefficient has as
many selected output cells as selected cells in the two inputs together. -/
theorem card_balance_of_selectedCellProduct (T : DiagramTriple) (S : Finset (Role × (ℕ × ℕ)))
    (hProduct : stableStructureCoeff T.left T.right T.output = T.selectedCellProduct S) :
    (S.filter fun p ↦ p.1 = .output).card =
      (S.filter fun p ↦ p.1 = .left).card + (S.filter fun p ↦ p.1 = .right).card := by
  let h (p : Role × (ℕ × ℕ)) := hook (T.diagram p.1) p.2
  apply card_balance_of_invariant_cell_product _ _ _ h h h
  change invertQTParameters (T.selectedCellProduct S) = T.selectedCellProduct S
  rw [← hProduct, invert_stableStructureCoeff]

variable (hFlat : ∀ n (hn : 0 < n), Flat (isospectralToHilbert ℂ hn))
variable (hSocle : punctualOrderedFiberSocleOne ℂ) (hCone : ∀ p q, RessayreSufficiency p q)

include hFlat hSocle hCone in
/-- For every LR-one triple, the coefficient has a bounded signed hook
factorization, the sets of cells that give it are those with precisely these
signed counts, and there is such a set. -/
theorem exists_bounded_hook_exponents_of_LROne
    (T : DiagramTriple) (hOne : LR.coefficient T.left T.right T.output = 1) :
    ∃ β : Hook →₀ ℤ,
      (∀ a l, -(hookMultiplicity T.left a l : ℤ) - hookMultiplicity T.right a l ≤ β (a, l) ∧
        β (a, l) ≤ hookMultiplicity T.output a l) ∧
      stableStructureCoeff T.left T.right T.output = hookProduct β ∧
      (∀ S : Finset (Role × (ℕ × ℕ)),
        T.selectedCellProduct S = stableStructureCoeff T.left T.right T.output ↔
          ∀ a l, (T.selectedHookCount S .output a l : ℤ) -
            T.selectedHookCount S .left a l - T.selectedHookCount S .right a l = β (a, l)) ∧
      ∃ S ⊆ T.taggedCells,
        stableStructureCoeff T.left T.right T.output = T.selectedCellProduct S := by
  obtain ⟨β, hBounds, hProduct⟩ := exists_bounded_hookProduct_of_LROne hFlat hSocle hCone T hOne
  have hAll (S : Finset (Role × (ℕ × ℕ))) :
      T.selectedCellProduct S = stableStructureCoeff T.left T.right T.output ↔
        ∀ a l, (T.selectedHookCount S .output a l : ℤ) -
          T.selectedHookCount S .left a l - T.selectedHookCount S .right a l = β (a, l) := by
    rw [hProduct, T.selectedCellProduct_eq_hookProduct_iff]
  obtain ⟨S, hS, hCount⟩ := T.exists_selection_of_hook_bounds β hBounds
  exact ⟨β, hBounds, hProduct, hAll, S, hS, ((hAll S).mpr hCount).symm⟩

include hFlat hSocle hCone in
/-- Every hook factorization of an LR-one coefficient vanishes above the
output height and has the stated computable stretched first-order exponents
on the remaining legs. -/
theorem hook_exponents_eq_stretched_firstOrder_of_LROne
    (T : DiagramTriple) (hOne : LR.coefficient T.left T.right T.output = 1)
    (β : Hook →₀ ℤ) (hβ : stableStructureCoeff T.left T.right T.output = hookProduct β) :
    (∀ a l, T.output.colLen 0 ≤ l → β (a, l) = 0) ∧
    ∀ (a : ℕ) (l : Fin (T.output.colLen 0)),
      β (a, l) = ∑ u ∈ Finset.range (a + 1),
        (T.computeStretchedFirstOrder (T.output.colLen 0 * u + l + 1) -
         T.computeStretchedFirstOrder (T.output.colLen 0 * u + l)) := by
  have hInputs := T.inputsContained_of_lrCoefficient_pos (hOne.symm ▸ Nat.one_pos)
  obtain ⟨γ, hBounds, hγ⟩ := exists_bounded_hookProduct_of_LROne hFlat hSocle hCone T hOne
  have hEq : β = γ := hookProduct_injective (hβ.symm.trans hγ)
  subst γ
  have hZero (a l : ℕ) (hl : T.output.colLen 0 ≤ l) : β (a, l) = 0 := by
    have h := hBounds a l
    rw [hookMultiplicity_eq_zero_of_height T.left a l ((colLen_mono hInputs.1 0).trans hl),
      hookMultiplicity_eq_zero_of_height T.right a l ((colLen_mono hInputs.2 0).trans hl),
      hookMultiplicity_eq_zero_of_height T.output a l hl] at h
    simp only [Nat.cast_zero, neg_zero, sub_zero] at h
    exact h.2.antisymm h.1
  refine ⟨hZero, fun a l ↦ ?_⟩
  have hEmbed : (restrictLegs (T.output.colLen 0) β).embDomain
      (finiteLegHook (T.output.colLen 0)) = β := by
    refine embedLegs_restrictLegs β fun p hp ↦ ?_
    by_contra hl
    exact Finsupp.mem_support_iff.mp hp (hZero p.1 p.2 (Nat.le_of_not_lt hl))
  have hStretch := stableStructureCoeff_stretch_eq_replicateHookProduct_of_LROne
    hFlat hSocle hCone T (Nat.zero_lt_of_lt l.isLt) hOne β hβ
  have hR := T.exponent_eq_sum_of_replicatedHookProduct (restrictLegs (T.output.colLen 0) β)
    (by rw [hEmbed]; exact hStretch) a l
  simpa only [computeStretchedFirstOrder_eq, restrictLegs_apply] using hR

end QtSelection.DiagramTriple
