import QtSelection.Geometry.Character.OrderedChartDeterminantDualAt
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.LengthTwo
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.LengthThree

/-!
# Initial lengths for the punctual socle induction
-/

noncomputable section

namespace QtSelection.Geometry.Character

open Column MonomialChart.Atlas MonomialChart.Representable

universe u

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]

private theorem punctualSocleAt_of_alternate_baseChange {n : ℕ} (hn : 0 < n)
    (hBaseChange : ∀ (D : FerrersIndex.{u} n) [Algebra (CoordinateRing K (ferrersWords D)) K]
      (a : reducedOrderedChartRing K D →ₗ[CoordinateRing K (ferrersWords D)] CoordinateRing K (ferrersWords D)),
      a.comp (orderedChartTautologicalQuotientAlgHom K D hn).toLinearMap = orderedChartAlternate K D →
        Function.Bijective (splittingProductPairing (orderedChartFiberAlternate K D K a))) :
    punctualOrderedFiberSocleOneAt K n := by
  intro D _ _ h c hCycle
  apply (orderedChartPunctualFiber_existsUnique_perfectAlternate_iff_socle_isAlgClosed K D h c hCycle).mp
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨a, ha⟩ := reducedOrderedChart_alternate_descends_charZero K D h
  refine ⟨a, ⟨ha, hBaseChange D a ha⟩, fun b hb ↦ ?_⟩
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := orderedChartTautologicalQuotient_surjective K D h z
  exact (DFunLike.congr_fun hb.1 x).trans (DFunLike.congr_fun ha x).symm

private theorem ferrersIndex_one_column (D : FerrersIndex.{u} 1) : D = curvilinearColumnIndex 1 := by
  apply ULift.ext
  apply Subtype.ext
  apply YoungDiagram.ext
  have hCell : (0, 0) ∈ D.down.val.cells := by
    obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_pos.mp (D.down.property.symm ▸ Nat.one_pos)
    exact D.down.val.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij
  symm
  apply Finset.eq_of_subset_of_card_le
  · rw [show (curvilinearColumnIndex.{u} 1).down.val.cells = {(0, 0)} by decide,
      Finset.singleton_subset_iff]
    exact hCell
  · exact D.down.property.le.trans (curvilinearColumnIndex.{u} 1).down.property.ge

/-- The punctual socles have dimension one in the first three positive
lengths. These are the initial cases for the bounded determinant-dual induction. -/
theorem punctualOrderedFiberSocleOneAt_of_le_three {n : ℕ} (hn : n ≤ 3) :
    punctualOrderedFiberSocleOneAt K n := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn' with rfl | rfl | rfl | rfl
  · intro _ _ _ h
    omega
  · apply punctualSocleAt_of_alternate_baseChange K Nat.one_pos
    intro D _ a ha
    have hD := ferrersIndex_one_column D
    subst D
    exact curvilinearReducedChart_alternate_pairing_baseChange K Nat.one_pos K a ha
  · exact punctualSocleAt_of_alternate_baseChange K (by decide)
      (fun D _ a ha ↦ lengthTwoReducedOrderedChart_alternate_pairing_baseChange K D K a ha)
  · exact punctualSocleAt_of_alternate_baseChange K (by decide)
      (fun D _ a ha ↦ lengthThreeReducedOrderedChart_alternate_pairing_baseChange K D K a ha)

end QtSelection.Geometry.Character
