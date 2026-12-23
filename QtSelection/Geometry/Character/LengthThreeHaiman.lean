import QtSelection.Geometry.Character.ColumnHaiman
import QtSelection.Geometry.Character.HookHaiman
import QtSelection.Geometry.Character.RowHaiman

/-!
# Haiman's character comparison in length three
-/

noncomputable section

namespace QtSelection.Geometry.Character

open Column MonomialChart.Atlas YoungDiagram

local instance : Infinite QTField :=
  Infinite.of_injective (algebraMap ℚ QTField) (algebraMap ℚ QTField).injective

private theorem lengthThreeDiagram_classification (μ : YoungDiagram) (hμ : μ.card = 3) :
    μ = curvilinearColumnDiagram 3 ∨ μ = curvilinearRowDiagram 3 ∨ μ = lengthThreeHookDiagram := by
  let D : FerrersIndex.{0} 3 := ⟨⟨μ, hμ⟩⟩
  rcases ferrersIndex_three_classification D with h | h | h
  · exact Or.inl (congrArg (fun d : FerrersIndex.{0} 3 ↦ d.down.val) h)
  · exact Or.inr (Or.inl (congrArg (fun d : FerrersIndex.{0} 3 ↦ d.down.val) h))
  · exact Or.inr (Or.inr (congrArg (fun d : FerrersIndex.{0} 3 ↦ d.down.val) h))

/-- The actual monomial isospectral fibre at every length-three fixed point has
Frobenius coordinates equal to those of the corresponding modified Macdonald polynomial. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_card_three {N : ℕ}
    (μ : YoungDiagram) (hμ : μ.card = 3) (hN : μ.card ≤ N) :
    monomialIsospectralFiberFrobeniusCoordinates QTField μ
        (by omega) qParameter tParameter⁻¹ =
      modifiedMacdonaldCoords hN (μ.toPartition rfl) := by
  rcases lengthThreeDiagram_classification μ hμ with rfl | rfl | rfl
  · exact monomialIsospectralFiberFrobeniusCoordinates_column (by decide) hN
  · exact monomialIsospectralFiberFrobeniusCoordinates_row (by decide) hN
  · exact monomialIsospectralFiberFrobeniusCoordinates_hook hN

end QtSelection.Geometry.Character
