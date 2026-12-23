import QtSelection.LR.Hive.Saturation.Flatspace.Acyclic
import QtSelection.LR.Hive.Saturation.Flatspace.ComponentSize
import QtSelection.LR.Hive.Saturation.Flatspace.SideLabels
import QtSelection.LR.Hive.Saturation.IntegralReduction

/-!
# Buch's integrality theorem for extreme hives with small flatspaces

The reduced graph is acyclic by extremality. Its side equations propagate
integrality from the boundary, and the integrated label function is an
integer hive. The final reduction takes the small-flatspace theorem
on regular boundaries as a hypothesis.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

/-- On an integral boundary, an extreme real hive with only singleton
triangles and tight rhombi has integer labels. -/
theorem extremeHive_integralLabels_of_smallTiles {b : HiveBoundary n ℤ}
    (h : Fibre (realBoundary b)) (hExt : h.val.val ∈ (fibreLabels (realBoundary b)).extremePoints ℝ)
    (hSmall : SmallTiles h.val.val) : h.val.val ∈ integralLabels n := by
  obtain ⟨f, hf⟩ := exists_integer_labels_of_acyclic_smallTilePorts h hSmall
    (smallTilePorts_isAcyclic_of_extreme h hExt hSmall)
  exact ⟨f, funext hf⟩

/-- The regular small-flatspace criterion makes the unique positive-weight
maximum integral on every feasible integral border. -/
theorem maximizingLabels_mem_integralLabels_of_regular_smallTiles
    (hSmall : ∀ h : Hive n ℝ, RegularBoundary (boundary h) →
      (∀ S, ¬ Increasable h S) → SmallTiles h.val)
    {w : Vertex n → ℝ} (hw : ∀ p, 0 < w p) (hUnique : HasUniqueMaximizers w)
    {b : HiveBoundary n ℤ} (hb : Nonempty (Fibre (realBoundary b))) :
    maximizingLabels hUnique ⟨realBoundary b, hb⟩ ∈ integralLabels n := by
  apply maximizingLabels_mem_integralLabels_of_regular hUnique _ hb
  intro c hc hReal
  let objective := (vertexFunctional w).toContinuousLinearMap
  obtain ⟨best, hExt, hMax⟩ := exists_extreme_maximizer hReal objective
  have hh : maximizingLabels hUnique ⟨realBoundary c, hReal⟩ = best.val.val := by
    exact congrArg (fun g : Fibre (realBoundary c) ↦ g.val.val)
      ((Classical.choose_spec (hUnique _ hReal)).2 best hMax).symm
  rw [hh]
  apply extremeHive_integralLabels_of_smallTiles best hExt
  apply hSmall best.val
  · rw [best.property, regularBoundary_realBoundary_iff]
    exact hc
  · refine not_increasable_of_maximal_vertexFunctional best.val w (fun p _ ↦ hw p) ?_
    intro g
    exact hMax ⟨g.val, g.property.trans best.property⟩

/-- It suffices to establish the small-flatspace criterion on regular
hives that have no increasable subset. The result then holds for every
integral boundary with a nonempty real fibre. -/
theorem nonempty_integerFibre_of_regular_smallTiles
    (hSmall : ∀ h : Hive n ℝ, RegularBoundary (boundary h) →
      (∀ S, ¬ Increasable h S) → SmallTiles h.val)
    {b : HiveBoundary n ℤ} (hb : Nonempty (Fibre (realBoundary b))) : Nonempty (Fibre b) := by
  obtain ⟨_, hw, hUnique⟩ := exists_positive_weights_unique_maximum n
  apply nonempty_integerFibre_of_integralLabels (Classical.choose (hUnique _ hb))
  exact maximizingLabels_mem_integralLabels_of_regular_smallTiles hSmall hw hUnique hb

end QtSelection.LR.Hive.Saturation
