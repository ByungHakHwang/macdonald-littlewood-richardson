import QtSelection.FirstOrder.Replication
import QtSelection.Macdonald.StructureDerivative.Diagram
import QtSelection.TripleStretch

/-!
# Horizontal replication for unrestricted hook tables

Grouping the replicated exponents by total hook length gives an interval sum for
any finitely supported hook table. This argument does not use a bound on its legs.
-/

noncomputable section

namespace QtSelection

/-- Replication contributes each exponent once at every hook length in its interval. -/
theorem hookLengthExponents_replicateHookTable_eq_intervalSum (N : ℕ) (β : Hook →₀ ℤ) (r : ℕ) :
    FirstOrder.hookLengthExponents (replicateHookTable N β) r =
      ∑ h ∈ β.support, if N * h.1 + h.2 < r ∧ r ≤ N * h.1 + h.2 + N then β h else 0 := by
  classical
  rw [FirstOrder.hookLengthExponents, replicateHookTable, Finsupp.mapDomain_finsetSum,
    Finsupp.finsetSum_apply]
  simp_rw [← Finsupp.mapDomain_fun_comp, Finsupp.mapDomain_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h _ ↦ ?_)
  rw [← sum_replication_offsets (N * h.1 + h.2) N r (β h)]
  refine Finset.sum_congr rfl (fun e _ ↦ ?_)
  change (Finsupp.single (N * h.1 + e + h.2 + 1) (β h)) r = _
  rw [Finsupp.single_apply, show N * h.1 + e + h.2 + 1 = N * h.1 + h.2 + e + 1 by omega]

/-- The replicated table product is the nested product of the hooks in each arm block. -/
theorem hookProduct_replicateHookTable_eq_product (N : ℕ) (β : Hook →₀ ℤ) :
    hookProduct (replicateHookTable N β) =
      ∏ h ∈ β.support, ∏ e ∈ Finset.range N, hookRatio (N * h.1 + e, h.2) ^ β h := by
  classical
  rw [replicateHookTable, hookProduct_finset_sum]
  refine Eq.trans ?_ Finset.prod_comm
  refine Finset.prod_congr rfl (fun e _ ↦ ?_)
  change (β.mapDomain (fun h ↦ (N * h.1 + e, h.2))).prod
      (fun h n ↦ hookRatio h ^ n) = β.prod (fun h n ↦ hookRatio (N * h.1 + e, h.2) ^ n)
  exact Finsupp.prod_mapDomain_index (fun h ↦ zpow_zero (hookRatio h))
    (fun h a b ↦ zpow_add₀ (hookRatio_ne_zero h) a b)

namespace DiagramTriple

/-- A replicated product for the stretched stable coefficient gives the interval formula
for the first-order integers, including for tables with legs at least `N`. -/
theorem diagramPhi_stretch_eq_intervalSum_of_replicatedProduct (T : DiagramTriple)
    (N : ℕ) (β : Hook →₀ ℤ)
    (hReplicated : let U := T.stretch N
      Macdonald.stableStructureCoeff U.left U.right U.output =
        ∏ h ∈ β.support, ∏ e ∈ Finset.range N, hookRatio (N * h.1 + e, h.2) ^ β h)
    (r : ℕ) :
    let U := T.stretch N
    FirstOrder.diagramPhi r U.left U.right U.output =
      ∑ h ∈ β.support, if N * h.1 + h.2 < r ∧ r ≤ N * h.1 + h.2 + N then β h else 0 := by
  dsimp only at hReplicated ⊢
  rw [← hookProduct_replicateHookTable_eq_product] at hReplicated
  rw [← FirstOrder.diagramPhiTable_apply,
    Macdonald.stableStructureCoeff_hookLengthExponents _ _ _ _ hReplicated]
  exact hookLengthExponents_replicateHookTable_eq_intervalSum N β r

end DiagramTriple

end QtSelection
