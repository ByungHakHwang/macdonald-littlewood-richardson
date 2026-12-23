import QtSelection.Geometry.Punctual.OrderedTripleDimension
import QtSelection.Geometry.Punctual.OrderedTripleCollision

/-!
# The dimension loss for shared input support
-/

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open OrderedSupport Punctual

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

/-- A collision of one label from each input lowers the dimension bound of
the ordered union triple by at least one. -/
theorem orderedUnionTripleCollision_topologicalKrullDim_le
    (i : OrderedLabel.{u} n) (j : OrderedLabel.{u} m) :
    topologicalKrullDim (orderedUnionTripleCollision K hn hm h i j) ≤ (2 * (n + m) - 1 : ℕ) := by
  classical
  let c := orderedUnionTripleCollisionInclusion K hn hm h i j
  let f := c ≫ orderedUnionTripleToAmbient K hn hm h
  let hFinite : IsFinite f := by dsimp [f, c]; infer_instance
  apply topologicalKrullDim_le_of_finite_fieldPoint_descent f (unionGraphAmbientToBase K hn hm h)
    (2 * (n + m) - 1)
  intro L _ _ _ w hw
  let z := w ≫ c
  have hz : z ≫ orderedUnionTripleToBase K hn hm h = Spec.algebraMap K L := by
    have hComp : w ≫ f = z ≫ orderedUnionTripleToAmbient K hn hm h := (Category.assoc ..).symm
    rwa [hComp, Category.assoc, unionGraphAmbientToBase,
      orderedUnionTripleToAmbient_comp_output_toBase] at hw
  obtain ⟨E, y, p, q, hTrdeg, hy, hp, hq⟩ := exists_orderedUnionTriple_fieldDescent hn hm h z hz
  have hEq := (fieldPoint_mem_orderedUnionTripleCollision_iff K hn hm h z p q hp hq i j).mp
    ⟨w (IsLocalRing.closedPoint L), rfl⟩
  refine ⟨E, y, hTrdeg.trans ?_, ?_⟩
  · exact_mod_cast (ordered_dimensionBudget_le_of_shared p q ⟨i, j, hEq⟩)
  · simpa only [z, f, Category.assoc] using hy

/-- The closed locus of shared support between the two inputs has dimension
at most twice the total length minus one. -/
theorem orderedUnionTripleOverlap_topologicalKrullDim_le :
    topologicalKrullDim (orderedUnionTripleOverlap K hn hm h) ≤ (2 * (n + m) - 1 : ℕ) := by
  rw [topologicalKrullDim_orderedUnionTripleOverlap K hn hm h]
  exact iSup_le fun ij ↦ orderedUnionTripleCollision_topologicalKrullDim_le K hn hm h ij.1 ij.2

/-- Shared input support has dimension strictly below the expected
dimension of the ordered intersection. -/
theorem orderedUnionTripleOverlap_topologicalKrullDim_lt :
    topologicalKrullDim (orderedUnionTripleOverlap K hn hm h) < (2 * (n + m) : ℕ) := by
  apply (orderedUnionTripleOverlap_topologicalKrullDim_le K hn hm h).trans_lt
  exact_mod_cast (Nat.sub_lt (show 0 < 2 * (n + m) by omega) Nat.zero_lt_one)

end

end QtSelection.Geometry.MonomialChart.Atlas
