import QtSelection.Geometry.MonomialTangent.TracePairingFamilyWeights
import QtSelection.Geometry.Replication.TorusProjection

/-!
# Testing a lower corner direction against the graph tangent
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialTangent Replication

variable (K : Type*) [Field K] (D : Role → YoungDiagram)

local notation "T" => DiagramTangentFamily K D
local notation "L" => tangentFamilySector K D (-1) 0
local notation "U" => tangentFamilySector K D 0 (-1)

/-- A bilinear form whose nonzero pairings require complementary bidegrees. -/
def PairsComplementaryDegrees (form : LinearMap.BilinForm K T) : Prop :=
  ∀ (d e : ℤ × ℤ) (x y : T), x ∈ tangentFamilySector K D d.1 d.2 →
    y ∈ tangentFamilySector K D e.1 e.2 → d + e ≠ (-1, -1) → form x y = 0

private theorem corner_projected_pairing_zero (form : LinearMap.BilinForm K T)
    (hWeight : PairsComplementaryDegrees K D form) (V : Submodule K T)
    (hProject : ∀ d y, y ∈ V → tangentFamilyDegreeProject K D d y ∈ V)
    (x : T) (hx : x ∈ L) (hOrth : ∀ y ∈ V, y ∈ U → form x y = 0)
    (y : T) (hy : y ∈ V) (d : ℤ × ℤ) :
    form x (tangentFamilyDegreeProject K D d y) = 0 := by
  rcases eq_or_ne d (0, -1) with rfl | hd
  · exact hOrth _ (hProject (0, -1) y hy)
      (tangentFamilyDegreeProject_mem_sector K D (0, -1) y)
  · apply hWeight (-1, 0) d x _ hx (tangentFamilyDegreeProject_mem_sector K D d y)
    intro h
    exact hd (add_left_cancel (show (-1, 0) + d = (-1, 0) + (0, -1) from h))

/-- For a weight-compatible form, a lower corner pairs trivially with a
degree-stable subspace if it pairs trivially with its upper corner. -/
theorem lowerCorner_orthogonal_of_upperCorner_of_weight (form : LinearMap.BilinForm K T)
    (hWeight : PairsComplementaryDegrees K D form) (V : Submodule K T)
    (hProject : ∀ d y, y ∈ V → tangentFamilyDegreeProject K D d y ∈ V)
    (x : T) (hx : x ∈ L) (hOrth : ∀ y ∈ V, y ∈ U → form x y = 0) :
    ∀ y ∈ V, form x y = 0 := by
  intro y hy
  rw [← sum_tangentFamilyDegreeProject K D y, map_sum]
  exact Finset.sum_eq_zero fun d _ ↦
    corner_projected_pairing_zero K D form hWeight V hProject x hx hOrth y hy d.val

end QtSelection.Geometry.HamiltonianFlow
