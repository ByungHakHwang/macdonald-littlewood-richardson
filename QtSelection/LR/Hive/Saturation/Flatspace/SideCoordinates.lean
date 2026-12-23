import QtSelection.LR.Hive.Saturation.Flatspace.PolygonSides

/-!
# Coordinates of the oriented sides of a lattice polygon

The normal coordinate cuts out the side by a supporting equality.
The tangential coordinate increases in the boundary traversal order.
Both coordinates change sign on the opposite parallel side.
-/

namespace QtSelection.LR.Hive.Saturation.HexagonalRegion

/-- Outward integer normal to each side, in boundary traversal order. -/
def sideNormal : Fin 6 → ℤ × ℤ :=
  ![(0, -1), (1, -1), (1, 0), (0, 1), (-1, 1), (-1, 0)]

/-- The outward normal coordinate of a lattice point. -/
def normalValue (k : Fin 6) (p : ℤ × ℤ) : ℤ :=
  (sideNormal k).1 * p.1 + (sideNormal k).2 * p.2

/-- The value of the normal coordinate attained on the indicated side. -/
def supportValue (H : HexagonalRegion) : Fin 6 → ℤ :=
  ![-H.minI, -H.minD, H.maxJ, H.maxI, H.maxD, -H.minJ]

/-- Unit-speed increasing coordinate along an oriented side. -/
def tangentValue (k : Fin 6) (p : ℤ × ℤ) : ℤ :=
  ![p.1, p.1, p.2, -p.1, -p.1, -p.2] k

theorem sideNormal_nonzero (k : Fin 6) : (sideNormal k).1 ≠ 0 ∨ (sideNormal k).2 ≠ 0 := by
  fin_cases k <;> decide

theorem normalValue_opposite (k : Fin 6) (p : ℤ × ℤ) :
    normalValue (k + 3) p = -normalValue k p := by
  fin_cases k <;> simp [normalValue, sideNormal, Fin.add_def] <;> omega

theorem tangentValue_opposite (k : Fin 6) (p : ℤ × ℤ) :
    tangentValue (k + 3) p = -tangentValue k p := by
  fin_cases k <;> simp [tangentValue, Fin.add_def]

theorem point_eq_of_normal_tangent_eq (k : Fin 6) {p q : ℤ × ℤ}
    (hN : normalValue k p = normalValue k q) (hT : tangentValue k p = tangentValue k q) : p = q := by
  fin_cases k <;> simp [normalValue, sideNormal, tangentValue] at hN hT <;>
    exact Prod.ext (by omega) (by omega)

theorem normalValue_le_supportValue (H : HexagonalRegion) (k : Fin 6) {p : ℤ × ℤ}
    (hp : H.Closed p.1 p.2) : normalValue k p ≤ H.supportValue k := by
  fin_cases k <;> simp [normalValue, sideNormal, supportValue, Closed] at * <;> omega

theorem normalValue_corner (H : HexagonalRegion) (k : Fin 6) :
    normalValue k (H.corners k) = H.supportValue k := by
  fin_cases k <;> simp [normalValue, sideNormal, corners, supportValue]
  omega

theorem normalValue_nextCorner (H : HexagonalRegion) (k : Fin 6) :
    normalValue k (H.corners (k + 1)) = H.supportValue k := by
  fin_cases k <;> simp [normalValue, sideNormal, corners, supportValue, Fin.add_def]

theorem sideLengthInt_eq_tangent_sub (H : HexagonalRegion) (k : Fin 6) :
    H.sideLengthInt k = tangentValue k (H.corners (k + 1)) - tangentValue k (H.corners k) := by
  fin_cases k <;> simp [sideLengthInt, tangentValue, corners, Fin.add_def] <;> omega

theorem tangent_bounds_of_on_support (H : HexagonalRegion) (h : H.TightBounds)
    (k : Fin 6) {p : ℤ × ℤ} (hp : H.Closed p.1 p.2) (hN : normalValue k p = H.supportValue k) :
    tangentValue k (H.corners k) ≤ tangentValue k p ∧
      tangentValue k p ≤ tangentValue k (H.corners (k + 1)) := by
  have h₀ := H.corners_closed h 0
  have h₁ := H.corners_closed h 1
  have h₂ := H.corners_closed h 2
  have h₃ := H.corners_closed h 3
  have h₄ := H.corners_closed h 4
  have h₅ := H.corners_closed h 5
  fin_cases k <;>
    simp [normalValue, sideNormal, tangentValue, supportValue, corners, Closed, Fin.add_def] at * <;>
    omega

/-- A polygon of positive width has a point strictly inside each of its
supporting half-planes. -/
theorem exists_normalValue_lt (H : HexagonalRegion) (h : H.TightBounds)
    (hJ : H.minJ < H.maxJ) (hI : H.minI < H.maxI) (hD : H.minD < H.maxD) (k : Fin 6) :
    ∃ p : ℤ × ℤ, H.Closed p.1 p.2 ∧ normalValue k p < H.supportValue k := by
  refine ⟨H.corners (k + 3), H.corners_closed h _, ?_⟩
  fin_cases k <;> simp [normalValue, sideNormal, supportValue, corners, Fin.add_def] <;> omega

/-- Equality of full opposite side slices identifies the endpoints in
reverse order and preserves length. -/
theorem opposite_corners_eq (H H' : HexagonalRegion) (h : H.TightBounds) (h' : H'.TightBounds)
    (k : Fin 6) (hNorm : H'.supportValue (k + 3) = -H.supportValue k)
    (hSlice : ∀ p : ℤ × ℤ, normalValue k p = H.supportValue k →
      (H.Closed p.1 p.2 ↔ H'.Closed p.1 p.2)) :
    H'.corners (k + 3) = H.corners (k + 1) ∧
      H'.corners (k + 3 + 1) = H.corners k ∧ H'.sideLengths (k + 3) = H.sideLengths k := by
  let p := H.corners k
  let q := H.corners (k + 1)
  let p' := H'.corners (k + 3)
  let q' := H'.corners (k + 3 + 1)
  have hp : normalValue k p = H.supportValue k := H.normalValue_corner k
  have hq : normalValue k q = H.supportValue k := H.normalValue_nextCorner k
  have hp' : normalValue (k + 3) p' = H'.supportValue (k + 3) := H'.normalValue_corner _
  have hq' : normalValue (k + 3) q' = H'.supportValue (k + 3) := H'.normalValue_nextCorner _
  have hp₀ : normalValue (k + 3) p = H'.supportValue (k + 3) := by
    rw [normalValue_opposite, hp, hNorm]
  have hq₀ : normalValue (k + 3) q = H'.supportValue (k + 3) := by
    rw [normalValue_opposite, hq, hNorm]
  have hp'₀ : normalValue k p' = H.supportValue k := by
    rw [normalValue_opposite, hNorm] at hp'
    omega
  have hq'₀ : normalValue k q' = H.supportValue k := by
    rw [normalValue_opposite, hNorm] at hq'
    omega
  have hQ := H'.tangent_bounds_of_on_support h' (k + 3) ((hSlice q hq).mp (H.corners_closed h _)) hq₀
  have hP := H'.tangent_bounds_of_on_support h' (k + 3) ((hSlice p hp).mp (H.corners_closed h _)) hp₀
  have hQ' := H.tangent_bounds_of_on_support h k ((hSlice q' hq'₀).mpr (H'.corners_closed h' _)) hq'₀
  have hP' := H.tangent_bounds_of_on_support h k ((hSlice p' hp'₀).mpr (H'.corners_closed h' _)) hp'₀
  change tangentValue (k + 3) p' ≤ tangentValue (k + 3) q ∧ _ at hQ
  change _ ∧ tangentValue (k + 3) p ≤ tangentValue (k + 3) q' at hP
  change tangentValue k p ≤ tangentValue k q' ∧ _ at hQ'
  change _ ∧ tangentValue k p' ≤ tangentValue k q at hP'
  simp only [tangentValue_opposite] at hQ hP
  have hEq₁ : p' = q := point_eq_of_normal_tangent_eq k (hp'₀.trans hq.symm) (by omega)
  have hEq₂ : q' = p := point_eq_of_normal_tangent_eq k (hq'₀.trans hp.symm) (by omega)
  refine ⟨hEq₁, hEq₂, ?_⟩
  apply Int.ofNat_inj.mp
  rw [H'.sideLengths_cast h', H.sideLengths_cast h]
  rw [H'.sideLengthInt_eq_tangent_sub, H.sideLengthInt_eq_tangent_sub]
  change tangentValue (k + 3) q' - tangentValue (k + 3) p' = tangentValue k q - tangentValue k p
  rw [hEq₁, hEq₂, tangentValue_opposite, tangentValue_opposite]
  omega

end QtSelection.LR.Hive.Saturation.HexagonalRegion
