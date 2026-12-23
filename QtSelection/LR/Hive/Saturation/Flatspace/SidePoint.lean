import QtSelection.LR.Hive.Saturation.Flatspace.ExposureGeometry
import QtSelection.LR.Hive.Saturation.Flatspace.BorderSides

/-!
# Lattice points strictly inside a long side

The first lattice step from the starting corner of a side of length at
least two belongs to the relative interior of that side.
-/

namespace QtSelection.LR.Hive.Saturation.HexagonalRegion

/-- Every side of length at least two contains a lattice point on exactly
that support of a full-dimensional lattice polygon. -/
theorem exists_strictSidePoint_of_two_le_length {H : HexagonalRegion} (h : H.TightBounds)
    (hJ : H.minJ < H.maxJ) (hI : H.minI < H.maxI) (hD : H.minD < H.maxD)
    (k : Fin 6) (hk : 2 ≤ H.sideLengths k) : ∃ j i : ℤ, H.StrictSidePoint k j i := by
  have hk' : 2 ≤ H.sideLengthInt k := by
    rw [← H.sideLengths_cast h k]
    exact_mod_cast hk
  have h₀ := H.corners_closed h 0
  have h₁ := H.corners_closed h 1
  have h₂ := H.corners_closed h 2
  have h₃ := H.corners_closed h 3
  have h₄ := H.corners_closed h 4
  have h₅ := H.corners_closed h 5
  simp [corners, Closed] at h₀ h₁ h₂ h₃ h₄ h₅
  fin_cases k
  · refine ⟨H.minJ + 1, H.minI, ?_⟩
    simp [sideLengthInt] at hk'
    refine ⟨by simp only [Closed]; omega, by simp [OnSide], ?_⟩
    intro l hl
    fin_cases l <;> simp [OnSide] at hl ⊢ <;> omega
  · refine ⟨H.minI - H.minD + 1, H.minI + 1, ?_⟩
    simp [sideLengthInt] at hk'
    refine ⟨by simp only [Closed]; omega, by simp [OnSide], ?_⟩
    intro l hl
    fin_cases l <;> simp [OnSide] at hl ⊢ <;> omega
  · refine ⟨H.maxJ, H.maxJ + H.minD + 1, ?_⟩
    simp [sideLengthInt] at hk'
    refine ⟨by simp only [Closed]; omega, by simp [OnSide], ?_⟩
    intro l hl
    fin_cases l <;> simp [OnSide] at hl ⊢ <;> omega
  · refine ⟨H.maxJ - 1, H.maxI, ?_⟩
    simp [sideLengthInt] at hk'
    refine ⟨by simp only [Closed]; omega, by simp [OnSide], ?_⟩
    intro l hl
    fin_cases l <;> simp [OnSide] at hl ⊢ <;> omega
  · refine ⟨H.maxI - H.maxD - 1, H.maxI - 1, ?_⟩
    simp [sideLengthInt] at hk'
    refine ⟨by simp only [Closed]; omega, by simp [OnSide], ?_⟩
    intro l hl
    fin_cases l <;> simp [OnSide] at hl ⊢ <;> omega
  · refine ⟨H.minJ, H.minJ + H.maxD - 1, ?_⟩
    simp [sideLengthInt] at hk'
    refine ⟨by simp only [Closed]; omega, by simp [OnSide], ?_⟩
    intro l hl
    fin_cases l <;> simp [OnSide] at hl ⊢ <;> omega

/-- If a side midpoint is off the hive boundary, so is every lattice point
strictly inside that side. -/
theorem strictSidePoint_coordinates_inside {H : HexagonalRegion} {n : ℕ}
    (hBox : H.InsideTriangle n) {k : Fin 6} {j i : ℤ} (hp : H.StrictSidePoint k j i)
    (hMid : let a := H.corners k; let b := H.corners (k + 1)
      0 < a.1 + b.1 ∧ a.1 + b.1 < a.2 + b.2 ∧ a.2 + b.2 < 2 * (n : ℤ)) :
    0 < j ∧ j < i ∧ i < n := by
  obtain ⟨hClosed, hSide, hStrict⟩ := hp
  simp only [InsideTriangle] at hBox
  simp only [Closed] at hClosed
  refine ⟨?_, ?_, ?_⟩
  · by_cases hk : k = 5
    · subst k
      simp [corners, Fin.add_def] at hMid
      simp [OnSide] at hSide
      omega
    · have hNot := hStrict 5 (Ne.symm hk)
      simp [OnSide] at hNot
      omega
  · by_cases hk : k = 1
    · subst k
      simp [corners, Fin.add_def] at hMid
      simp [OnSide] at hSide
      omega
    · have hNot := hStrict 1 (Ne.symm hk)
      simp [OnSide] at hNot
      omega
  · by_cases hk : k = 3
    · subst k
      simp [corners, Fin.add_def] at hMid
      simp [OnSide] at hSide
      omega
    · have hNot := hStrict 3 (Ne.symm hk)
      simp [OnSide] at hNot
      omega

/-- On a regular hive border, every long affine side contains a strict
side point which is an interior vertex of the large triangle. -/
theorem exists_interior_vertex_on_long_side {n : ℕ} (h : Hive n ℝ)
    (hReg : RegularBoundary (boundary h)) {H : HexagonalRegion} (a : AffineLabel)
    (hBox : H.InsideTriangle n) (hT : H.TightBounds)
    (hJ : H.minJ < H.maxJ) (hI : H.minI < H.maxI) (hD : H.minD < H.maxD)
    (hAgree : ∀ p, H.Closed (coordJ p) (coordI p) → a.atVertex p = h.val p)
    (k : Fin 6) (hk : 2 ≤ H.sideLengths k) :
    ∃ p : Vertex n, IsInterior p ∧ H.StrictSidePoint k (coordJ p) (coordI p) := by
  obtain ⟨j, i, hp⟩ := exists_strictSidePoint_of_two_le_length hT hJ hI hD k hk
  have hMid := long_side_midpoint_inside h hReg H a hBox hT hAgree k hk
  obtain ⟨hj, hji, hin⟩ := strictSidePoint_coordinates_inside hBox hp hMid
  have hjN : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
  have hiN : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by omega)
  let p := Vertex.chart n j.toNat i.toNat (by omega) (by omega)
  have hJp : coordJ p = j := hjN
  have hIp : coordI p = i := hiN
  refine ⟨p, ⟨?_, ?_, ?_⟩, by rwa [hJp, hIp]⟩
  · intro hp0
    have hEq : j.toNat = 0 := congrArg Fin.val hp0
    omega
  · change j.toNat < i.toNat
    omega
  · intro hpn
    have hEq : i.toNat = n := congrArg Fin.val hpn
    omega

end QtSelection.LR.Hive.Saturation.HexagonalRegion
