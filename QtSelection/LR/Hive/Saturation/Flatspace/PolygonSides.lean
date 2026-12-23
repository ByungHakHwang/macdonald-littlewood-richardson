import QtSelection.LR.Hive.Saturation.Flatspace.ExposedSides
import QtSelection.LR.Hive.Saturation.Flatspace.SideCycle

/-!
# Side lengths of a lattice flatspace

When all six bounds of a lattice polygon are attained, the intersections of
consecutive supporting lines are in the polygon, and may coincide. This
provides the side intervals, their lengths, and their balance equations.
-/

namespace QtSelection.LR.Hive.Saturation

theorem finSixCases (k : Fin 6) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  fin_cases k <;> decide

namespace HexagonalRegion

/-- Every bounding line contains a lattice point of the polygon. -/
structure TightBounds (H : HexagonalRegion) : Prop where
  minJ : ∃ i, H.Closed H.minJ i
  maxJ : ∃ i, H.Closed H.maxJ i
  minI : ∃ j, H.Closed j H.minI
  maxI : ∃ j, H.Closed j H.maxI
  minD : ∃ j, H.Closed j (j + H.minD)
  maxD : ∃ j, H.Closed j (j + H.maxD)

/-- The consecutive supporting-line intersections. Repeated vertices encode
the sides of length zero. -/
def corners (H : HexagonalRegion) : Fin 6 → ℤ × ℤ :=
  ![(H.minJ, H.minI), (H.minI - H.minD, H.minI), (H.maxJ, H.maxJ + H.minD),
    (H.maxJ, H.maxI), (H.maxI - H.maxD, H.maxI), (H.minJ, H.minJ + H.maxD)]

theorem corners_closed {H : HexagonalRegion} (h : H.TightBounds) (k : Fin 6) :
    H.Closed (H.corners k).1 (H.corners k).2 := by
  obtain ⟨i₀, hJ₀⟩ := h.minJ
  obtain ⟨i₁, hJ₁⟩ := h.maxJ
  obtain ⟨j₀, hI₀⟩ := h.minI
  obtain ⟨j₁, hI₁⟩ := h.maxI
  obtain ⟨jd₀, hD₀⟩ := h.minD
  obtain ⟨jd₁, hD₁⟩ := h.maxD
  fin_cases k <;>
    simp [corners, Closed] at * <;> omega

/-- The length in each of the directions of `SideLengths`. -/
def sideLengthInt (H : HexagonalRegion) : Fin 6 → ℤ :=
  ![H.minI - H.minD - H.minJ, H.maxJ - (H.minI - H.minD),
    H.maxI - (H.maxJ + H.minD), H.maxJ - (H.maxI - H.maxD),
    H.maxI - H.maxD - H.minJ, H.minJ + H.maxD - H.minI]

/-- Side lengths as natural numbers, for a polygon with attainable bounds. -/
def sideLengths (H : HexagonalRegion) : SideLengths := fun k ↦ (H.sideLengthInt k).toNat

theorem sideLengthInt_nonneg {H : HexagonalRegion} (h : H.TightBounds) (k : Fin 6) :
    0 ≤ H.sideLengthInt k := by
  have h₀ := H.corners_closed h 0
  have h₁ := H.corners_closed h 1
  have h₂ := H.corners_closed h 2
  have h₃ := H.corners_closed h 3
  have h₄ := H.corners_closed h 4
  fin_cases k <;>
    simp [sideLengthInt, corners, Closed] at * <;> omega

theorem sideLengths_cast {H : HexagonalRegion} (h : H.TightBounds) (k : Fin 6) :
    (H.sideLengths k : ℤ) = H.sideLengthInt k :=
  Int.toNat_of_nonneg (H.sideLengthInt_nonneg h k)

theorem sideLengths_closed {H : HexagonalRegion} (h : H.TightBounds) : H.sideLengths.Closed := by
  have h₀ := H.sideLengths_cast h 0
  have h₁ := H.sideLengths_cast h 1
  have h₂ := H.sideLengths_cast h 2
  have h₃ := H.sideLengths_cast h 3
  have h₄ := H.sideLengths_cast h 4
  have h₅ := H.sideLengths_cast h 5
  simp [sideLengthInt] at h₀ h₁ h₂ h₃ h₄ h₅
  constructor <;> omega

theorem isBlunt_iff_sideLengths_pos {H : HexagonalRegion} (h : H.TightBounds) :
    H.IsBlunt ↔ ∀ k, 0 < H.sideLengths k := by
  constructor
  · intro hBlunt k
    have hCast := H.sideLengths_cast h k
    rcases finSixCases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sideLengthInt, IsBlunt] at hBlunt hCast <;> omega
  · intro hPos
    have h₀ := H.sideLengths_cast h 0
    have h₁ := H.sideLengths_cast h 1
    have h₂ := H.sideLengths_cast h 2
    have h₃ := H.sideLengths_cast h 3
    have h₄ := H.sideLengths_cast h 4
    have h₅ := H.sideLengths_cast h 5
    unfold IsBlunt
    simp [sideLengthInt] at h₀ h₁ h₂ h₃ h₄ h₅
    exact ⟨by have := hPos 0; omega, by have := hPos 1; omega,
      by have := hPos 5; omega, by have := hPos 4; omega,
      by have := hPos 2; omega, by have := hPos 3; omega⟩

/-- A polygon with unit-length bounds and two coordinate widths of at least
two has all six sides present. -/
theorem all_sideLengths_eq_one_of_two_wide (H : HexagonalRegion) (h : H.TightBounds)
    (hShort : ∀ k, H.sideLengths k ≤ 1)
    (hWide : (H.minJ + 2 ≤ H.maxJ ∧ H.minI + 2 ≤ H.maxI) ∨
      (H.minJ + 2 ≤ H.maxJ ∧ H.minD + 2 ≤ H.maxD) ∨
      (H.minI + 2 ≤ H.maxI ∧ H.minD + 2 ≤ H.maxD)) :
    ∀ k, H.sideLengths k = 1 := by
  have h₀ := H.sideLengths_cast h 0
  have h₁ := H.sideLengths_cast h 1
  have h₂ := H.sideLengths_cast h 2
  have h₃ := H.sideLengths_cast h 3
  have h₄ := H.sideLengths_cast h 4
  have h₅ := H.sideLengths_cast h 5
  have hS₀ := hShort 0
  have hS₁ := hShort 1
  have hS₂ := hShort 2
  have hS₃ := hShort 3
  have hS₄ := hShort 4
  have hS₅ := hShort 5
  simp [sideLengthInt] at h₀ h₁ h₂ h₃ h₄ h₅
  intro k
  rcases finSixCases k with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end HexagonalRegion

namespace SideLengths

/-- A triangle can omit either of the two alternating triples of directions. -/
def HasAlternatingMissing (w : SideLengths) : Prop :=
  (w 0 = 0 ∧ w 2 = 0 ∧ w 4 = 0) ∨ (w 1 = 0 ∧ w 3 = 0 ∧ w 5 = 0)

/-- A parallelogram omits a pair of opposite directions. -/
def HasOppositeMissing (w : SideLengths) : Prop :=
  (w 0 = 0 ∧ w 3 = 0) ∨ (w 1 = 0 ∧ w 4 = 0) ∨ (w 2 = 0 ∧ w 5 = 0)

/-- Except in the triangular and parallelogram cases, every side of maximum
length is incident to each corner formed by a missing direction. -/
theorem longest_adjoins_every_missing (w : SideLengths) (hw : w.Closed)
    (hTri : ¬ w.HasAlternatingMissing) (hPara : ¬ w.HasOppositeMissing)
    (k l : Fin 6) (hk : w k = 0) (hl : ∀ j, w j ≤ w l) :
    l = k - 1 ∨ l = k + 1 := by
  rcases hw with ⟨hJ, hI⟩
  have h₀ := hl 0
  have h₁ := hl 1
  have h₂ := hl 2
  have h₃ := hl 3
  have h₄ := hl 4
  have h₅ := hl 5

  rcases finSixCases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases finSixCases l with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | left; decide
    | right; decide
    | exfalso
      simp only [HasAlternatingMissing, HasOppositeMissing] at hTri hPara
      omega

end SideLengths

end QtSelection.LR.Hive.Saturation
