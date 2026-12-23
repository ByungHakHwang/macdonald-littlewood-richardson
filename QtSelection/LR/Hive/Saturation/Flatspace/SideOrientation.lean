import QtSelection.LR.Hive.Saturation.Flatspace.SideMarks

/-!
# Ordering sides in a moving direction

A long-side sweep crosses a flatspace from an entering side to a leaving
side. The appropriate linear coordinate of each side midpoint gives a
strictly increasing rank along such a traversal.
-/

namespace QtSelection.LR.Hive.Saturation

/-- A sweep can move in any of the three lattice directions. -/
inductive MotionDirection where
  | j
  | i
  | diagonal
  deriving DecidableEq

namespace MotionDirection

/-- The corresponding direction in the six-direction polygon notation. -/
def code : MotionDirection → Fin 6
  | .j => 0
  | .diagonal => 1
  | .i => 2

/-- A side across which the sweep enters the patch. -/
def entering : MotionDirection → Fin 6 → Prop
  | .j, k => k = 5 ∨ k = 4
  | .i, k => k = 0 ∨ k = 1
  | .diagonal, k => k = 5 ∨ k = 0

/-- A side across which the sweep leaves the patch. -/
def leaving : MotionDirection → Fin 6 → Prop
  | .j, k => k = 2 ∨ k = 1
  | .i, k => k = 3 ∨ k = 4
  | .diagonal, k => k = 2 ∨ k = 3

/-- Linear coordinate increasing in the moving direction. -/
def pointLevel : MotionDirection → ℤ × ℤ → ℤ
  | .j, p => 2 * p.1 - p.2
  | .i, p => 2 * p.2 - p.1
  | .diagonal, p => p.1 + p.2

/-- Twice the level of the midpoint of the side. -/
def sideLevel (d : MotionDirection) (H : HexagonalRegion) (k : Fin 6) : ℤ :=
  d.pointLevel (H.corners k) + d.pointLevel (H.corners (k + 1))

theorem entering_opposite_iff_leaving (d : MotionDirection) (k : Fin 6) :
    d.entering (k + 3) ↔ d.leaving k := by
  cases d <;> fin_cases k <;> simp only [entering, leaving] <;> decide

theorem enters_code_iff (d : MotionDirection) (k : Fin 6) :
    SideLengths.Enters d.code k ↔ d.entering k := by
  cases d <;> fin_cases k <;> simp only [code, entering, SideLengths.Enters] <;> decide

theorem leaves_code_iff (d : MotionDirection) (k : Fin 6) :
    SideLengths.Leaves d.code k ↔ d.leaving k := by
  cases d <;> fin_cases k <;> simp only [code, leaving, SideLengths.Leaves] <;> decide

/-- Every side can be taken as an entering side for one of the moving
directions, or as a leaving side when traversed in reverse. -/
theorem exists_entering_or_leaving (k : Fin 6) :
    ∃ d : MotionDirection, d.entering k ∨ d.leaving k := by
  fin_cases k
  · exact ⟨.i, Or.inl (Or.inl rfl)⟩
  · exact ⟨.i, Or.inl (Or.inr rfl)⟩
  · exact ⟨.j, Or.inr (Or.inl rfl)⟩
  · exact ⟨.i, Or.inr (Or.inl rfl)⟩
  · exact ⟨.i, Or.inr (Or.inr rfl)⟩
  · exact ⟨.j, Or.inl (Or.inl rfl)⟩

/-- Positive entering and leaving sides are strictly ordered by midpoint
level if the patch has positive width in all three coordinates. -/
theorem sideLevel_lt (d : MotionDirection) (H : HexagonalRegion) (h : H.TightBounds)
    (hJ : H.minJ < H.maxJ) (hI : H.minI < H.maxI) (hD : H.minD < H.maxD)
    {k l : Fin 6} (hk : d.entering k) (hl : d.leaving l)
    (hK : 0 < H.sideLengths k) (hL : 0 < H.sideLengths l) :
    d.sideLevel H k < d.sideLevel H l := by
  have h₀ := H.corners_closed h 0
  have h₁ := H.corners_closed h 1
  have h₂ := H.corners_closed h 2
  have h₃ := H.corners_closed h 3
  have h₄ := H.corners_closed h 4
  have h₅ := H.corners_closed h 5
  have hkCast := H.sideLengths_cast h k
  have hlCast := H.sideLengths_cast h l
  simp [HexagonalRegion.corners, HexagonalRegion.Closed] at h₀ h₁ h₂ h₃ h₄ h₅
  cases d <;> simp only [entering, leaving] at hk hl <;>
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;>
    simp [HexagonalRegion.sideLengthInt] at hkCast hlCast <;>
    simp [sideLevel, pointLevel, HexagonalRegion.corners, Fin.add_def] <;>
    omega

end MotionDirection

end QtSelection.LR.Hive.Saturation
