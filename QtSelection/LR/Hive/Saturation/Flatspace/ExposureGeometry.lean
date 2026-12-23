import QtSelection.LR.Hive.Saturation.Flatspace.PolygonSides

/-!
# Which lattice points of a marked flatspace remain exposed

Marking a side means selecting the tile across it. The cyclic incidence
of the six supporting lines determines which points can be on the
boundary of the resulting union.
-/

namespace QtSelection.LR.Hive.Saturation

namespace SideLengths

/-- Each absent direction has an adjoining marked side. -/
def Covers (w : SideLengths) (M : Finset (Fin 6)) : Prop :=
  ∀ k, w k = 0 → k - 1 ∈ M ∨ k + 1 ∈ M

end SideLengths

namespace HexagonalRegion

/-- Membership in a supporting line, in the cyclic order of `sideLengths`. -/
def OnSide (H : HexagonalRegion) (k : Fin 6) (j i : ℤ) : Prop :=
  ![i = H.minI, i - j = H.minD, j = H.maxJ, i = H.maxI, i - j = H.maxD, j = H.minJ] k

/-- A point in the closed region lying on just the specified support line. -/
def StrictSidePoint (H : HexagonalRegion) (k : Fin 6) (j i : ℤ) : Prop :=
  H.Closed j i ∧ H.OnSide k j i ∧ ∀ l, l ≠ k → ¬ H.OnSide l j i

/-- An exposed side has positive length and is unmarked. -/
def exposure (H : HexagonalRegion) (M : Finset (Fin 6)) : SideExposure where
  minJ := 0 < H.sideLengths 5 ∧ 5 ∉ M
  maxJ := 0 < H.sideLengths 2 ∧ 2 ∉ M
  minI := 0 < H.sideLengths 0 ∧ 0 ∉ M
  maxI := 0 < H.sideLengths 3 ∧ 3 ∉ M
  minD := 0 < H.sideLengths 1 ∧ 1 ∉ M
  maxD := 0 < H.sideLengths 4 ∧ 4 ∉ M

private theorem exists_fin_six_iff (P : Fin 6 → Prop) :
    (∃ k, P k) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 ∨ P 4 ∨ P 5 := by
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k <;> tauto
  · rintro (h | h | h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩

theorem exposedAt_exposure_iff {H : HexagonalRegion} (M : Finset (Fin 6)) (j i : ℤ) :
    H.ExposedAt (H.exposure M) j i ↔ ∃ k, 0 < H.sideLengths k ∧ k ∉ M ∧ H.OnSide k j i := by
  constructor
  · rintro (h | h | h | h | h | h)
    · exact ⟨5, h.1.1, h.1.2, h.2⟩
    · exact ⟨2, h.1.1, h.1.2, h.2⟩
    · exact ⟨0, h.1.1, h.1.2, h.2⟩
    · exact ⟨3, h.1.1, h.1.2, h.2⟩
    · exact ⟨1, h.1.1, h.1.2, h.2⟩
    · exact ⟨4, h.1.1, h.1.2, h.2⟩
  · rintro ⟨k, hPos, hM, hSide⟩
    rcases finSixCases k with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨⟨hPos, hM⟩, hSide⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hPos, hM⟩, hSide⟩))))
    · exact Or.inr (Or.inl ⟨⟨hPos, hM⟩, hSide⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hPos, hM⟩, hSide⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hPos, hM⟩, hSide⟩))))
    · exact Or.inl ⟨⟨hPos, hM⟩, hSide⟩

/-- Covering every absent side forbids any sharp corner with two exposed sides. -/
theorem not_sharpExposedAt_of_covers {H : HexagonalRegion} (hTight : H.TightBounds)
    (M : Finset (Fin 6)) (hCover : H.sideLengths.Covers M)
    {j i : ℤ} (hClosed : H.Closed j i) :
    ¬ H.SharpExposedAt (H.exposure M) j i := by
  intro h
  simp only [SharpExposedAt, exposure] at h
  rcases h with
    ⟨h₅, h₃, hJ, hI⟩ | ⟨h₂, h₀, hJ, hI⟩ | ⟨h₅, h₁, hJ, hD⟩ |
    ⟨h₂, h₄, hJ, hD⟩ | ⟨h₀, h₄, hI, hD⟩ | ⟨h₃, h₁, hI, hD⟩
  · have hZero : H.sideLengths 4 = 0 := by
      have h := H.sideLengths_cast hTight 4
      simp [sideLengthInt, Closed] at h hClosed
      omega
    have hM := hCover 4 hZero
    norm_num [Fin.add_def, Fin.sub_def] at hM
    exact hM.elim h₃.2 h₅.2
  · have hZero : H.sideLengths 1 = 0 := by
      have h := H.sideLengths_cast hTight 1
      simp [sideLengthInt, Closed] at h hClosed
      omega
    have hM := hCover 1 hZero
    norm_num [Fin.add_def, Fin.sub_def] at hM
    exact hM.elim h₀.2 h₂.2
  · have hZero : H.sideLengths 0 = 0 := by
      have h := H.sideLengths_cast hTight 0
      simp [sideLengthInt, Closed] at h hClosed
      omega
    have hM := hCover 0 hZero
    norm_num [Fin.add_def, Fin.sub_def] at hM
    exact hM.elim h₅.2 h₁.2
  · have hZero : H.sideLengths 3 = 0 := by
      have h := H.sideLengths_cast hTight 3
      simp [sideLengthInt, Closed] at h hClosed
      omega
    have hM := hCover 3 hZero
    norm_num [Fin.add_def, Fin.sub_def] at hM
    exact hM.elim h₂.2 h₄.2
  · have hZero : H.sideLengths 5 = 0 := by
      have h := H.sideLengths_cast hTight 5
      simp [sideLengthInt, Closed] at h hClosed
      omega
    have hM := hCover 5 hZero
    norm_num [Fin.add_def, Fin.sub_def] at hM
    exact hM.elim h₄.2 h₀.2
  · have hZero : H.sideLengths 2 = 0 := by
      have h := H.sideLengths_cast hTight 2
      simp [sideLengthInt, Closed] at h hClosed
      omega
    have hM := hCover 2 hZero
    norm_num [Fin.add_def, Fin.sub_def] at hM
    exact hM.elim h₁.2 h₃.2

/-- At a closed point that is not sharp, each active support line has
positive side length. -/
theorem sideLength_pos_of_onSide_of_not_sharpAt {H : HexagonalRegion} (hTight : H.TightBounds)
    {j i : ℤ} (hClosed : H.Closed j i) (hSharp : ¬ H.SharpAt j i) (k : Fin 6)
    (hk : H.OnSide k j i) : 0 < H.sideLengths k := by
  have hLength := H.sideLengths_cast hTight k
  rcases finSixCases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sideLengthInt, OnSide, Closed, SharpAt] at hLength hk hClosed hSharp <;> omega

private theorem adjacent_of_two_onSide_of_not_sharpAt {H : HexagonalRegion}
    (hWidths : H.minJ < H.maxJ ∧ H.minI < H.maxI ∧ H.minD < H.maxD)
    {j i : ℤ} (hSharp : ¬ H.SharpAt j i) {k l : Fin 6} (hkl : k ≠ l)
    (hk : H.OnSide k j i) (hl : H.OnSide l j i) : l = k + 1 ∨ k = l + 1 := by
  rcases finSixCases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases finSixCases l with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact (hkl rfl).elim
    | left; decide
    | right; decide
    | exfalso
      simp [OnSide, SharpAt] at hk hl hSharp
      omega

/-- A non-sharp closed point with no exposed side is either in the strict
interior or in just one marked side when successive marks are excluded. -/
theorem interior_or_marked_strictSidePoint {H : HexagonalRegion} (hTight : H.TightBounds)
    (hWidths : H.minJ < H.maxJ ∧ H.minI < H.maxI ∧ H.minD < H.maxD)
    (M : Finset (Fin 6)) (hSeparated : ∀ k ∈ M, k + 1 ∉ M) {j i : ℤ}
    (hClosed : H.Closed j i) (hSharp : ¬ H.SharpAt j i)
    (hNoExposure : ¬ H.ExposedAt (H.exposure M) j i) :
    H.Interior j i ∨ ∃ k ∈ M, H.StrictSidePoint k j i := by
  have hMark (k : Fin 6) (hk : H.OnSide k j i) : k ∈ M := by
    by_contra hkM
    have hLength := sideLength_pos_of_onSide_of_not_sharpAt hTight hClosed hSharp k hk
    exact hNoExposure ((exposedAt_exposure_iff M j i).mpr ⟨k, hLength, hkM, hk⟩)
  by_cases hInt : H.Interior j i
  · exact Or.inl hInt
  right
  have hSide : ∃ k, H.OnSide k j i := by
    rw [exists_fin_six_iff]
    simp [OnSide, Closed, Interior] at hClosed hInt ⊢
    omega
  obtain ⟨k, hk⟩ := hSide
  have hkM := hMark k hk
  refine ⟨k, hkM, hClosed, hk, fun l hNe hl => ?_⟩
  have hlM := hMark l hl
  rcases adjacent_of_two_onSide_of_not_sharpAt hWidths hSharp (Ne.symm hNe) hk hl with he | he
  · exact hSeparated k hkM (he ▸ hlM)
  · exact hSeparated l hlM (he ▸ hkM)

end HexagonalRegion
end QtSelection.LR.Hive.Saturation
