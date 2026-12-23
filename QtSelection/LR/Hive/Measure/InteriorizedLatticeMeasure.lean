import QtSelection.LR.Hive.Measure.ExitFibre
import QtSelection.LR.Hive.Measure.LatticeVertexTransfers

/-!
# Moving a triangular lattice measure one step in from each side

Translate the original triangle by `(1,2)` in a triangle of size `n + 3`.
Each original exit continues for one unit to the new boundary and keeps
its density on the exterior ray there.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation

variable {n : ℕ}

namespace LatticeDensities

variable {R : Type*} [AddCommGroup R]

/-- Translate an exit index by `k` and insert zeroes before it. -/
def shiftExitCoordinate (k : ℕ) (f : ℕ → R) (i : ℕ) : R :=
  if k ≤ i then f (i - k) else 0

@[simp] theorem shiftExitCoordinate_add (k : ℕ) (f : ℕ → R) (i : ℕ) :
    shiftExitCoordinate k f (i + k) = f i := by simp [shiftExitCoordinate]

/-- Extend a lattice measure along each of the three sets of exit rays. -/
def interiorize (n : ℕ) (d : LatticeDensities R) : LatticeDensities R where
  vertical j i := if 0 < j ∧ 1 < i then
    if i = n + 2 then d.rightExit (j - 1) else d.vertical (j - 1) (i - 2) else 0
  horizontal j i := if 0 < j ∧ 1 < i then
    if j + 1 = i then d.diagonalExit (i - 2) else d.horizontal (j - 1) (i - 2) else 0
  diagonal j i := if j = 0 then shiftExitCoordinate 1 d.leftExit i else
    if 1 < i then d.diagonal (j - 1) (i - 2) else 0
  leftExit := shiftExitCoordinate 1 d.leftExit
  rightExit := shiftExitCoordinate 1 d.rightExit
  diagonalExit := shiftExitCoordinate 2 d.diagonalExit

@[simp] theorem interiorize_exits (d : LatticeDensities R) :
    (d.interiorize n).exits = (shiftExitCoordinate 1 d.leftExit,
      shiftExitCoordinate 1 d.rightExit, shiftExitCoordinate 2 d.diagonalExit) := rfl

theorem interiorize_vertical (d : LatticeDensities R) (j i : ℕ) (hi : i < n) :
    (d.interiorize n).vertical (j + 1) (i + 2) = d.vertical j i := by
  simp (disch := omega) [interiorize, hi.ne]

theorem interiorize_horizontal (d : LatticeDensities R) (j i : ℕ) (hj : j < i) :
    (d.interiorize n).horizontal (j + 1) (i + 2) = d.horizontal j i := by
  simp (disch := omega) [interiorize, hj.ne]

theorem interiorize_diagonal (d : LatticeDensities R) (j i : ℕ) :
    (d.interiorize n).diagonal (j + 1) (i + 2) = d.diagonal j i := by
  simp [interiorize]

@[simp] theorem interiorize_vertical_exit (d : LatticeDensities R) (j : ℕ) :
    (d.interiorize n).vertical (j + 1) (n + 2) = d.rightExit j := by simp [interiorize]

@[simp] theorem interiorize_horizontal_exit (d : LatticeDensities R) (i : ℕ) :
    (d.interiorize n).horizontal (i + 1) (i + 2) = d.diagonalExit i := by
  simp (disch := omega) [interiorize]

@[simp] theorem interiorize_diagonal_exit (d : LatticeDensities R) (i : ℕ) :
    (d.interiorize n).diagonal 0 (i + 1) = d.leftExit i := by simp [interiorize]

theorem Supported.interiorize {d : LatticeDensities R} (h : d.Supported n) :
    (d.interiorize n).Supported (n + 3) where
  vertical_zero j i hi := by
    simp only [LatticeDensities.interiorize]
    split_ifs <;> first | rfl | apply h.rightExit_zero; omega | apply h.vertical_zero; omega
  horizontal_zero j i hi := by
    simp only [LatticeDensities.interiorize]
    split_ifs <;> first | rfl | apply h.diagonalExit_zero; omega | apply h.horizontal_zero; omega
  diagonal_zero j i hi := by
    simp only [LatticeDensities.interiorize, shiftExitCoordinate]
    split_ifs <;> first | rfl | apply h.leftExit_zero; omega | apply h.diagonal_zero; omega
  leftExit_zero i hi := by
    simp (disch := omega) [LatticeDensities.interiorize, shiftExitCoordinate, h.leftExit_zero]
  rightExit_zero i hi := by
    simp (disch := omega) [LatticeDensities.interiorize, shiftExitCoordinate, h.rightExit_zero]
  diagonalExit_zero i hi := by
    simp (disch := omega) [LatticeDensities.interiorize, shiftExitCoordinate, h.diagonalExit_zero]
  diagonalExit_origin := by simp [LatticeDensities.interiorize, shiftExitCoordinate]

private theorem interiorize_flux₁ {d : LatticeDensities R} (h : d.Supported n) (j i : ℕ)
    (hi : i ≤ n) : (d.interiorize n).flux₁ (n + 3) (j + 1) (i + 2) = d.flux₁ n j i := by
  have hOut : (d.interiorize n).vertical (j + 1) (i + 2) =
      d.vertical j i + (if i = n then d.rightExit j else 0) := by
    by_cases hn : i = n
    · subst i
      rw [interiorize_vertical_exit, ite_eq_left rfl, h.vertical_zero j n (by omega), zero_add]
    · rw [interiorize_vertical d j i (by omega), ite_eq_right hn, add_zero]
  have hIn : (d.interiorize n).vertical (j + 1) (i + 2 - 1) =
      (if 0 < i then d.vertical j (i - 1) else 0) := by
    by_cases hz : i = 0
    · subst i
      simp [interiorize]
    · have he : i + 2 - 1 = (i - 1) + 2 := by omega
      rw [he, interiorize_vertical d j (i - 1) (by omega), ite_eq_left (by omega)]
  unfold flux₁
  rw [ite_eq_right (by omega : i + 2 ≠ n + 3), ite_eq_left (by omega : 0 < i + 2), add_zero, hOut, hIn]

private theorem interiorize_flux₂ {d : LatticeDensities R} (h : d.Supported n) (j i : ℕ)
    (hj : j ≤ i) : (d.interiorize n).flux₂ (j + 1) (i + 2) = d.flux₂ j i := by
  have hOut : (d.interiorize n).horizontal (j + 1) (i + 2) =
      d.horizontal j i + (if j = i then d.diagonalExit i else 0) := by
    by_cases hn : j = i
    · subst j
      rw [interiorize_horizontal_exit, ite_eq_left rfl, h.horizontal_zero i i (by omega), zero_add]
    · rw [interiorize_horizontal d j i (by omega), ite_eq_right hn, add_zero]
  have hIn : (d.interiorize n).horizontal (j + 1 - 1) (i + 2) =
      (if 0 < j then d.horizontal (j - 1) i else 0) := by
    by_cases hz : j = 0
    · subst j
      simp [interiorize]
    · have he : j + 1 - 1 = (j - 1) + 1 := by omega
      rw [he, interiorize_horizontal d (j - 1) i (by omega), ite_eq_left (by omega)]
  unfold flux₂
  rw [ite_eq_right (by omega : j + 1 ≠ i + 2), ite_eq_left (by omega : 0 < j + 1), add_zero, hOut, hIn]

private theorem interiorize_flux₃ (d : LatticeDensities R) (j i : ℕ) (hj : j ≤ i) :
    (d.interiorize n).flux₃ (j + 1) (i + 2) = d.flux₃ j i := by
  have hOut : (d.interiorize n).diagonal (j + 1 - 1) (i + 2 - 1) =
      (if 0 < j then d.diagonal (j - 1) (i - 1) else 0) + (if j = 0 then d.leftExit i else 0) := by
    by_cases hz : j = 0
    · subst j
      have hI : i + 2 - 1 = i + 1 := by omega
      simpa only [Nat.zero_add, Nat.sub_self, hI, Nat.lt_irrefl, ite_false, ite_true, zero_add] using
        d.interiorize_diagonal_exit (n := n) i
    · have hj' : j + 1 - 1 = (j - 1) + 1 := by omega
      have hi' : i + 2 - 1 = (i - 1) + 2 := by omega
      rw [hj', hi', interiorize_diagonal, ite_eq_left (by omega), ite_eq_right hz, add_zero]
  unfold flux₃
  rw [ite_eq_left (by omega : 0 < j + 1), ite_eq_right (by omega : j + 1 ≠ 0), add_zero, hOut, interiorize_diagonal]

private theorem interiorize_flux_left (d : LatticeDensities R) (i : ℕ) :
    (d.interiorize n).flux₁ (n + 3) 0 i = 0 ∧
      (d.interiorize n).flux₂ 0 i = 0 ∧ (d.interiorize n).flux₃ 0 i = 0 := by
  cases i <;> simp [flux₁, flux₂, flux₃, interiorize, shiftExitCoordinate]

private theorem interiorize_flux_top {d : LatticeDensities R} (h : d.Supported n) (j : ℕ)
    (hj : 0 < j) : (d.interiorize n).flux₁ (n + 3) j (n + 3) = 0 ∧
      (d.interiorize n).flux₂ j (n + 3) = 0 ∧ (d.interiorize n).flux₃ j (n + 3) = 0 := by
  have h₁ : n + 3 - 1 = n + 2 := by omega
  have h₂ : n + 3 - 2 = n + 1 := by omega
  have h₃ : n + 2 - 2 = n := by omega
  have hj₁ : 1 ≤ j := by omega
  by_cases hj₀ : j = 1 <;>
    simp (disch := omega) [flux₁, flux₂, flux₃, interiorize, shiftExitCoordinate, h₁, h₂, h₃, hj, hj₁,
      h.vertical_zero, h.horizontal_zero, h.diagonal_zero, h.leftExit_zero, h.diagonalExit_zero, hj₀]

private theorem interiorize_flux_diagonal {d : LatticeDensities R} (h : d.Supported n) (i : ℕ)
    (hi : i < n + 3) (hi₀ : 0 < i) : (d.interiorize n).flux₁ (n + 3) i i = 0 ∧
      (d.interiorize n).flux₂ i i = 0 ∧ (d.interiorize n).flux₃ i i = 0 := by
  by_cases hi₁ : i = 1
  · subst i
    simp [flux₁, flux₂, flux₃, interiorize, shiftExitCoordinate]
  · have hOne : 1 < i := by omega
    have hTwo : 2 ≤ i := by omega
    have hPred : i - 1 ≠ 0 := by omega
    by_cases hi₂ : i = 2 <;> by_cases hiN : i = n + 2 <;>
      simp (disch := omega) [flux₁, flux₂, flux₃, interiorize, shiftExitCoordinate, hi₀, hOne, hTwo, hPred,
        h.vertical_zero, h.horizontal_zero, h.diagonal_zero, h.rightExit_zero, hi₂, hiN]

/-- Continuing the exits preserves balance. The fluxes at original
vertices are unchanged, and the fluxes at new vertices are zero. -/
theorem Balanced.interiorize {d : LatticeDensities R} (hSup : d.Supported n) (h : d.Balanced n) :
    (d.interiorize n).Balanced (n + 3) := by
  intro j i hji hin
  by_cases hj : j = 0
  · subst j
    obtain ⟨hx, hy, hz⟩ := d.interiorize_flux_left (n := n) i
    rw [hx, hy, hz]
    exact ⟨rfl, rfl⟩
  by_cases hi : i = n + 3
  · subst i
    obtain ⟨hx, hy, hz⟩ := interiorize_flux_top hSup j (by omega)
    rw [hx, hy, hz]
    exact ⟨rfl, rfl⟩
  by_cases he : j = i
  · subst j
    obtain ⟨hx, hy, hz⟩ := interiorize_flux_diagonal hSup i (by omega) (by omega)
    rw [hx, hy, hz]
    exact ⟨rfl, rfl⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
  rw [interiorize_flux₁ hSup _ _ (by omega), interiorize_flux₂ hSup _ _ (by omega),
    interiorize_flux₃ d _ _ (by omega)]
  exact h j' i' (by omega) (by omega)

end LatticeDensities

namespace PositiveLatticeMeasure

/-- Continuing the exits of a positive balanced measure preserves positivity. -/
def interiorize (d : PositiveLatticeMeasure n) : PositiveLatticeMeasure (n + 3) := by
  let D := d.val
  have hs : D.Supported n := d.property.1
  have hv (j i : ℕ) : 0 ≤ D.vertical j i := by
    by_cases h : j ≤ i ∧ i < n
    · exact d.property.2.2 (.vertical j i h.1 h.2)
    · rw [hs.vertical_zero _ _ h]
  have hh (j i : ℕ) : 0 ≤ D.horizontal j i := by
    by_cases h : j < i ∧ i ≤ n
    · exact d.property.2.2 (.horizontal j i h.1 h.2)
    · rw [hs.horizontal_zero _ _ h]
  have hd (j i : ℕ) : 0 ≤ D.diagonal j i := by
    by_cases h : j ≤ i ∧ i < n
    · exact d.property.2.2 (.diagonal j i h.1 h.2)
    · rw [hs.diagonal_zero _ _ h]
  have hl (i : ℕ) : 0 ≤ D.leftExit i := by
    by_cases h : i ≤ n
    · exact d.property.2.2 (.rayLeft i h)
    · rw [hs.leftExit_zero _ (Nat.lt_of_not_ge h)]
  have hr (i : ℕ) : 0 ≤ D.rightExit i := by
    by_cases h : i ≤ n
    · exact d.property.2.2 (.rayRight i h)
    · rw [hs.rightExit_zero _ (Nat.lt_of_not_ge h)]
  have ho (i : ℕ) : 0 ≤ D.diagonalExit i := by
    by_cases h : i ≤ n
    · exact d.property.2.2 (.rayDiagonal i h)
    · rw [hs.diagonalExit_zero _ (Nat.lt_of_not_ge h)]
  refine ⟨D.interiorize n, hs.interiorize, LatticeDensities.Balanced.interiorize hs d.property.2.1, ?_⟩
  intro k
  cases k <;> simp only [LatticeDensities.atIndex, LatticeDensities.interiorize, LatticeDensities.shiftExitCoordinate] <;>
    split_ifs <;> first | exact le_rfl | exact hv _ _ | exact hh _ _ | exact hd _ _ | exact hl _ | exact hr _ | exact ho _

@[simp] theorem interiorize_val_exits (d : PositiveLatticeMeasure n) :
    d.interiorize.val.exits = (LatticeDensities.shiftExitCoordinate 1 d.val.leftExit,
      LatticeDensities.shiftExitCoordinate 1 d.val.rightExit,
      LatticeDensities.shiftExitCoordinate 2 d.val.diagonalExit) := rfl

end PositiveLatticeMeasure

/-- The original lattice vertex in the enlarged triangle. -/
def interiorizeVertex (v : Vertex n) : Vertex (n + 3) :=
  Vertex.chart (n + 3) (v.val.1.val + 1) (v.val.2.val + 2)
    (by omega) (by omega)

theorem interiorizeVertex_isInterior (v : Vertex n) : IsInterior (interiorizeVertex v) := by
  refine ⟨fun h ↦ ?_, ?_, fun h ↦ ?_⟩
  · have he : v.val.1.val + 1 = 0 := congrArg Fin.val h
    omega
  · change v.val.1.val + 1 < v.val.2.val + 2
    omega
  · have he : v.val.2.val + 2 = n + 3 := congrArg Fin.val h
    omega

namespace LatticeDensities

/-- Translated vertices retain every one of their six signed edge readings.
An outward exit at an old border vertex becomes a bounded edge. -/
theorem vertexHalfEdgeWeight_interiorize {d : LatticeDensities ℝ} (hs : d.Supported n)
    (v : Vertex n) (e : VertexHalfEdge EdgeOrientation) :
    (d.interiorize n).vertexHalfEdgeWeight (interiorizeVertex v) e = d.vertexHalfEdgeWeight v e := by
  obtain ⟨⟨j,i⟩,hji⟩ := v
  have hJ : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.isLt
  have hI : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
  have hJI : (j : ℕ) ≤ i := hji
  let v := interiorizeVertex (⟨⟨j,i⟩,hji⟩ : Vertex n)
  have hVert : v.val.2.val < n + 3 := by change i.val + 2 < n + 3; omega
  have hInside : v.val.1.val < v.val.2.val := by change j.val + 1 < i.val + 2; omega
  have hJPos : 0 < v.val.1.val := by change 0 < j.val + 1; omega
  change (d.interiorize n).vertexHalfEdgeWeight v e = _
  obtain ⟨b, dir⟩ := e
  cases b <;> cases dir <;>
    simp only [vertexHalfEdgeWeight, vertexHalfEdgeIndex,
      dite_eq_left hVert, dite_eq_left hInside, dite_eq_left hJPos, Option.elim_some, atIndex] <;>
    dsimp only [v, interiorizeVertex, Vertex.chart]
  · by_cases hLt : j.val < i.val
    · have hOld : i.val - 1 < n := by omega
      have hShift : i.val + 2 - 1 = i.val - 1 + 2 := by omega
      rw [dite_eq_left hLt, Option.elim_some, atIndex, hShift, interiorize_vertical d j (i.val - 1) hOld]
    · rw [dite_eq_right hLt, Option.elim_none]
      by_cases hZero : i.val = 0
      · rw [hZero]
        simp [interiorize]
      · have hOld : i.val - 1 < n := by omega
        have hShift : i.val + 2 - 1 = i.val - 1 + 2 := by omega
        rw [hShift, interiorize_vertical d j (i.val - 1) hOld, hs.vertical_zero _ _ (by omega)]
  · by_cases hZero : 0 < j.val
    · have hShift : j.val + 1 - 1 = j.val - 1 + 1 := by omega
      have hOld : j.val - 1 < i.val := by omega
      rw [dite_eq_left hZero, Option.elim_some, atIndex, hShift,
        interiorize_horizontal d (j.val - 1) i hOld]
    · have hJ0 : j.val = 0 := by omega
      rw [dite_eq_right hZero, Option.elim_none, hJ0]
      simp [interiorize]
  · rw [interiorize_diagonal]
    by_cases hLt : i.val < n
    · rw [dite_eq_left hLt, Option.elim_some, atIndex]
    · rw [dite_eq_right hLt, Option.elim_none, hs.diagonal_zero _ _ (by omega)]
  · by_cases hLt : i.val < n
    · rw [dite_eq_left hLt, Option.elim_some, atIndex, interiorize_vertical d j i hLt]
    · have he : i.val = n := by omega
      rw [dite_eq_right hLt, Option.elim_some, atIndex, he, interiorize_vertical_exit]
  · by_cases hLt : j.val < i.val
    · rw [dite_eq_left hLt, Option.elim_some, atIndex, interiorize_horizontal d j i hLt]
    · have he : j.val = i.val := by omega
      rw [dite_eq_right hLt, Option.elim_some, atIndex, he, interiorize_horizontal_exit]
  · by_cases hZero : 0 < j.val
    · have hJShift : j.val + 1 - 1 = j.val - 1 + 1 := by omega
      have hIShift : i.val + 2 - 1 = i.val - 1 + 2 := by omega
      rw [dite_eq_left hZero, Option.elim_some, atIndex, hJShift, hIShift, interiorize_diagonal]
    · have hJ0 : j.val = 0 := by omega
      have he : i.val + 2 - 1 = i.val + 1 := by omega
      rw [dite_eq_right hZero, Option.elim_some, atIndex, hJ0, he]
      exact interiorize_diagonal_exit d i

end LatticeDensities

end QtSelection.LR.Hive.Measure
