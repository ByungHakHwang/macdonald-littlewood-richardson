import QtSelection.LR.Hive.Saturation.Flatspace.ComponentSize
import QtSelection.LR.Hive.Saturation.Flatspace.MarkedRegion
import QtSelection.LR.Hive.Saturation.Flatspace.ShortSides
import QtSelection.LR.Hive.Saturation.Flatspace.SweepTransport

/-!
# Small flatspaces for regular hives without increasable sets

A longest side marks a chain of neighboring affine patches. Its marked
vertices give an increasing direction. With all sides short, only a unit
triangle or a unit rhombus can remain.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

private theorem all_sideLengths_le_one_of_regular_of_no_increasable (h : Hive n ℝ)
    (hReg : RegularBoundary (boundary h))
    (hNo : ∀ S : Finset (Vertex n), ¬ Increasable h S)
    (a : AffinePatch h.val) (k : Fin 6) :
    (a.polygon h.rhombusConcave).sideLengths k ≤ 1 := by
  classical
  by_contra hk
  let W (s : AffinePatch h.val × Fin 6) := (s.1.polygon h.rhombusConcave).sideLengths s.2
  obtain ⟨s, _, hMax⟩ := Finset.exists_max_image Finset.univ W ⟨(a, k), Finset.mem_univ _⟩
  let m := W s
  have hBound (b : AffinePatch h.val) (l : Fin 6) :
      (b.polygon h.rhombusConcave).sideLengths l ≤ m := hMax (b, l) (Finset.mem_univ _)
  have hm : 2 ≤ m := by have h := hBound a k; omega
  obtain ⟨M, hStart, hMarkLength, hSeparated, hCovers, hNeighbors⟩ :=
    exists_sweep_marks h hReg hm hBound (a₀ := s.1) (k₀ := s.2) rfl
  obtain ⟨S, hInc⟩ := exists_increasable_of_marked_region h hReg M
    (fun b l hl ↦ (hMarkLength b l hl).symm ▸ hm)
    hSeparated hCovers hNeighbors ⟨s.1, s.2, hStart⟩
  exact hNo S hInc

/-- A regular hive without an increasable set has only unit triangle and
unit rhombus flatspaces. This is Buch's small-flatspace proposition. -/
theorem smallTiles_of_regular_of_no_increasable (h : Hive n ℝ)
    (hReg : RegularBoundary (boundary h))
    (hNo : ∀ S : Finset (Vertex n), ¬ Increasable h S) : SmallTiles h.val := by
  apply smallTiles_of_no_increasable_of_short_sides h hNo
  intro t
  let a : AffinePatch h.val := AffinePatch.ofTriangle t
  refine ⟨a.polygon h.rhombusConcave, a.polygon_inside _, a.polygon_tight _, ?_, ?_⟩
  · intro u
    exact (@Subtype.ext_iff _ _ (AffinePatch.ofTriangle u) a).symm.trans
      (a.polygon_of_triangle h.rhombusConcave u)
  · exact all_sideLengths_le_one_of_regular_of_no_increasable h hReg hNo a

end QtSelection.LR.Hive.Saturation
