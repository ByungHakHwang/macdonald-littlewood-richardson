import QtSelection.LR.Hive.Fulton.Cycles
import QtSelection.LR.Hive.Fulton.Hexagon
import QtSelection.LR.Hive.Fulton.PositiveMaximum

/-!
# An inward deformation crosses a positive-slack edge

Choose a vertex of minimum potential with minimum coordinate sum. The
three neighbors of smaller coordinate sum must all have greater values.
If their radial edges are flat, nonnegative changes of adjacent rhombus
slacks contradict those strict inequalities. Thus a negative potential
preserving all flat rhombi crosses a strictly positive-slack edge.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

private def coordinateSum (p : Vertex n) : ℕ := p.val.1.val + p.val.2.val

/-- An inward deformation crosses a positive-slack radial edge at a
global minimum of its potential. -/
theorem exists_minimum_hexagon_with_positive_nonflat_radius {f v : Vertex n → ℝ}
    (hf : RhombusConcave f) (hBorder : ∀ p, ¬ IsInterior p → v p = 0)
    (hNegative : ∃ p, v p < 0) (hFeasible : ∀ r, rhombusSlack r f = 0 → 0 ≤ rhombusSlack r v) :
    ∃ (H : UnitHexagon n) (k : Fin 6), (∀ y, v H.center ≤ v y) ∧
      0 < rhombusSlack (H.radial k) f ∧ v H.center < v (H.rim k) := by
  classical
  obtain ⟨q, hq⟩ := hNegative
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ v ⟨q, Finset.mem_univ q⟩
  let low := Finset.univ.filter fun y ↦ v y = v p
  have hLow : p ∈ low := Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩
  obtain ⟨x, hx, hRank⟩ := Finset.exists_min_image low coordinateSum ⟨p, hLow⟩
  have hxValue : v x = v p := (Finset.mem_filter.mp hx).2
  have hxMin (y : Vertex n) : v x ≤ v y := (le_of_eq hxValue).trans (hp y (Finset.mem_univ y))
  have hxNeg : v x < 0 := by rw [hxValue]; exact (hp q (Finset.mem_univ q)).trans_lt hq
  have hxInt : IsInterior x := by
    by_contra h
    rw [hBorder x h] at hxNeg
    exact (lt_irrefl _) hxNeg
  obtain ⟨H, hCenter⟩ := UnitHexagon.exists_center_of_isInterior hxInt
  have hRise (k : Fin 6) (hk : coordinateSum (H.rim k) < coordinateSum H.center) :
      v H.center < v (H.rim k) := by
    rw [hCenter] at hk ⊢
    apply lt_of_le_of_ne (hxMin _)
    intro he
    have hMember : H.rim k ∈ low := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, he.symm.trans hxValue⟩
    exact (not_lt_of_ge (hRank _ hMember)) hk
  have hThree := hRise 3 (by change H.j + (H.i + 1) < H.j + 1 + (H.i + 1); omega)
  have hFour := hRise 4 (by change H.j + H.i < H.j + 1 + (H.i + 1); omega)
  have hFive := hRise 5 (by change H.j + 1 + H.i < H.j + 1 + (H.i + 1); omega)
  have hHMin (y : Vertex n) : v H.center ≤ v y := by rw [hCenter]; exact hxMin y
  by_contra! hNo
  have hTight (k : Fin 6) (hk : v H.center < v (H.rim k)) : rhombusSlack (H.radial k) f = 0 := by
    have hNonneg := (rhombusConcave_iff_nonneg_rhombusSlack f).mp hf (H.radial k)
    exact le_antisymm (le_of_not_gt fun hp ↦ hk.not_ge (hNo H k hHMin hp)) hNonneg
  have hA := hFeasible (H.radial 3) (hTight 3 hThree)
  have hB := hFeasible (H.radial 4) (hTight 4 hFour)
  rw [H.radial_slack] at hA hB
  have hTwo := hHMin (H.rim 2)
  norm_num [Fin.add_def, Fin.sub_def] at hA hB
  linarith only [hA, hB, hTwo, hFive]

/-- The variation from the unique integer hive toward a distinct real hive
is boundary-zero, has a negative label, and preserves nonnegativity
at every tight rhombus. -/
theorem distinct_realHive_direction {b : HiveBoundary n ℤ}
    (h : Fibre b) (hOnly : Subsingleton (Fibre b)) (g : Fibre (realBoundary b))
    (hne : g ≠ integerFibreToReal h) :
    let f := (integerFibreToReal h).val.val
    let v := g.val.val - f
    (∀ p, ¬ IsInterior p → v p = 0) ∧ (∃ p, v p < 0) ∧
      (∀ r, rhombusSlack r f = 0 → 0 ≤ rhombusSlack r v) := by
  let f := integerFibreToReal h
  let v := g.val.val - f.val.val
  have hSome : ∃ p, v p ≠ 0 := by
    by_contra! hZero
    apply hne
    apply Subtype.ext
    apply Subtype.ext
    funext p
    exact sub_eq_zero.mp (hZero p)
  have hNeg : ∃ p, v p < 0 := by
    obtain ⟨p, hp⟩ := hSome
    have hLe := integerHive_dominates_realFibre_of_subsingleton h hOnly g p
    rw [← integerFibreToReal_apply h p] at hLe
    exact ⟨p, lt_of_le_of_ne (sub_nonpos.mpr hLe) hp⟩
  have hBorder (p : Vertex n) (hp : ¬ IsInterior p) : v p = 0 :=
    sub_eq_zero.mpr (labels_eq_of_boundary_eq_off_interior g f p hp)
  have hFeasible (r : RhombusIndex n) (hr : rhombusSlack r f.val.val = 0) : 0 ≤ rhombusSlack r v := by
    change 0 ≤ rhombusSlack r (g.val.val - f.val.val)
    rw [map_sub, hr, sub_zero]
    exact (rhombusConcave_iff_nonneg_rhombusSlack _).mp g.val.rhombusConcave r
  exact ⟨hBorder, hNeg, hFeasible⟩

end QtSelection.LR.Hive.Fulton
