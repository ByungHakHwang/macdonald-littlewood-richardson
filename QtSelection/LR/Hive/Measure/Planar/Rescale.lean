import QtSelection.LR.Hive.Measure.Planar.Refinement
import QtSelection.LR.Hive.Measure.CoordinateDilation

/-!
# Rescaling finite planar presentations

A common refinement changes the chart coordinates, but leaves the incidence
and densities unchanged. At every nonzero ray its coordinate is multiplied
by the refinement scale.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation

namespace PlanarPresentation

variable {n : ℕ} {V E : Type*} [Fintype E] [Fintype V]
variable (P : PlanarPresentation n V E) (D : LatticeDensities ℝ) (hExits : P.HasExits D)
variable {ι : Type*} {points : ι → ℝ × ℝ} (T : DilationRefinement n points)
variable (embed : V → ι) (he : ∀ v, points (embed v) = P.point v)

include hExits he in
private theorem refine_point_of_ray_ne_zero {d : EdgeOrientation} {v : V} (hv : P.ray d v ≠ 0) :
    natPoint (T.lattice (embed v)) =
      ((T.scale : ℝ) * (P.point v).1, (T.scale : ℝ) * (P.point v).2) := by
  obtain ⟨j, i, h⟩ := P.exists_integral_rayPoint hExits hv
  have hf : points (embed v) = natPoint (j, i) := (he v).trans h
  rw [T.exact_dilate _ _ _ hf, h]
  exact Prod.ext (Nat.cast_mul _ _) (Nat.cast_mul _ _)

/-- Refine all node coordinates and keep the edge and ray weights. -/
noncomputable def refine : PlanarPresentation (T.scale * n) V E where
  point v := natPoint (T.lattice (embed v))
  inside v := T.inside (embed v)
  source := P.source
  target := P.target
  direction := P.direction
  aligned e := (T.orientedSegment_iff (P.direction e) (embed (P.source e))
    (embed (P.target e))).2 (by simpa only [he] using P.aligned e)
  weight := P.weight
  ray := P.ray
  weight_nonneg := P.weight_nonneg
  ray_nonneg := P.ray_nonneg
  right_anchor v hv := by
    rw [P.refine_point_of_ray_ne_zero D hExits T embed he hv]
    change (T.scale : ℝ) * (P.point v).2 = ((T.scale * n : ℕ) : ℝ)
    rw [P.right_anchor v hv, Nat.cast_mul]
  diagonal_anchor v hv := by
    rw [P.refine_point_of_ray_ne_zero D hExits T embed he hv]
    exact congrArg ((T.scale : ℝ) * ·) (P.diagonal_anchor v hv)
  left_anchor v hv := by
    rw [P.refine_point_of_ray_ne_zero D hExits T embed he hv]
    change (T.scale : ℝ) * (P.point v).1 = 0
    rw [P.left_anchor v hv, mul_zero]
  diagonal_origin v hz := by
    by_contra hv
    have hp := congrArg Prod.fst (P.refine_point_of_ray_ne_zero D hExits T embed he hv)
    have ha : (T.scale : ℝ) ≠ 0 := by exact_mod_cast T.scale_pos.ne'
    exact hv (P.diagonal_origin v ((mul_eq_zero.mp (hp.symm.trans hz)).resolve_left ha))

/-- Balance is unaffected because the refinement changes only the points. -/
theorem balanced_refine_iff : (P.refine D hExits T embed he).Balanced ↔ P.Balanced :=
  Iff.rfl

/-- Segment densities are unchanged at each query included in the common refinement. -/
theorem densityAt_refine (d : EdgeOrientation) (x : ι) :
    (P.refine D hExits T embed he).densityAt d (natPoint (T.lattice x)) =
      P.densityAt d (points x) := by
  classical
  unfold densityAt
  apply Finset.sum_congr rfl
  intro e _
  have hs := T.onSegment_iff d (embed (P.source e)) (embed (P.target e)) x
  simp only [refine, hs, he]

/-- At the dilate of a real coordinate, the refined exit density equals the old one. -/
theorem exitAt_refine_mul (d : EdgeOrientation) (x : ℝ) :
    (P.refine D hExits T embed he).exitAt d ((T.scale : ℝ) * x) = P.exitAt d x := by
  classical
  unfold exitAt
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : P.ray d v = 0
  · simp [refine, hv]
  have hp : rayCoordinate d ((P.refine D hExits T embed he).point v) =
      (T.scale : ℝ) * rayCoordinate d (P.point v) := by
    change rayCoordinate d (natPoint (T.lattice (embed v))) = _
    rw [P.refine_point_of_ray_ne_zero D hExits T embed he hv]
    cases d <;> rfl
  have ha : (T.scale : ℝ) ≠ 0 := by exact_mod_cast T.scale_pos.ne'
  rw [hp]
  simp only [mul_right_inj' ha, refine]

theorem extendExit_natCast (e : ℕ → ℝ) {k : ℕ} (hk : k ≤ n) :
    extendExit n e (k : ℝ) = e k := by
  classical
  let i : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  unfold extendExit
  rw [Finset.sum_eq_single i]
  · simp [i]
  · intro j _ hj
    apply ite_eq_right
    intro h
    have hh : j.val = k := by exact_mod_cast h
    exact hj (Fin.ext hh)
  · simp

/-- Extending an array by zero off its integer coordinates commutes with dilation. -/
theorem extendExit_scaled {a : ℕ} (ha : 0 < a) (e : ℕ → ℝ) (x : ℝ) :
    extendExit (a * n) (dilateExitCoordinate a e) ((a : ℝ) * x) = extendExit n e x := by
  classical
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  by_cases h : ∃ i : Fin (n + 1), (i.val : ℝ) = x
  · obtain ⟨i, rfl⟩ := h
    have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    rw [← Nat.cast_mul, extendExit_natCast _ (Nat.mul_le_mul_left a hi),
      extendExit_natCast _ hi, dilateExitCoordinate, ite_eq_left (dvd_mul_right a i.val),
      Nat.mul_div_cancel_left _ ha]
  rw [show extendExit n e x = 0 by
    unfold extendExit
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun hi ↦ h ⟨i, hi⟩)]
  unfold extendExit
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with hi
  · by_cases hDiv : a ∣ i.val
    · obtain ⟨j, hj⟩ := hDiv
      have hjn : j ≤ n := by
        have hle := Nat.le_of_lt_succ i.isLt
        rw [hj] at hle
        exact (Nat.le_of_mul_le_mul_left hle ha)
      have hjx : (j : ℝ) = x := by
        rw [hj, Nat.cast_mul, mul_right_inj' ha'] at hi
        exact hi
      exact False.elim (h ⟨⟨j, Nat.lt_succ_of_le hjn⟩, hjx⟩)
    · exact ite_eq_right hDiv
  · rfl

/-- The refined presentation has the dilated exits at every real coordinate. -/
theorem exitAt_refine_eq_extendExit (d : EdgeOrientation) (x : ℝ) :
    (P.refine D hExits T embed he).exitAt d x =
      extendExit (T.scale * n) (dilateExitCoordinate T.scale (exitArray D d)) x := by
  have ha : (T.scale : ℝ) ≠ 0 := by exact_mod_cast T.scale_pos.ne'
  obtain ⟨y, rfl⟩ : ∃ y : ℝ, (T.scale : ℝ) * y = x :=
    ⟨x / (T.scale : ℝ), by rw [mul_comm, div_mul_cancel₀ _ ha]⟩
  rw [P.exitAt_refine_mul D hExits T embed he, hExits, extendExit_scaled T.scale_pos]

/-- At each lattice coordinate the refined exit is the dilated array entry. -/
theorem exitAt_refine_natCast (d : EdgeOrientation) {k : ℕ} (hk : k ≤ T.scale * n) :
    (P.refine D hExits T embed he).exitAt d (k : ℝ) =
      dilateExitCoordinate T.scale (exitArray D d) k := by
  rw [P.exitAt_refine_eq_extendExit D hExits T embed he, extendExit_natCast _ hk]

/-- A supported array gives the same formula at all nonnegative integer coordinates. -/
theorem exitAt_refine_natCast_of_supported (hD : D.Supported n) (d : EdgeOrientation) (k : ℕ) :
    (P.refine D hExits T embed he).exitAt d (k : ℝ) =
      dilateExitCoordinate T.scale (exitArray D d) k := by
  by_cases hk : k ≤ T.scale * n
  · exact P.exitAt_refine_natCast D hExits T embed he d hk
  rw [P.exitAt_refine_eq_extendExit D hExits T embed he]
  have hzero : extendExit (T.scale * n) (dilateExitCoordinate T.scale (exitArray D d)) (k : ℝ) = 0 := by
    unfold extendExit
    apply Finset.sum_eq_zero
    intro j _
    apply ite_eq_right
    intro h
    have hj : j.val = k := by exact_mod_cast h
    exact hk (hj ▸ Nat.le_of_lt_succ j.isLt)
  rw [hzero, dilateExitCoordinate]
  split_ifs with hDiv
  · have hi : n < k / T.scale := by
      by_contra! h
      have hle := Nat.mul_le_mul_left T.scale h
      rw [Nat.mul_div_cancel_left' hDiv] at hle
      exact hk hle
    cases d with
    | vertical => exact (hD.rightExit_zero _ hi).symm
    | horizontal => exact (hD.diagonalExit_zero _ hi).symm
    | diagonal => exact (hD.leftExit_zero _ hi).symm
  · rfl

end PlanarPresentation

end QtSelection.LR.Hive.Measure
