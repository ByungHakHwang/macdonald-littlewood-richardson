import QtSelection.LR.Hive.Measure.Planar.Presentation

/-!
# Local displacement in hive inflation

In the chart `(j,i) ↦ j w₂ + i w₁`, take `w₂` counterclockwise from
`w₁` by 120 degrees. The translation from the left triangle to the
right triangle of an increasing shared side is the rhombus slack times
the clockwise rotation of the side through 60 degrees.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation

variable {n : ℕ}

/-- A hive vertex as a point in the real lattice chart. -/
noncomputable def vertexPoint (p : Vertex n) : ℝ × ℝ :=
  ((p.val.1.val : ℝ), (p.val.2.val : ℝ))

/-- The clockwise rotation by 60 degrees, in the chart basis. -/
def rotateClockwise60 (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - p.2, p.1)

/-- Translate a triangle according to the two slopes of the hive on it. -/
def triangleTranslation (f : Vertex n → ℝ) (t : UnitTriangle n) : ℝ × ℝ :=
  let a := triangleAffine f t
  (-a.deltaJ - a.deltaI, -a.deltaI)

/-- The triangles on the left and right of the increasing shared side. -/
def rhombusSideTriangles (r : RhombusIndex n) : UnitTriangle n × UnitTriangle n :=
  match r with
  | .inl _ => (rhombusTriangles r).swap
  | .inr _ => rhombusTriangles r

/-- The increasing unit vector along the shared side. -/
noncomputable def sharedSideVector (r : RhombusIndex n) : ℝ × ℝ :=
  vertexPoint (rhombusSharedVertices r).2 - vertexPoint (rhombusSharedVertices r).1

/-- The direction of the increasing side in each of the three rhombus cases. -/
theorem sharedSideVector_eq (r : RhombusIndex n) :
    sharedSideVector r = match r with
      | .inl _ => (1, 1)
      | .inr (.inl _) => (0, 1)
      | .inr (.inr _) => (1, 0) := by
  rcases r with ⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hi⟩)
  · change (((j.val + 1 : ℕ) : ℝ) - j.val, ((i.val + 1 : ℕ) : ℝ) - i.val) = (1, 1)
    push_cast
    apply Prod.ext <;> simp
  · change (((j.val + 1 : ℕ) : ℝ) - (j.val + 1 : ℕ), ((i.val + 1 : ℕ) : ℝ) - i.val) = (0, 1)
    push_cast
    apply Prod.ext <;> simp
  · change (((j.val + 1 : ℕ) : ℝ) - j.val, ((i.val + 1 : ℕ) : ℝ) - (i.val + 1 : ℕ)) = (1, 0)
    push_cast
    apply Prod.ext <;> simp

/-- The strip displacement equals the rhombus density times the rotated side. -/
theorem triangleTranslation_sub_eq_slack (f : Vertex n → ℝ) (r : RhombusIndex n) :
    triangleTranslation f (rhombusSideTriangles r).2 -
      triangleTranslation f (rhombusSideTriangles r).1 =
      rhombusSlack r f • rotateClockwise60 (sharedSideVector r) := by
  rw [rhombusSlack_eq_cornerLabels, sharedSideVector_eq]
  rcases r with ⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hi⟩)
  · have hj : (j : ℕ) < (i : ℕ) := hji
    let a := f (Vertex.chart n j i (by omega) (by omega))
    let b := f (Vertex.chart n j (i + 1) (by omega) (by omega))
    let c := f (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega))
    let d := f (Vertex.chart n (j + 1) i (by omega) (by omega))
    change (-(c - b) - (b - a), -(b - a)) - (-(d - a) - (c - d), -(c - d)) =
      (a + c - (b + d)) • rotateClockwise60 (1, 1)
    apply Prod.ext
    all_goals norm_num [rotateClockwise60, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    all_goals ring
  · have hj : (j : ℕ) < (i : ℕ) := hji
    let a := f (Vertex.chart n j i (by omega) (by omega))
    let b := f (Vertex.chart n (j + 1) i (by omega) (by omega))
    let c := f (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega))
    let d := f (Vertex.chart n (j + 2) (i + 1) (by omega) (by omega))
    change (-(b - a) - (c - b), -(c - b)) - (-(d - c) - (c - b), -(c - b)) =
      (b + c - (d + a)) • rotateClockwise60 (0, 1)
    apply Prod.ext
    all_goals norm_num [rotateClockwise60, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    all_goals ring
  · have hj : (j : ℕ) ≤ (i : ℕ) := hji
    have hn : (i : ℕ) + 2 ≤ n := hi
    let a := f (Vertex.chart n j i (by omega) (by omega))
    let b := f (Vertex.chart n j (i + 1) (by omega) (by omega))
    let c := f (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega))
    let d := f (Vertex.chart n (j + 1) (i + 2) (by omega) (by omega))
    change (-(c - b) - (d - c), -(d - c)) - (-(c - b) - (b - a), -(b - a)) =
      (b + c - (a + d)) • rotateClockwise60 (1, 0)
    apply Prod.ext
    all_goals norm_num [rotateClockwise60, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    all_goals ring

/-- A connecting side vanishes exactly when the rhombus is flat. -/
theorem triangleTranslation_eq_iff_slack_eq_zero (f : Vertex n → ℝ) (r : RhombusIndex n) :
    triangleTranslation f (rhombusSideTriangles r).2 =
      triangleTranslation f (rhombusSideTriangles r).1 ↔ rhombusSlack r f = 0 := by
  rw [← sub_eq_zero, triangleTranslation_sub_eq_slack, smul_eq_zero]
  have hn : rotateClockwise60 (sharedSideVector r) ≠ 0 := by
    rw [sharedSideVector_eq]
    rcases r with _ | (_ | _) <;> norm_num [rotateClockwise60, Prod.ext_iff]
  exact or_iff_left hn

/-- Corresponding points on the two translated triangles differ by the same strip vector. -/
theorem translatedPoint_sub_eq_slack (f : Vertex n → ℝ) (r : RhombusIndex n) (p : ℝ × ℝ) :
    (p + triangleTranslation f (rhombusSideTriangles r).2) -
      (p + triangleTranslation f (rhombusSideTriangles r).1) =
      rhombusSlack r f • rotateClockwise60 (sharedSideVector r) := by
  rw [add_sub_add_left_eq_sub, triangleTranslation_sub_eq_slack]

end QtSelection.LR.Hive.Measure.Inflation
