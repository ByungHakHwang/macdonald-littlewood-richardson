import QtSelection.LR.Hive.Measure.Dual.InflationDisplacement
import QtSelection.LR.Hive.Saturation.Flatspace.Slopes
import QtSelection.LR.Hive.Measure.ExitMoments

/-!
# Vertex coordinates after deflation

The common translation of the deflated vertices is fixed by the total exit
weight. Global hive slope inequalities place those vertices in the
corresponding smaller triangle.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation

variable {n : ℕ}

/-- The total weight equals the first output part of the hive. -/
theorem weight_fromLabels_eq_outputPart (f : Vertex n → ℝ) :
    (LatticeDensities.fromLabels f).weight n = outputPart f 1 := by
  have sum (k : ℕ) :
      (∑ i ∈ Finset.range k, diagonalRay f (i + 1)) =
        outputPart f 1 - outputPart f (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [diagonalRay, Nat.add_one_ne_zero, ite_false]
      ring
  change (∑ i ∈ Finset.range n, diagonalRay f (i + 1)) = outputPart f 1
  rw [sum]
  simp [outputPart]

/-- The translation of a unit triangle after discarding its original
position, with the common offset fixed at the total weight. -/
def dualPoint (f : Vertex n → ℝ) (t : UnitTriangle n) : ℝ × ℝ :=
  (outputPart f 1, outputPart f 1) + triangleTranslation f t

private theorem boundary_bounds_of_slopes {f : Vertex n → ℝ} (hf : RhombusConcave f)
    (a : AffineLabel) {j i jv ih : ℕ} (hji : j ≤ i) (hin : i < n)
    (hjv : jv ≤ i) (hih : j < ih) (hihn : ih ≤ n)
    (hV : a.deltaI = verticalSlope f jv i) (hH : a.deltaJ = horizontalSlope f j ih)
    (hD : a.deltaI + a.deltaJ = diagonalSlope f j i) :
    leftPart f n ≤ a.deltaI ∧ rightPart f n ≤ a.deltaJ ∧
      a.deltaI + a.deltaJ ≤ outputPart f 1 := by
  have hn : 0 < n := by omega
  have hn' : 1 ≤ n := hn
  have hVL : verticalSlope f 0 (n - 1) = leftPart f n := by
    simp [verticalSlope, leftPart, hn, Nat.sub_add_cancel hn']
  have hHR : horizontalSlope f (n - 1) n = rightPart f n := by
    simp [horizontalSlope, rightPart, hn, Nat.sub_add_cancel hn']
  have hDO : diagonalSlope f 0 0 = outputPart f 1 := by
    simp [diagonalSlope, outputPart, hn']
  refine ⟨?_, ?_, ?_⟩
  · rw [hV, ← hVL]
    exact verticalSlope_le hf hjv hin (Nat.zero_le _) (by omega) (by omega) (by omega)
  · rw [hH, ← hHR]
    exact horizontalSlope_le hf hih hihn (by omega) le_rfl (by omega) (by omega)
  · rw [hD, ← hDO]
    exact diagonalSlope_le hf le_rfl hn hji hin (Nat.zero_le _) (Nat.zero_le _)

/-- The coordinate slopes on the first kind of unit triangle. -/
theorem triangleAffine_up_slopes (f : Vertex n → ℝ) (p : UpTriangle n) :
    let a := triangleAffine f (.inl p)
    a.deltaI = verticalSlope f p.val.1.val p.val.2.val ∧
      a.deltaJ = horizontalSlope f p.val.1.val (p.val.2.val + 1) ∧
      a.deltaI + a.deltaJ = diagonalSlope f p.val.1.val p.val.2.val := by
  rcases p with ⟨⟨j, i⟩, hji⟩
  have hj : (j : ℕ) ≤ (i : ℕ) := hji
  have hi : (i : ℕ) < n := i.isLt
  let a := triangleAffine f (.inl ⟨(j, i), hji⟩)
  have hV : a.deltaI = verticalSlope f j i := by
    rw [verticalSlope, valueAt_chart f (j := (j : ℕ)) (i := (i : ℕ) + 1) (by omega) (by omega),
      valueAt_chart f hj hi.le]
    rfl
  have hH : a.deltaJ = horizontalSlope f j ((i : ℕ) + 1) := by
    rw [horizontalSlope,
      valueAt_chart f (j := (j : ℕ) + 1) (i := (i : ℕ) + 1) (by omega) (by omega),
      valueAt_chart f (j := (j : ℕ)) (i := (i : ℕ) + 1) (by omega) (by omega)]
    rfl
  refine ⟨hV, hH, ?_⟩
  change a.deltaI + a.deltaJ = _
  rw [hV, hH, verticalSlope, horizontalSlope, diagonalSlope]
  abel

/-- The coordinate slopes on the second kind of unit triangle. -/
theorem triangleAffine_down_slopes (f : Vertex n → ℝ) (p : Cone.UpperWindow n) :
    let a := triangleAffine f (.inr p)
    a.deltaI = verticalSlope f (p.val.1.val + 1) p.val.2.val ∧
      a.deltaJ = horizontalSlope f p.val.1.val p.val.2.val ∧
      a.deltaI + a.deltaJ = diagonalSlope f p.val.1.val p.val.2.val := by
  rcases p with ⟨⟨j, i⟩, hji⟩
  have hj : (j : ℕ) < (i : ℕ) := hji
  have hi : (i : ℕ) < n := i.isLt
  let a := triangleAffine f (.inr ⟨(j, i), hji⟩)
  have hV : a.deltaI = verticalSlope f ((j : ℕ) + 1) i := by
    rw [verticalSlope,
      valueAt_chart f (j := (j : ℕ) + 1) (i := (i : ℕ) + 1) (by omega) (by omega),
      valueAt_chart f (j := (j : ℕ) + 1) (i := (i : ℕ)) (by omega) hi.le]
    rfl
  have hH : a.deltaJ = horizontalSlope f j i := by
    rw [horizontalSlope,
      valueAt_chart f (j := (j : ℕ) + 1) (i := (i : ℕ)) (by omega) hi.le,
      valueAt_chart f hj.le hi.le]
    rfl
  refine ⟨hV, hH, ?_⟩
  change a.deltaI + a.deltaJ = _
  rw [hV, hH, verticalSlope, horizontalSlope, diagonalSlope]
  abel

/-- Read the point associated with an up triangle directly from its side slopes. -/
theorem dualPoint_eq_of_upTriangle (f : Vertex n → ℝ) (p : UpTriangle n) :
    dualPoint f (.inl p) = (outputPart f 1 - diagonalSlope f p.val.1.val p.val.2.val,
      outputPart f 1 - verticalSlope f p.val.1.val p.val.2.val) := by
  obtain ⟨hV, _, hD⟩ := triangleAffine_up_slopes f p
  apply Prod.ext
  · simp only [dualPoint, triangleTranslation, Prod.fst_add]
    linarith only [hD]
  · simp only [dualPoint, triangleTranslation, Prod.snd_add]
    linarith only [hV]

/-- Each unit triangle has its first two chart slopes bounded below by the
last input slopes and its diagonal slope bounded above by the first output part. -/
theorem triangleAffine_boundary_bounds {f : Vertex n → ℝ} (hf : RhombusConcave f)
    (t : UnitTriangle n) :
    leftPart f n ≤ (triangleAffine f t).deltaI ∧
      rightPart f n ≤ (triangleAffine f t).deltaJ ∧
      (triangleAffine f t).deltaI + (triangleAffine f t).deltaJ ≤ outputPart f 1 := by
  rcases t with ⟨⟨j, i⟩, hji⟩ | ⟨⟨j, i⟩, hji⟩
  · have hj : (j : ℕ) ≤ (i : ℕ) := hji
    have hi : (i : ℕ) < n := i.isLt
    let p : UpTriangle n := ⟨(j, i), hji⟩
    obtain ⟨hV, hH, hD⟩ := triangleAffine_up_slopes f p
    exact boundary_bounds_of_slopes hf _ (j := j.val) (i := i.val) (jv := j.val) (ih := i.val + 1)
      hj hi hj (by omega) (by omega) hV hH hD
  · have hj : (j : ℕ) < (i : ℕ) := hji
    have hi : (i : ℕ) < n := i.isLt
    let p : Cone.UpperWindow n := ⟨(j, i), hji⟩
    obtain ⟨hV, hH, hD⟩ := triangleAffine_down_slopes f p
    exact boundary_bounds_of_slopes hf _ (j := j.val) (i := i.val) (jv := j.val + 1) (ih := i.val)
      hj.le hi (by omega) hj hi.le hV hH hD

/-- The deflated strip becomes the segment between the two deflated points. -/
theorem dualPoint_sub_eq_slack (f : Vertex n → ℝ) (r : RhombusIndex n) :
    dualPoint f (rhombusSideTriangles r).2 - dualPoint f (rhombusSideTriangles r).1 =
      rhombusSlack r f • rotateClockwise60 (sharedSideVector r) :=
  translatedPoint_sub_eq_slack f r _

/-- The exact coordinate margins at the three sides of the weight triangle. -/
theorem dualPoint_margins {f : Vertex n → ℝ} (hf : RhombusConcave f) (t : UnitTriangle n) :
    0 ≤ (dualPoint f t).1 ∧
      rightPart f n ≤ (dualPoint f t).2 - (dualPoint f t).1 ∧
      (dualPoint f t).2 ≤ outputPart f 1 - leftPart f n := by
  obtain ⟨hV, hH, hD⟩ := triangleAffine_boundary_bounds hf t
  simp only [dualPoint, triangleTranslation, Prod.fst_add, Prod.snd_add]
  constructor
  · linarith only [hD]
  · exact ⟨by linarith only [hH], by linarith only [hV]⟩

/-- Every deflated vertex of a positive lattice hive lies within the
triangle whose side length is the total exit weight. -/
theorem dualPoint_inTriangle_of_positive {f : Vertex n → ℝ}
    (hf : f ∈ Cone.positiveHiveLabels n) (t : UnitTriangle n) :
    InTriangle ((LatticeDensities.fromLabels f).weight n) (dualPoint f t) := by
  have hn : 0 < n := by
    rcases t with ⟨⟨j, i⟩, _⟩ | ⟨⟨j, i⟩, _⟩ <;> exact (Nat.zero_le i.val).trans_lt i.isLt
  have hL : 0 ≤ leftPart f n := by
    rw [← leftRay_last f hn]
    exact density_nonnegative hf (.rayLeft n le_rfl)
  have hR : 0 ≤ rightPart f n := by
    rw [← rightRay_last f hn]
    exact density_nonnegative hf (.rayRight n le_rfl)
  obtain ⟨h₀, h₁, h₂⟩ := dualPoint_margins (Cone.mem_positiveHiveLabels_iff.mp hf).2.1 t
  rw [weight_fromLabels_eq_outputPart]
  exact ⟨h₀, by linarith only [h₁, hR], by linarith only [h₂, hL]⟩

end QtSelection.LR.Hive.Measure.Inflation
