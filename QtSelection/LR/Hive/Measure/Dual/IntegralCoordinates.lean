import QtSelection.LR.Hive.Measure.Dual.RecoverLabels
import QtSelection.LR.Hive.Fulton.General
import QtSelection.LR.Hive.Measure.Planar.IntegerSegments

/-!
# Integral reflected coordinates for multiplicity-one hives

The unique real hive with an integral multiplicity-one boundary is the
real cast of the integer hive. The reflected triangle and ray positions
are integral differences of its labels.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {n : ℕ}

/-- An LR-one real hive at an integral boundary has integral labels. -/
theorem exists_integer_labels_of_LR_one {lam mu nu : YoungDiagram}
    (hL : lam.colLen 0 ≤ n) (hR : mu.colLen 0 ≤ n) (hO : nu.colLen 0 ≤ n)
    (hOne : coefficient lam mu nu = 1) (h : Hive n ℝ)
    (hBoundary : boundary h = realBoundary (shapeBoundary n lam mu nu)) :
    ∃ z : Vertex n → ℤ, ∀ p, h.val p = (z p : ℝ) := by
  have hCount : count (shapeBoundary n lam mu nu) = 1 := by
    rwa [← coefficient_eq_hive_count hL hR hO]
  rw [count_eq_natCard, Nat.card_eq_one_iff_unique] at hCount
  obtain ⟨k⟩ := hCount.2
  let g := integerFibreToReal k
  obtain ⟨u, _, hUnique⟩ := (coefficient_eq_one_iff_existsUnique_realHive hL hR hO).mp hOne
  have he : h = g.val := (hUnique h hBoundary).trans (hUnique g.val g.property).symm
  exact ⟨k.val.val, fun p ↦ (congrArg (fun h' : Hive n ℝ ↦ h'.val p) he).trans
    (integerFibreToReal_apply k p)⟩

private theorem intCast_valueAt (z : Vertex n → ℤ) (j i : ℕ) :
    valueAt (fun p ↦ (z p : ℝ)) j i = ((valueAt z j i : ℤ) : ℝ) := by
  unfold valueAt
  split <;> simp

private theorem intCast_exists_leftPart (z : Vertex n → ℤ) (i : ℕ) :
    leftPart (fun p ↦ (z p : ℝ)) i = ((leftPart z i : ℤ) : ℝ) := by
  unfold leftPart
  split <;> simp [intCast_valueAt]

private theorem intCast_exists_rightPart (z : Vertex n → ℤ) (i : ℕ) :
    rightPart (fun p ↦ (z p : ℝ)) i = ((rightPart z i : ℤ) : ℝ) := by
  unfold rightPart
  split <;> simp [intCast_valueAt]

private theorem intCast_exists_outputPart (z : Vertex n → ℤ) (i : ℕ) :
    outputPart (fun p ↦ (z p : ℝ)) i = ((outputPart z i : ℤ) : ℝ) := by
  unfold outputPart
  split <;> simp [intCast_valueAt]

private theorem exists_int_reflectedCoordinates (z : Vertex n → ℤ) (v : DualNode n) :
    ∃ j i : ℤ, reflectedDualPoint (fun p ↦ (z p : ℝ)) v = ((j : ℝ), (i : ℝ)) := by
  let f (p : Vertex n) : ℝ := (z p : ℝ)
  have hV (j i : ℕ) :
      verticalSlope f j i = ((valueAt z j (i + 1) - valueAt z j i : ℤ) : ℝ) := by
    simp [f, verticalSlope, intCast_valueAt]
  have hD (j i : ℕ) :
      diagonalSlope f j i = ((valueAt z (j + 1) (i + 1) - valueAt z j i : ℤ) : ℝ) := by
    simp [f, diagonalSlope, intCast_valueAt]
  change ∃ j i : ℤ, reflectedDualPoint f v = ((j : ℝ), (i : ℝ))
  rcases v with (t | t) | a
  · have ht := triangleAffine_up_slopes f t
    rw [reflectedDualPoint_triangle, add_comm, ht.2.2, ht.1, hV, hD]
    exact ⟨_, _, rfl⟩
  · have ht := triangleAffine_down_slopes f t
    rw [reflectedDualPoint_triangle, add_comm, ht.2.2, ht.1, hV, hD]
    exact ⟨_, _, rfl⟩
  · obtain ⟨⟨d, k⟩, rfl⟩ := (boundaryGridEquiv n).surjective a
    change ∃ j i : ℤ, reflectedDualPoint f (.inr (boundaryGridEdge d k)) = ((j : ℝ), (i : ℝ))
    rw [reflectedDualPoint_boundary]
    cases d with
    | vertical =>
      exact ⟨leftPart z (k.val + 1), outputPart z 1,
        Prod.ext (intCast_exists_leftPart z _) (intCast_exists_outputPart z _)⟩
    | horizontal =>
      exact ⟨0, rightPart z (k.val + 1), Prod.ext (by simp) (intCast_exists_rightPart z _)⟩
    | diagonal =>
      exact ⟨outputPart z (k.val + 1), outputPart z (k.val + 1),
        Prod.ext (intCast_exists_outputPart z _) (intCast_exists_outputPart z _)⟩

/-- Reflected nodes of an integrally labelled positive hive lie on the
native nonnegative lattice, including all boundary exits. -/
theorem exists_integerPoint_of_integer_labels {f : Vertex n → ℝ}
    (hf : f ∈ positiveHiveLabels n) (hz : ∃ z : Vertex n → ℤ, ∀ p, f p = (z p : ℝ))
    (v : DualNode n) :
    ∃ p : ℕ × ℕ, reflectedDualPoint f v = integerPoint p := by
  obtain ⟨z, hz'⟩ := hz
  have he : f = fun p ↦ (z p : ℝ) := funext hz'
  obtain ⟨j, i, hp⟩ := exists_int_reflectedCoordinates z v
  rw [← he] at hp
  have hInside := reflectedDualPoint_inTriangle hf v
  rw [hp] at hInside
  have hj' : (0 : ℝ) ≤ (j : ℝ) := hInside.1
  have hi' : (0 : ℝ) ≤ (i : ℝ) := hInside.1.trans hInside.2.1
  have hj : 0 ≤ j := by exact_mod_cast hj'
  have hi : 0 ≤ i := by exact_mod_cast hi'
  refine ⟨(j.toNat, i.toNat), hp.trans (Prod.ext ?_ ?_)⟩
  · change (j : ℝ) = (j.toNat : ℝ)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hj]
  · change (i : ℝ) = (i.toNat : ℝ)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hi]

end QtSelection.LR.Hive.Measure.Inflation
