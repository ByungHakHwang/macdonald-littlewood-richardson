import QtSelection.LR.Hive.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# An integral hive with strictly decreasing boundary slopes

Adding the boundary of this hive to any nonnegative integral dilation of a
feasible integral boundary gives a regular integral boundary. The real fibres
along the resulting ray remain nonempty.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

/-- Regularity of the border means the three lists of successive slopes are
strictly decreasing. -/
def RegularBoundary {R : Type*} [Preorder R] (b : HiveBoundary n R) : Prop :=
  StrictAnti b.1 ∧ StrictAnti b.2.1 ∧ StrictAnti b.2.2

@[simp] theorem regularBoundary_realBoundary_iff (b : HiveBoundary n ℤ) :
    RegularBoundary (realBoundary b) ↔ RegularBoundary b := by
  simp [RegularBoundary, realBoundary, StrictAnti]

private def regularLabels (n : ℕ) (p : Vertex n) : ℤ :=
  let j : ℤ := (p.val.1 : ℕ)
  let i : ℤ := (p.val.2 : ℕ)
  (2 * (n : ℤ) + 1) * (i + j) - i ^ 2 - j ^ 2 + i * j

private theorem regularLabels_chart (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    regularLabels n (Vertex.chart n j i hji hin) =
      (2 * (n : ℤ) + 1) * ((i : ℤ) + (j : ℤ)) - (i : ℤ) ^ 2 - (j : ℤ) ^ 2 +
        (i : ℤ) * (j : ℤ) := rfl

/-- This quadratic labelling gives slack one in every unit rhombus and is
normalized at the origin. -/
def regularIntegerHive (n : ℕ) : IntegerHive n := by
  refine ⟨regularLabels n, ?_, ?_⟩
  · norm_num [regularLabels, Vertex.chart]
  · refine ⟨?_, ?_, ?_⟩
    · intro j i hji hin
      simp only [regularLabels_chart, Nat.cast_add, Nat.cast_one]
      nlinarith
    · intro j i hji hin
      simp only [regularLabels_chart, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      nlinarith
    · intro j i hji hin
      simp only [regularLabels_chart, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      nlinarith

/-- The integral slopes of the explicit regular hive. -/
def regularIntegralBoundary (n : ℕ) : HiveBoundary n ℤ := boundary (regularIntegerHive n)

private theorem regularIntegralBoundary_left (i : Fin n) :
    (regularIntegralBoundary n).1 i = 2 * (n : ℤ) - 2 * (i.val : ℤ) := by
  rw [regularIntegralBoundary, boundary_left]
  simp [regularIntegerHive, regularLabels, Vertex.left]
  ring

private theorem regularIntegralBoundary_right (i : Fin n) :
    (regularIntegralBoundary n).2.1 i = 3 * (n : ℤ) - 2 * (i.val : ℤ) := by
  rw [regularIntegralBoundary, boundary_right]
  simp [regularIntegerHive, regularLabels, Vertex.right]
  ring

private theorem regularIntegralBoundary_diagonal (i : Fin n) :
    (regularIntegralBoundary n).2.2 i = 4 * (n : ℤ) + 1 - 2 * (i.val : ℤ) := by
  rw [regularIntegralBoundary, boundary_diagonal]
  simp [regularIntegerHive, regularLabels, Vertex.diagonal]
  ring

theorem regularBoundary_regularIntegralBoundary (n : ℕ) :
    RegularBoundary (regularIntegralBoundary n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [regularIntegralBoundary_left, regularIntegralBoundary_left]
    omega
  · intro i j hij
    rw [regularIntegralBoundary_right, regularIntegralBoundary_right]
    omega
  · intro i j hij
    rw [regularIntegralBoundary_diagonal, regularIntegralBoundary_diagonal]
    omega

private def regularRealHive (n : ℕ) : Hive n ℝ := by
  let h := regularIntegerHive n
  have castLe (a b c d : ℤ) (hle : a + b ≤ c + d) : (a : ℝ) + b ≤ (c : ℝ) + d := by
    exact_mod_cast hle
  refine ⟨fun p ↦ (h.val p : ℝ), by simp, ?_⟩
  exact ⟨fun j i hj hi ↦ castLe _ _ _ _ (h.rhombusConcave.1 j i hj hi),
    fun j i hj hi ↦ castLe _ _ _ _ (h.rhombusConcave.2.1 j i hj hi),
    fun j i hj hi ↦ castLe _ _ _ _ (h.rhombusConcave.2.2 j i hj hi)⟩

private theorem boundary_regularRealHive (n : ℕ) :
    boundary (regularRealHive n) = realBoundary (regularIntegralBoundary n) := by
  ext i <;> exact (Int.cast_sub (R := ℝ) _ _).symm

/-- A ray of regular integral boundaries starting at the explicit strictly
decreasing border, in the direction of any feasible integral boundary. -/
def regularBoundaryRay (b : HiveBoundary n ℤ) (k : ℕ) : HiveBoundary n ℤ :=
  k • b + regularIntegralBoundary n

theorem realBoundary_regularBoundaryRay (b : HiveBoundary n ℤ) (k : ℕ) :
    realBoundary (regularBoundaryRay b k) =
      (k : ℝ) • realBoundary b + realBoundary (regularIntegralBoundary n) := by
  ext i <;> simp [realBoundary, regularBoundaryRay, nsmul_eq_mul]

theorem regularBoundary_regularBoundaryRay {b : HiveBoundary n ℤ}
    (hb : Nonempty (Fibre (realBoundary b))) (k : ℕ) :
    RegularBoundary (regularBoundaryRay b k) := by
  obtain ⟨h⟩ := hb
  have hLeft (i j : Fin n) (hij : i ≤ j) : b.1 j ≤ b.1 i := by
    have hs := boundary_left_antitone h.val hij
    rw [h.property] at hs
    exact Int.cast_le.mp hs
  have hRight (i j : Fin n) (hij : i ≤ j) : b.2.1 j ≤ b.2.1 i := by
    have hs := boundary_right_antitone h.val hij
    rw [h.property] at hs
    exact Int.cast_le.mp hs
  have hDiag (i j : Fin n) (hij : i ≤ j) : b.2.2 j ≤ b.2.2 i := by
    have hs := boundary_diagonal_antitone h.val hij
    rw [h.property] at hs
    exact Int.cast_le.mp hs
  obtain ⟨h₁, h₂, h₃⟩ := regularBoundary_regularIntegralBoundary n
  exact ⟨fun i j hij ↦ add_lt_add_of_le_of_lt (nsmul_le_nsmul_right (hLeft i j hij.le) k) (h₁ hij),
    fun i j hij ↦ add_lt_add_of_le_of_lt (nsmul_le_nsmul_right (hRight i j hij.le) k) (h₂ hij),
    fun i j hij ↦ add_lt_add_of_le_of_lt (nsmul_le_nsmul_right (hDiag i j hij.le) k) (h₃ hij)⟩

theorem nonempty_fibre_regularBoundaryRay {b : HiveBoundary n ℤ}
    (hb : Nonempty (Fibre (realBoundary b))) (k : ℕ) :
    Nonempty (Fibre (realBoundary (regularBoundaryRay b k))) := by
  obtain ⟨h⟩ := hb
  refine ⟨⟨k • h.val + regularRealHive n, ?_⟩⟩
  rw [map_add, map_nsmul, h.property, boundary_regularRealHive]
  ext i <;> simp [realBoundary, regularBoundaryRay]

end QtSelection.LR.Hive.Saturation
