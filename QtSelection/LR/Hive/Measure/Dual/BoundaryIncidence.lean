import QtSelection.LR.Hive.Measure.Dual.DeflationCoordinates

/-!
# Boundary strips in the deflated hive

Each side of the original triangle contributes one dual exit of density
one per unit edge. Its position is obtained by following the dual
direction from the incident unit triangle for a distance equal to the
original boundary-edge density.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation

variable {n : ℕ}

/-- The up triangle touching the indexed unit boundary edge in the
specified primal direction. -/
def triangleAtBoundaryEdge (d : EdgeOrientation) (k : Fin n) : UpTriangle n :=
  match d with
  | .vertical => ⟨(⟨0, Nat.zero_lt_of_lt k.isLt⟩, k), Nat.zero_le _⟩
  | .horizontal => ⟨(k, ⟨n - 1, by have := k.isLt; omega⟩), by
      have := k.isLt
      change k.val ≤ n - 1
      omega⟩
  | .diagonal => ⟨(k, k), le_rfl⟩

/-- The density of that primal unit boundary edge. -/
def boundaryEdgeDensity (f : Vertex n → ℝ) (d : EdgeOrientation) (k : Fin n) : ℝ :=
  match d with
  | .vertical => verticalDensity f 0 k.val
  | .horizontal => horizontalDensity f k.val n
  | .diagonal => diagonalDensity f k.val k.val

/-- The outward direction of the corresponding dual ray. -/
def dualBoundaryVector : EdgeOrientation → ℝ × ℝ
  | .vertical => (-1, 0)
  | .horizontal => (1, 1)
  | .diagonal => (0, -1)

/-- The point on the side of the dual triangle where the ray exits. -/
def dualBoundaryPoint (f : Vertex n → ℝ) (d : EdgeOrientation) (k : Fin n) : ℝ × ℝ :=
  let M := outputPart f 1
  match d with
  | .vertical => (0, M - leftPart f (k.val + 1))
  | .horizontal => (M - rightPart f (k.val + 1), M)
  | .diagonal => (M - outputPart f (k.val + 1), M - outputPart f (k.val + 1))

/-- The dual segment from the deflated up triangle to the boundary has
length equal to the native boundary edge density. Its outward ray starts
at the exact partial-sum coordinate used by the swapped boundary word. -/
theorem dualBoundaryPoint_eq (f : Vertex n → ℝ) (d : EdgeOrientation) (k : Fin n) :
    dualBoundaryPoint f d k = dualPoint f (.inl (triangleAtBoundaryEdge d k)) +
      boundaryEdgeDensity f d k • dualBoundaryVector d := by
  have hk := k.isLt
  have hn : 0 < n := Nat.zero_lt_of_lt hk
  have hnStep : n - 1 + 1 = n := by omega
  let M := outputPart f 1
  cases d with
  | vertical =>
    have hPart : leftPart f (k.val + 1) = verticalSlope f 0 k.val := by
      simp [leftPart, verticalSlope, Nat.succ_le_of_lt hk]
    have hD : verticalDensity f 0 k.val = M - diagonalSlope f 0 k.val := by
      simp [M, verticalDensity, diagonalSlope, hk]
      ring
    rw [dualPoint_eq_of_upTriangle]
    simp only [triangleAtBoundaryEdge, dualBoundaryPoint, boundaryEdgeDensity,
      dualBoundaryVector, hPart, hD, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
    apply Prod.ext <;> dsimp [M] <;> ring
  | horizontal =>
    have hPart : rightPart f (k.val + 1) = horizontalSlope f k.val n := by
      simp [rightPart, horizontalSlope, Nat.succ_le_of_lt hk]
    have hV : horizontalDensity f k.val n = verticalSlope f k.val (n - 1) := by
      simp [horizontalDensity, verticalSlope, hk, hnStep]
    have hTelescopes : diagonalSlope f k.val (n - 1) =
        verticalSlope f k.val (n - 1) + horizontalSlope f k.val n := by
      rw [diagonalSlope, verticalSlope, horizontalSlope, hnStep]
      abel
    rw [dualPoint_eq_of_upTriangle]
    simp only [triangleAtBoundaryEdge, dualBoundaryPoint, boundaryEdgeDensity,
      dualBoundaryVector, hPart, hV, hTelescopes, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
    apply Prod.ext <;> dsimp [M] <;> ring
  | diagonal =>
    have hPart : outputPart f (k.val + 1) = diagonalSlope f k.val k.val := by
      simp [outputPart, diagonalSlope, Nat.succ_le_of_lt hk]
    have hJ : diagonalDensity f k.val k.val = horizontalSlope f k.val (k.val + 1) := by
      simp [diagonalDensity, horizontalSlope, hk]
    have hTelescopes : diagonalSlope f k.val k.val =
        verticalSlope f k.val k.val + horizontalSlope f k.val (k.val + 1) := by
      rw [diagonalSlope, verticalSlope, horizontalSlope]
      abel
    rw [dualPoint_eq_of_upTriangle]
    simp only [triangleAtBoundaryEdge, dualBoundaryPoint, boundaryEdgeDensity,
      dualBoundaryVector, hPart, hJ, hTelescopes, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
    apply Prod.ext <;> dsimp [M] <;> ring

end QtSelection.LR.Hive.Measure.Inflation
