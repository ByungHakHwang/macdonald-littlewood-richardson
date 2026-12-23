import QtSelection.LR.Hive
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar shifts of real hive boundaries

Adding a linear function of the two lattice coordinates preserves
rhombus concavity. The left, right and diagonal boundary slopes shift
by the corresponding two scalars and their sum.
-/

noncomputable section

namespace QtSelection.LR.Hive

variable {n : ℕ}

private def affineShift (a b : ℝ) (p : Vertex n) : ℝ :=
  a * (p.val.2.val : ℝ) + b * (p.val.1.val : ℝ)

/-- Shift the slopes by a normalized affine lattice function. -/
def scalarShift (h : Hive n ℝ) (a b : ℝ) : Hive n ℝ := by
  refine ⟨h.val + affineShift a b, ?_, ?_, ?_, ?_⟩
  · change h.val (Vertex.origin n) + affineShift a b (Vertex.origin n) = 0
    rw [h.apply_origin]
    simp [affineShift, Vertex.chart]
  · intro j i hj hi
    have hOld := h.rhombusConcave.1 j i hj hi
    simp only [Pi.add_apply, affineShift, Vertex.chart, Nat.cast_add, Nat.cast_one]
    unfold Vertex.chart at hOld
    linarith
  · intro j i hj hi
    have hOld := h.rhombusConcave.2.1 j i hj hi
    simp only [Pi.add_apply, affineShift, Vertex.chart, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    unfold Vertex.chart at hOld
    linarith
  · intro j i hj hi
    have hOld := h.rhombusConcave.2.2 j i hj hi
    simp only [Pi.add_apply, affineShift, Vertex.chart, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    unfold Vertex.chart at hOld
    linarith

/-- The boundary of a scalar-shifted hive has precisely the scalar
shifts of the input slopes and their sum on the output side. -/
theorem boundary_scalarShift (h : Hive n ℝ) (a b : ℝ) :
    boundary (scalarShift h a b) =
      (fun i ↦ (boundary h).1 i + a, fun i ↦ (boundary h).2.1 i + b, fun i ↦ (boundary h).2.2 i + (a+b)) := by
  ext i
  · simp only [boundary_left, scalarShift, Pi.add_apply, affineShift, Vertex.left,
      Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Nat.cast_add, Nat.cast_zero, Nat.cast_one, mul_zero, add_zero]
    ring
  · simp only [boundary_right, scalarShift, Pi.add_apply, affineShift, Vertex.right,
      Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  · simp only [boundary_diagonal, scalarShift, Pi.add_apply, affineShift, Vertex.diagonal,
      Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring

/-- Scalar shifts preserve feasibility of the normalized hive boundary. -/
theorem nonempty_fibre_scalarShift_iff (α β γ : Fin n → ℝ) (a b : ℝ) :
    Nonempty (Fibre (α,β,γ)) ↔
      Nonempty (Fibre (fun i ↦ α i+a, fun i ↦ β i+b, fun i ↦ γ i+(a+b))) := by
  constructor
  · rintro ⟨⟨h,hh⟩⟩
    exact ⟨⟨scalarShift h a b,by rw [boundary_scalarShift,hh]⟩⟩
  · rintro ⟨⟨h,hh⟩⟩
    refine ⟨⟨scalarShift h (-a) (-b),?_⟩⟩
    rw [boundary_scalarShift,hh]
    ext i <;> ring

end QtSelection.LR.Hive
