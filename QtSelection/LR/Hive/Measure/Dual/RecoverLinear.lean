import QtSelection.LR.Hive.Measure.Dual.RecoverLabels
import QtSelection.LR.Hive.Measure.FiniteCoordinates

/-!
# Linear coordinates for the reflected dual vertices

The positions of triangle nodes are linear in the primal labels.
The compatible position arrays form a subspace, and normalized primal
labels are linearly equivalent to this subspace.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation

variable {n : ℕ}

/-- The reflected coordinates of all triangle nodes, read simultaneously. -/
def triangleCoordinateLinear (n : ℕ) :
    (Vertex n → ℝ) →ₗ[ℝ] (UnitTriangle n → ℝ × ℝ) where
  toFun f t := reflectedDualPoint f (.inl t)
  map_add' f g := by
    funext t
    cases t <;> apply Prod.ext <;>
      simp only [reflectedDualPoint_triangle, triangleAffine, Pi.add_apply, Prod.fst_add,
        Prod.snd_add] <;> ring
  map_smul' a f := by
    funext t
    cases t <;> apply Prod.ext <;>
      simp only [reflectedDualPoint_triangle, triangleAffine, Pi.smul_apply, RingHom.id_apply,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

@[simp] theorem triangleCoordinateLinear_apply (f : Vertex n → ℝ) (t : UnitTriangle n) :
    triangleCoordinateLinear n f t = reflectedDualPoint f (.inl t) := rfl

private def lineCoordinateLinear : EdgeOrientation → (ℝ × ℝ) →ₗ[ℝ] ℝ
  | .vertical => LinearMap.fst ℝ ℝ ℝ
  | .horizontal => LinearMap.snd ℝ ℝ ℝ
  | .diagonal => LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ

private theorem lineCoordinateLinear_apply (d : EdgeOrientation) (p : ℝ × ℝ) :
    lineCoordinateLinear d p = lineCoordinate d p := by cases d <;> rfl

/-- The position arrays with matching line coordinates on every interior side. -/
def compatibleDualCoordinateSubmodule (n : ℕ) : Submodule ℝ (UnitTriangle n → ℝ × ℝ) :=
  (LinearMap.pi fun r : RhombusIndex n ↦
    let a := lineCoordinateLinear (reflectedDirection (GridEdge.ofRhombus r).orientation)
    a.comp (LinearMap.proj (rhombusTriangles r).1) -
      a.comp (LinearMap.proj (rhombusTriangles r).2)).ker

@[simp] theorem mem_compatibleDualCoordinateSubmodule {x : UnitTriangle n → ℝ × ℝ} :
    x ∈ compatibleDualCoordinateSubmodule n ↔ CompatibleDualCoordinates x := by
  change (fun r : RhombusIndex n ↦
    lineCoordinateLinear (reflectedDirection (GridEdge.ofRhombus r).orientation)
        (x (rhombusTriangles r).1) -
      lineCoordinateLinear (reflectedDirection (GridEdge.ofRhombus r).orientation)
        (x (rhombusTriangles r).2)) = 0 ↔ CompatibleDualCoordinates x
  rw [funext_iff]
  simp only [Pi.zero_apply, sub_eq_zero, lineCoordinateLinear_apply, CompatibleDualCoordinates]

/-- Taking reflected positions is a linear equivalence, with the
normalized potential as inverse. -/
def normalizedLabelsLinearEquivDualCoordinates (n : ℕ) :
    normalizedLabelSubmodule n ≃ₗ[ℝ] compatibleDualCoordinateSubmodule n where
  toFun f := ⟨triangleCoordinateLinear n f.val, mem_compatibleDualCoordinateSubmodule.mpr
    (compatibleDualCoordinates_reflectedDualPoint f.val)⟩
  invFun x := ⟨recoverLabels x.val, mem_normalizedLabelSubmodule.mpr (recoverLabels_origin x.val)⟩
  left_inv f := Subtype.ext
    ((eq_recoverLabels_of_reflectedDualPoint (mem_normalizedLabelSubmodule.mp f.property) (fun _ ↦ rfl)).symm)
  right_inv x := Subtype.ext (funext (reflectedDualPoint_recoverLabels
    (mem_compatibleDualCoordinateSubmodule.mp x.property)))
  map_add' f g := Subtype.ext ((triangleCoordinateLinear n).map_add f.val g.val)
  map_smul' a f := Subtype.ext ((triangleCoordinateLinear n).map_smul a f.val)

@[simp] theorem normalizedLabelsLinearEquivDualCoordinates_apply
    (f : normalizedLabelSubmodule n) (t : UnitTriangle n) :
    (normalizedLabelsLinearEquivDualCoordinates n f).val t = reflectedDualPoint f.val (.inl t) := rfl

@[simp] theorem normalizedLabelsLinearEquivDualCoordinates_symm_apply
    (x : compatibleDualCoordinateSubmodule n) :
    ((normalizedLabelsLinearEquivDualCoordinates n).symm x).val = recoverLabels x.val := rfl

end QtSelection.LR.Hive.Measure.Inflation
