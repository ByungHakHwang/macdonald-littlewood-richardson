import QtSelection.LR.Hive.Measure.Cone
import QtSelection.LR.Hive.Measure.Reconstruct
import Mathlib.Analysis.Convex.Intrinsic

/-!
# Positive hives and nonnegative balanced lattice measures

Restrict the normalized lattice correspondence to the positive-input hive
cone and to the supported balanced data with nonnegative densities.
-/

namespace QtSelection.LR.Hive.Measure

variable {n : ℕ}

namespace LatticeDensities

/-- Read a coordinate of a lattice measure on an admissible edge or ray. -/
def atIndex {R : Type*} (d : LatticeDensities R) : DensityIndex n → R
  | .vertical j i _ _ => d.vertical j i
  | .horizontal j i _ _ => d.horizontal j i
  | .diagonal j i _ _ => d.diagonal j i
  | .rayLeft i _ => d.leftExit i
  | .rayRight i _ => d.rightExit i
  | .rayDiagonal i _ => d.diagonalExit i

@[simp] theorem fromLabels_atIndex {R : Type*} [AddCommGroup R]
    (f : Vertex n → R) (i : DensityIndex n) : (fromLabels f).atIndex i = density f i := by
  cases i <;> rfl

end LatticeDensities

/-- Nonnegative balanced measures on the lattice with the prescribed rays. -/
abbrev PositiveLatticeMeasure (n : ℕ) := {d : LatticeDensities ℝ //
  d.Supported n ∧ d.Balanced n ∧ ∀ i : DensityIndex n, 0 ≤ d.atIndex i}

/-- The positive-input hive cone is in bijection with the supported nonnegative
balanced lattice measures. -/
def positiveLabelsEquivLatticeMeasures (n : ℕ) :
    Cone.positiveHiveLabels n ≃ PositiveLatticeMeasure n := by
  let e := LatticeDensities.normalizedLabelsEquiv n ℝ
  let source (f : Cone.positiveHiveLabels n) :=
    (⟨f.val, (Cone.mem_positiveHiveLabels_iff.mp f.property).1⟩ :
      {g : Vertex n → ℝ // g (Vertex.origin n) = 0})
  let target (d : PositiveLatticeMeasure n) :=
    (⟨d.val, d.property.1, d.property.2.1⟩ :
      {c : LatticeDensities ℝ // c.Supported n ∧ c.Balanced n})
  refine
    { toFun := fun f ↦ ⟨(e (source f)).val, (e (source f)).property.1,
        (e (source f)).property.2, ?_⟩
      invFun := fun d ↦ ⟨(e.symm (target d)).val, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro i
    change 0 ≤ (LatticeDensities.fromLabels f.val).atIndex i
    rw [LatticeDensities.fromLabels_atIndex]
    exact density_nonnegative f.property i
  · apply (mem_positiveHiveLabels_iff_density_nonnegative (e.symm (target d)).property).mpr
    intro i
    rw [← LatticeDensities.fromLabels_atIndex]
    change 0 ≤ (e (e.symm (target d))).val.atIndex i
    rw [e.apply_symm_apply]
    exact d.property.2.2 i
  · intro f
    apply Subtype.ext
    change (e.symm (e (source f))).val = f.val
    rw [e.symm_apply_apply]
  · intro d
    apply Subtype.ext
    change (e (e.symm (target d))).val = d.val
    rw [e.apply_symm_apply]

end QtSelection.LR.Hive.Measure
