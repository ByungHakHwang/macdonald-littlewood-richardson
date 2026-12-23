import QtSelection.LR.Hive.Measure.Dual.StableVertices

/-!
# Active hive constraints in reflected dual coordinates

A zero rhombus slack is a collapsed dual interior edge. Zero input parts
are exactly the corresponding corner positions of the reflected boundary
rays. These are the active linear constraints on a normalized placement.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {n : ℕ}

/-- The native hive constraint indexed by an interior rhombus. -/
def rhombusConstraint (r : RhombusIndex n) : HiveConstraint n :=
  match r with
  | .inl p => .inr (.inl p)
  | .inr (.inl p) => .inr (.inr (.inl p))
  | .inr (.inr p) => .inr (.inr (.inr (.inl p)))

@[simp] theorem hiveConstraint_rhombusConstraint (f : Vertex n → ℝ)
    (r : RhombusIndex n) :
    hiveConstraint n (rhombusConstraint r) f = rhombusSlack r f := by
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hi⟩)) <;> rfl

private theorem reflectChart_injective (s : ℝ) : Function.Injective (reflectChart s) := by
  intro p q h
  apply Prod.ext
  · have hI := congrArg Prod.snd h
    exact sub_right_inj.mp hI
  · have hJ := congrArg Prod.fst h
    exact sub_right_inj.mp hJ

/-- A signed label direction collapses an interior dual edge exactly when
its rhombus slack is zero. -/
theorem reflectedDualPoint_interior_eq_iff (f : Vertex n → ℝ) (r : RhombusIndex n) :
    reflectedDualPoint f (.inl (rhombusTriangles r).1) =
      reflectedDualPoint f (.inl (rhombusTriangles r).2) ↔ rhombusSlack r f = 0 := by
  change reflectChart (outputPart f 1) (dualPoint f (rhombusTriangles r).1) =
    reflectChart (outputPart f 1) (dualPoint f (rhombusTriangles r).2) ↔ _
  rw [(reflectChart_injective (outputPart f 1)).eq_iff]
  simp only [dualPoint, add_right_inj]
  have h := triangleTranslation_eq_iff_slack_eq_zero f r
  rcases r with (_ | (_ | _)) <;> simpa only [rhombusSideTriangles, Prod.swap, eq_comm] using h

/-- A left input constraint is the first coordinate of the corresponding
reflected ray on the right boundary. -/
theorem hiveConstraint_eq_reflected_left (f : Vertex n → ℝ) (i : Fin n) :
    hiveConstraint n (.inr (.inr (.inr (.inr (false, i))))) f =
      (reflectedDualPoint f (.inr (boundaryGridEdge .vertical i))).1 := by
  rw [reflectedDualPoint_boundary]
  change f (Vertex.left n i.succ) - f (Vertex.left n i.castSucc) = leftPart f (i.val + 1)
  have hi : 0 < i.val + 1 ∧ i.val + 1 ≤ n := ⟨Nat.succ_pos _, Nat.succ_le_of_lt i.isLt⟩
  rw [leftPart, ite_eq_left hi, Nat.add_sub_cancel,
    valueAt_chart f (Nat.zero_le _) hi.2, valueAt_chart f (Nat.zero_le _) i.isLt.le]
  rfl

/-- A right input constraint is the second coordinate of the corresponding
reflected ray on the left boundary. -/
theorem hiveConstraint_eq_reflected_right (f : Vertex n → ℝ) (i : Fin n) :
    hiveConstraint n (.inr (.inr (.inr (.inr (true, i))))) f =
      (reflectedDualPoint f (.inr (boundaryGridEdge .horizontal i))).2 := by
  rw [reflectedDualPoint_boundary]
  change f (Vertex.right n i.succ) - f (Vertex.right n i.castSucc) = rightPart f (i.val + 1)
  have hi : 0 < i.val + 1 ∧ i.val + 1 ≤ n := ⟨Nat.succ_pos _, Nat.succ_le_of_lt i.isLt⟩
  rw [rightPart, ite_eq_left hi, Nat.add_sub_cancel,
    valueAt_chart f hi.2 le_rfl, valueAt_chart f i.isLt.le le_rfl]
  rfl

/-- The full active kernel has an exact description using coincident dual
edge endpoints and zero input ray coordinates. -/
theorem mem_activeKernel_iff_reflected_zero_pattern {f g : Vertex n → ℝ}
    (hf : f (Vertex.origin n) = 0) :
    g ∈ activeKernel (hiveConstraint n) f ↔
      g (Vertex.origin n) = 0 ∧
      (∀ r : RhombusIndex n,
        reflectedDualPoint f (.inl (rhombusTriangles r).1) =
          reflectedDualPoint f (.inl (rhombusTriangles r).2) →
        reflectedDualPoint g (.inl (rhombusTriangles r).1) =
          reflectedDualPoint g (.inl (rhombusTriangles r).2)) ∧
      (∀ i : Fin n, (reflectedDualPoint f (.inr (boundaryGridEdge .vertical i))).1 = 0 →
        (reflectedDualPoint g (.inr (boundaryGridEdge .vertical i))).1 = 0) ∧
      (∀ i : Fin n, (reflectedDualPoint f (.inr (boundaryGridEdge .horizontal i))).2 = 0 →
        (reflectedDualPoint g (.inr (boundaryGridEdge .horizontal i))).2 = 0) := by
  constructor
  · intro hg
    have h : ∀ i, hiveConstraint n i f = 0 → hiveConstraint n i g = 0 := hg
    refine ⟨h (.inl false) hf, ?_, ?_, ?_⟩
    · intro r hz
      apply (reflectedDualPoint_interior_eq_iff g r).mpr
      rw [← hiveConstraint_rhombusConstraint]
      apply h
      rw [hiveConstraint_rhombusConstraint]
      exact (reflectedDualPoint_interior_eq_iff f r).mp hz
    · intro i
      rw [← hiveConstraint_eq_reflected_left, ← hiveConstraint_eq_reflected_left]
      exact h _
    · intro i
      rw [← hiveConstraint_eq_reflected_right, ← hiveConstraint_eq_reflected_right]
      exact h _
  · rintro ⟨hOrigin, hRhombus, hLeft, hRight⟩
    change ∀ i, hiveConstraint n i f = 0 → hiveConstraint n i g = 0
    intro i hi
    have hr (r : RhombusIndex n) :
        hiveConstraint n (rhombusConstraint r) f = 0 →
          hiveConstraint n (rhombusConstraint r) g = 0 := by
      rw [hiveConstraint_rhombusConstraint, hiveConstraint_rhombusConstraint,
        ← reflectedDualPoint_interior_eq_iff, ← reflectedDualPoint_interior_eq_iff]
      exact hRhombus r
    rcases i with (b | (p | (p | (p | ⟨b, i⟩))))
    · cases b
      · exact hOrigin
      · change -g (Vertex.origin n) = 0
        rw [hOrigin, neg_zero]
    · exact hr (.inl p) hi
    · exact hr (.inr (.inl p)) hi
    · exact hr (.inr (.inr p)) hi
    · cases b
      · rw [hiveConstraint_eq_reflected_left] at hi ⊢
        exact hLeft i hi
      · rw [hiveConstraint_eq_reflected_right] at hi ⊢
        exact hRight i hi

end QtSelection.LR.Hive.Measure.Inflation
