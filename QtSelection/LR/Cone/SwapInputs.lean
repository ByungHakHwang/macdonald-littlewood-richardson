import QtSelection.LR.Cone.Padding
import QtSelection.LR.Cone.Support
import QtSelection.LR.Schur

/-!
# Exchanging the two input lists of a positive hive boundary

Commutativity of Littlewood–Richardson coefficients preserves the dense
set of coefficient rays. Its closure is the entire positive boundary
cone, so the linear input exchange preserves local boundary directions
and their dimensions, including with prescribed row caps.
-/

namespace QtSelection.LR.Cone

open Hive

variable {n : ℕ}

/-- Exchange the two input lists and keep the output list. -/
def swapBoundaryInputs {R : Type*} (b : HiveBoundary n R) : HiveBoundary n R :=
  (b.2.1, b.1, b.2.2)

@[simp] theorem swapBoundaryInputs_involutive {R : Type*} (b : HiveBoundary n R) :
    swapBoundaryInputs (swapBoundaryInputs b) = b := by
  rcases b with ⟨l, r, o⟩
  rfl

/-- Exchanging the inputs is a linear involution on the real boundary space. -/
def swapBoundaryInputsLinearEquiv (n : ℕ) : HiveBoundary n ℝ ≃ₗ[ℝ] HiveBoundary n ℝ where
  toFun := swapBoundaryInputs
  invFun := swapBoundaryInputs
  left_inv := swapBoundaryInputs_involutive
  right_inv := swapBoundaryInputs_involutive
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem swapBoundaryInputsLinearEquiv_apply (b : HiveBoundary n ℝ) :
    swapBoundaryInputsLinearEquiv n b = swapBoundaryInputs b := rfl

@[simp] theorem swapBoundaryInputs_realShapeBoundary (lam mu nu : YoungDiagram) :
    swapBoundaryInputs (realBoundary (shapeBoundary n lam mu nu)) =
      realBoundary (shapeBoundary n mu lam nu) := rfl

theorem swapBoundaryInputs_mem_coefficientRays {x : HiveBoundary n ℝ}
    (hx : x ∈ coefficientRays n) : swapBoundaryInputs x ∈ coefficientRays n := by
  obtain ⟨lam, mu, nu, t, hL, hR, hO, hC, ht, rfl⟩ := hx
  exact ⟨mu, lam, nu, t, hR, hL, hO, (coefficient_comm lam mu nu) ▸ hC, ht, rfl⟩

/-- The real cone is invariant under exchanging the two input lists. -/
theorem swapBoundaryInputs_mem_positiveBoundary {b : HiveBoundary n ℝ}
    (hb : b ∈ positiveBoundary n) : swapBoundaryInputs b ∈ positiveBoundary n := by
  let e := swapBoundaryInputsLinearEquiv n
  have hClosed : IsClosed (e ⁻¹' positiveBoundary n) :=
    (isClosed_positiveBoundary n).preimage e.toLinearMap.continuous_of_finiteDimensional
  have hSubset : coefficientRays n ⊆ e ⁻¹' positiveBoundary n := by
    intro x hx
    change swapBoundaryInputs x ∈ positiveBoundary n
    rw [← closure_coefficientRays]
    exact subset_closure (swapBoundaryInputs_mem_coefficientRays hx)
  have h := closure_minimal hSubset hClosed
  rw [closure_coefficientRays] at h
  exact h hb

@[simp] theorem swapBoundaryInputs_mem_positiveBoundary_iff (b : HiveBoundary n ℝ) :
    swapBoundaryInputs b ∈ positiveBoundary n ↔ b ∈ positiveBoundary n := by
  constructor
  · intro h
    simpa only [swapBoundaryInputs_involutive] using swapBoundaryInputs_mem_positiveBoundary h
  · exact swapBoundaryInputs_mem_positiveBoundary

@[simp] theorem boundaryTailZero_swapBoundaryInputs_iff (l r o : ℕ)
    (b : HiveBoundary n ℝ) :
    BoundaryTailZero r l o (swapBoundaryInputs b) ↔ BoundaryTailZero l r o b :=
  ⟨fun h ↦ ⟨h.2.1, h.1, h.2.2⟩, fun h ↦ ⟨h.2.1, h.1, h.2.2⟩⟩

/-- Exchanging the inputs also exchanges their row caps. -/
theorem image_swapBoundaryInputs_cappedPositiveBoundary (l r o : ℕ) :
    swapBoundaryInputs '' (positiveBoundary n ∩ {b | BoundaryTailZero l r o b}) =
      positiveBoundary n ∩ {b | BoundaryTailZero r l o b} := by
  ext b
  constructor
  · rintro ⟨a, ⟨ha, haTail⟩, rfl⟩
    exact ⟨swapBoundaryInputs_mem_positiveBoundary ha,
      (boundaryTailZero_swapBoundaryInputs_iff l r o a).mpr haTail⟩
  · rintro ⟨hb, hbTail⟩
    exact ⟨swapBoundaryInputs b, ⟨swapBoundaryInputs_mem_positiveBoundary hb,
      (boundaryTailZero_swapBoundaryInputs_iff r l o b).mpr hbTail⟩,
      swapBoundaryInputs_involutive b⟩

private theorem image_twoSidedDirections_linearEquiv {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (C : Set E) (b : E) :
    e '' twoSidedDirections C b = twoSidedDirections (e '' C) (e b) := by
  ext v
  constructor
  · rintro ⟨w, ⟨t, ht, hp, hm⟩, rfl⟩
    exact ⟨t, ht, ⟨b + t • w, hp, by simp⟩, ⟨b - t • w, hm, by simp⟩⟩
  · rintro ⟨t, ht, ⟨p, hp, hpEq⟩, ⟨q, hq, hqEq⟩⟩
    have hp' : p = b + t • e.symm v := e.injective (by simpa using hpEq)
    have hq' : q = b - t • e.symm v := e.injective (by simpa using hqEq)
    exact ⟨e.symm v, ⟨t, ht, hp' ▸ hp, hq' ▸ hq⟩, e.apply_symm_apply v⟩

/-- The two-sided directions are carried bijectively through input exchange. -/
theorem image_swapBoundaryInputs_twoSidedDirections (C : Set (HiveBoundary n ℝ))
    (b : HiveBoundary n ℝ) :
    swapBoundaryInputs '' twoSidedDirections C b =
      twoSidedDirections (swapBoundaryInputs '' C) (swapBoundaryInputs b) :=
  image_twoSidedDirections_linearEquiv (swapBoundaryInputsLinearEquiv n) C b

private theorem finrank_span_twoSidedDirections_image_swapBoundaryInputs
    (C : Set (HiveBoundary n ℝ)) (b : HiveBoundary n ℝ) :
    Module.finrank ℝ (Submodule.span ℝ
      (twoSidedDirections (swapBoundaryInputs '' C) (swapBoundaryInputs b))) =
      Module.finrank ℝ (Submodule.span ℝ (twoSidedDirections C b)) := by
  rw [← image_swapBoundaryInputs_twoSidedDirections]
  change Module.finrank ℝ (Submodule.span ℝ (((swapBoundaryInputsLinearEquiv n).toLinearMap) ''
      twoSidedDirections C b)) = Module.finrank ℝ (Submodule.span ℝ (twoSidedDirections C b))
  rw [← Submodule.map_span]
  exact (swapBoundaryInputsLinearEquiv n).finrank_map_eq _

/-- Exchanging the inputs and their row caps preserves the local face dimension. -/
theorem finrank_span_twoSidedDirections_capped_swapBoundaryInputs (l r o : ℕ)
    (b : HiveBoundary n ℝ) :
    Module.finrank ℝ (Submodule.span ℝ (twoSidedDirections
      (positiveBoundary n ∩ {y | BoundaryTailZero r l o y}) (swapBoundaryInputs b))) =
      Module.finrank ℝ (Submodule.span ℝ (twoSidedDirections
        (positiveBoundary n ∩ {y | BoundaryTailZero l r o y}) b)) := by
  have h := finrank_span_twoSidedDirections_image_swapBoundaryInputs
    (positiveBoundary n ∩ {y | BoundaryTailZero l r o y}) b
  rw [image_swapBoundaryInputs_cappedPositiveBoundary] at h
  exact h

/-- The local row-capped boundary face of a diagram triple has the same
dimension after exchanging the input diagrams. -/
theorem finrank_span_twoSidedDirections_capped_shapeBoundary_swapInputs (n : ℕ)
    (lam mu nu : YoungDiagram) :
    Module.finrank ℝ (Submodule.span ℝ (twoSidedDirections
      (positiveBoundary n ∩ {b | BoundaryTailZero (mu.colLen 0) (lam.colLen 0) n b})
      (realBoundary (shapeBoundary n mu lam nu)))) =
      Module.finrank ℝ (Submodule.span ℝ (twoSidedDirections
        (positiveBoundary n ∩ {b | BoundaryTailZero (lam.colLen 0) (mu.colLen 0) n b})
        (realBoundary (shapeBoundary n lam mu nu)))) := by
  have h := finrank_span_twoSidedDirections_capped_swapBoundaryInputs (lam.colLen 0) (mu.colLen 0) n
    (realBoundary (shapeBoundary n lam mu nu))
  rw [swapBoundaryInputs_realShapeBoundary] at h
  exact h

/-- Input exchange preserves the row-capped dimension at the rank given
by the sum of the two input heights. -/
theorem finrank_span_twoSidedDirections_capped_shapeBoundary_swapInputs_nativeRank
    (lam mu nu : YoungDiagram) :
    let r := lam.colLen 0 + mu.colLen 0
    let r' := mu.colLen 0 + lam.colLen 0
    Module.finrank ℝ (Submodule.span ℝ (twoSidedDirections
      (positiveBoundary r' ∩ {b | BoundaryTailZero (mu.colLen 0) (lam.colLen 0) r' b})
      (realBoundary (shapeBoundary r' mu lam nu)))) =
      Module.finrank ℝ (Submodule.span ℝ (twoSidedDirections
        (positiveBoundary r ∩ {b | BoundaryTailZero (lam.colLen 0) (mu.colLen 0) r b})
        (realBoundary (shapeBoundary r lam mu nu)))) := by
  dsimp only
  rw [Nat.add_comm (mu.colLen 0) (lam.colLen 0)]
  exact finrank_span_twoSidedDirections_capped_shapeBoundary_swapInputs _ lam mu nu

end QtSelection.LR.Cone
