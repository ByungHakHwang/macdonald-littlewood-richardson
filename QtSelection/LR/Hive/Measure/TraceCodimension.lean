import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Real.Basic

/-!
# Codimension of the attachment trace identities

The trace constraint for a measure is linear in the side length and the
positions of its attachment points. Independent attachment-density rows
make the combined trace map surjective. A linear perturbation satisfying
these identities therefore takes values in a kernel of known codimension.

This is the linear algebra of Angiuli–Bercovici, Lemma 3.3.
-/

namespace QtSelection.LR.Hive.Measure

variable {I J : Type*} [Fintype I]

/-- Evaluate the trace defect of each attachment-density row. The first
input coordinate is the side length. -/
def attachmentTraceMap (α : J → I → ℝ) (weight : J → ℝ) :
    (ℝ × (I → ℝ)) →ₗ[ℝ] (J → ℝ) :=
  (Matrix.of α).mulVecLin.comp (LinearMap.snd ℝ ℝ (I → ℝ)) -
    (LinearMap.fst ℝ ℝ (I → ℝ)).smulRight weight

@[simp] theorem attachmentTraceMap_apply (α : J → I → ℝ) (weight : J → ℝ)
    (z : ℝ × (I → ℝ)) (j : J) : attachmentTraceMap α weight z j =
      (∑ i, α j i * z.2 i) - weight j * z.1 := by
  simp [attachmentTraceMap, Matrix.mulVec, dotProduct, mul_comm]

/-- Independent attachment-density rows give independent trace constraints,
regardless of their entries in the side-length coordinate. -/
theorem attachmentTraceMap_surjective {α : J → I → ℝ} (hα : LinearIndependent ℝ α)
    (weight : J → ℝ) : Function.Surjective (attachmentTraceMap α weight) := by
  let M : Matrix J I ℝ := Matrix.of α
  have hRows : LinearIndependent ℝ M.row := hα
  intro y
  obtain ⟨x, hx⟩ := hRows.mulVec_surjective y
  refine ⟨(0, x), ?_⟩
  funext j
  rw [attachmentTraceMap_apply, mul_zero, sub_zero]
  exact congrFun hx j

variable [Fintype J]

/-- The common kernel of the trace identities has codimension equal to
how many independent attachment-density rows are imposed. -/
theorem finrank_attachmentTraceKernel_add_card {α : J → I → ℝ}
    (hα : LinearIndependent ℝ α) (weight : J → ℝ) :
    Module.finrank ℝ (attachmentTraceMap α weight).ker + Fintype.card J = Fintype.card I + 1 := by
  have h := (attachmentTraceMap α weight).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (attachmentTraceMap_surjective hα weight), finrank_top,
    Module.finrank_pi, Module.finrank_prod, Module.finrank_self, Module.finrank_pi] at h
  omega

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [Fintype J] in
/-- A supplied perturbation map satisfying the trace identities lands in
the common trace kernel. -/
theorem range_le_attachmentTraceKernel_iff (α : J → I → ℝ) (weight : J → ℝ)
    (Φ : E →ₗ[ℝ] (ℝ × (I → ℝ))) :
    Φ.range ≤ (attachmentTraceMap α weight).ker ↔
      ∀ γ : E, ∀ j : J, (∑ i, α j i * (Φ γ).2 i) = weight j * (Φ γ).1 := by
  constructor
  · intro h γ j
    have h0 : attachmentTraceMap α weight (Φ γ) = 0 := h ⟨γ, rfl⟩
    have hi := congrFun h0 j
    rw [attachmentTraceMap_apply, Pi.zero_apply] at hi
    exact sub_eq_zero.mp hi
  · rintro h z ⟨γ, rfl⟩
    change attachmentTraceMap α weight (Φ γ) = 0
    funext j
    rw [attachmentTraceMap_apply, h γ j, sub_self, Pi.zero_apply]

/-- If a perturbation map is injective and satisfies the trace equations,
the dimension bound is sharp precisely when it reaches the full kernel. -/
theorem finrank_add_card_eq_iff_full_trace_range {α : J → I → ℝ}
    (hα : LinearIndependent ℝ α) (weight : J → ℝ)
    (Φ : E →ₗ[ℝ] (ℝ × (I → ℝ))) (hInjective : Function.Injective Φ)
    (hTrace : ∀ γ : E, ∀ j : J, (∑ i, α j i * (Φ γ).2 i) = weight j * (Φ γ).1) :
    Module.finrank ℝ E + Fintype.card J = Fintype.card I + 1 ↔
      Φ.range = (attachmentTraceMap α weight).ker := by
  have hRange := (range_le_attachmentTraceKernel_iff α weight Φ).mpr hTrace
  rw [← finrank_attachmentTraceKernel_add_card hα weight, Nat.add_right_cancel_iff,
    (LinearEquiv.ofInjective Φ hInjective).finrank_eq]
  exact ⟨Submodule.eq_of_le_of_finrank_eq hRange, fun h ↦ congrArg (fun V : Submodule ℝ _ ↦ Module.finrank ℝ V) h⟩

end QtSelection.LR.Hive.Measure
