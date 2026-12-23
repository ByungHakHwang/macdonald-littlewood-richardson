import QtSelection.LR.Horn.Inequalities
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Closedness of the padded classical inequalities

The trace equation and the classical inequalities are closed conditions on
the padded lists. This allows passage from rational tests to real lists.
-/

namespace QtSelection.LR.Horn

@[fun_prop] private theorem continuous_padSpectrum_apply {g n : ℕ} (i : Fin n) :
    Continuous (fun α : Fin g → ℝ ↦ padSpectrum α i) := by
  by_cases hi : i.val < g
  · simpa only [padSpectrum, dite_eq_left hi] using
      (continuous_apply (A := fun _ : Fin g ↦ ℝ) ⟨i.val, hi⟩)
  · simpa only [padSpectrum, dite_eq_right hi] using
      (continuous_const : Continuous (fun _ : Fin g → ℝ ↦ (0 : ℝ)))

private theorem isClosed_forall {ι : Sort*} {X : Type*} [TopologicalSpace X] {p : ι → X → Prop}
    (h : ∀ i, IsClosed {x | p i x}) : IsClosed {x | ∀ i, p i x} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem isClosed_trace_and_paddedClassical (r₁ r₂ : ℕ) :
    IsClosed {z : (Fin r₁ → ℝ) × (Fin r₂ → ℝ) × (Fin (r₁ + r₂) → ℝ) |
      TraceCondition z.1 z.2.1 z.2.2 ∧
        ClassicalInequalities (padSpectrum z.1) (padSpectrum z.2.1) z.2.2} := by
  have hTrace : IsClosed {z : (Fin r₁ → ℝ) × (Fin r₂ → ℝ) × (Fin (r₁ + r₂) → ℝ) |
      TraceCondition z.1 z.2.1 z.2.2} := by
    unfold TraceCondition
    exact isClosed_eq (by fun_prop) (by fun_prop)
  refine hTrace.inter ?_
  refine isClosed_forall fun _ ↦ isClosed_forall fun _ ↦ isClosed_forall fun _ ↦ ?_
  refine isClosed_forall fun _ ↦ isClosed_forall fun _ ↦ isClosed_forall fun _ ↦ ?_
  refine isClosed_forall fun _ ↦ isClosed_forall fun _ ↦ ?_
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- Arbitrarily close coordinatewise approximants preserve the trace and the padded tests. -/
theorem trace_and_paddedClassical_of_approx {r₁ r₂ : ℕ}
    {α : Fin r₁ → ℝ} {β : Fin r₂ → ℝ} {γ : Fin (r₁ + r₂) → ℝ}
    (h : ∀ ε > (0 : ℝ), ∃ (a : Fin r₁ → ℝ) (b : Fin r₂ → ℝ) (c : Fin (r₁ + r₂) → ℝ),
      TraceCondition a b c ∧ ClassicalInequalities (padSpectrum a) (padSpectrum b) c ∧
      (∀ i, |a i - α i| < ε) ∧ (∀ j, |b j - β j| < ε) ∧ (∀ k, |c k - γ k| < ε)) :
    TraceCondition α β γ ∧ ClassicalInequalities (padSpectrum α) (padSpectrum β) γ := by
  let C := {z : (Fin r₁ → ℝ) × (Fin r₂ → ℝ) × (Fin (r₁ + r₂) → ℝ) |
    TraceCondition z.1 z.2.1 z.2.2 ∧
      ClassicalInequalities (padSpectrum z.1) (padSpectrum z.2.1) z.2.2}
  change (α, β, γ) ∈ C
  have hClosed : IsClosed C := isClosed_trace_and_paddedClassical r₁ r₂
  apply hClosed.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a, b, c, hTrace, hHorn, ha, hb, hc⟩ := h ε hε
  refine ⟨(a, b, c), ⟨hTrace, hHorn⟩, ?_⟩
  have close {n : ℕ} {u v : Fin n → ℝ} (h : ∀ i, |u i - v i| < ε) : dist v u < ε :=
    (dist_pi_lt_iff hε).mpr fun i ↦ by
      rw [dist_comm, Real.dist_eq]
      exact h i
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
  exact ⟨close ha, close hb, close hc⟩

end QtSelection.LR.Horn
