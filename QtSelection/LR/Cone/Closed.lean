import QtSelection.LR.Cone.Rational
import QtSelection.LR.Hive.Bridge
import QtSelection.Upstream.TauCeti.Hive.Fibre

/-!
# Closedness of the positive hive boundary cone

The clockwise boundary convention transports the proper boundary map for the
Tau Ceti real hive cone to the boundary coordinates of `HiveBoundary`.
-/

namespace QtSelection.LR.Cone

open Hive

private theorem continuous_clockwiseBoundaryEquiv (n : ℕ) :
    Continuous (clockwiseBoundaryEquiv n : HiveBoundary n ℝ → Fin 3 → Fin n → ℝ) := by
  apply continuous_pi
  intro side
  apply continuous_pi
  intro i
  fin_cases side
  · exact (continuous_apply i).comp continuous_fst
  · exact (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  · exact ((continuous_apply i.rev).comp (continuous_snd.comp continuous_snd)).neg

private theorem nonempty_fibre_iff_mem_range {n : ℕ} (b : HiveBoundary n ℝ) :
    Nonempty (Fibre b) ↔
      clockwiseBoundaryEquiv n b ∈
        Set.range (fun f : TauCeti.Hive.properCone n =>
          TauCeti.Hive.boundaryLinear ℝ n ℝ f.val) := by
  constructor
  · rintro ⟨h⟩
    let g := hiveEquiv n h.val
    have hg : g.boundary = clockwiseBoundaryEquiv n b := by
      rw [show g = hiveEquiv n h.val by rfl, hiveEquiv_boundary, h.property]
    obtain ⟨hcone, hboundary⟩ :=
      TauCeti.Hive.mem_realFibre_iff.mpr ⟨g, rfl, hg⟩
    exact ⟨⟨⇑g, hcone⟩, hboundary⟩
  · rintro ⟨f, hf⟩
    have hfib : f.val ∈ TauCeti.Hive.realFibre (clockwiseBoundaryEquiv n b) :=
      ⟨f.property, hf⟩
    obtain ⟨g, _, hg⟩ := TauCeti.Hive.mem_realFibre_iff.mp hfib
    let h := (hiveEquiv n : Hive n ℝ ≃ TauCeti.Hive n ℝ).symm g
    have hh : hiveEquiv n h = g := (hiveEquiv n).apply_symm_apply g
    refine ⟨⟨h, (clockwiseBoundaryEquiv n).injective ?_⟩⟩
    exact (hiveEquiv_boundary h).symm.trans (congrArg _ hh |>.trans hg)

/-- The real positive hive boundary cone is closed. -/
theorem isClosed_positiveBoundary (n : ℕ) : IsClosed (positiveBoundary n) := by
  let castBoundary := (clockwiseBoundaryEquiv n : HiveBoundary n ℝ → Fin 3 → Fin n → ℝ)
  let projectedCone := Set.range (fun f : TauCeti.Hive.properCone n =>
    TauCeti.Hive.boundaryLinear ℝ n ℝ f.val)
  have hEquality : positiveBoundary n =
      (castBoundary ⁻¹' projectedCone) ∩ ({b : HiveBoundary n ℝ | ∀ i, 0 ≤ b.1 i} ∩
        {b : HiveBoundary n ℝ | ∀ i, 0 ≤ b.2.1 i}) := by
    ext b
    change b ∈ positiveBoundary n ↔
      castBoundary b ∈ projectedCone ∧ (∀ i, 0 ≤ b.1 i) ∧ (∀ i, 0 ≤ b.2.1 i)
    rw [mem_positiveBoundary_iff, nonempty_fibre_iff_mem_range]
  have hFirst : IsClosed {b : HiveBoundary n ℝ | ∀ i, 0 ≤ b.1 i} := by
    rw [show {b : HiveBoundary n ℝ | ∀ i, 0 ≤ b.1 i} =
        ⋂ i : Fin n, {b : HiveBoundary n ℝ | 0 ≤ b.1 i} by ext b; simp]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
  have hSecond : IsClosed {b : HiveBoundary n ℝ | ∀ i, 0 ≤ b.2.1 i} := by
    rw [show {b : HiveBoundary n ℝ | ∀ i, 0 ≤ b.2.1 i} =
        ⋂ i : Fin n, {b : HiveBoundary n ℝ | 0 ≤ b.2.1 i} by ext b; simp]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  rw [hEquality]
  exact ((TauCeti.Hive.isClosed_range_boundary_properCone n).preimage
    (continuous_clockwiseBoundaryEquiv n)).inter (hFirst.inter hSecond)

/-- The real positive hive boundary cone is the closure of its rational points. -/
theorem closure_rational_positiveBoundary (n : ℕ) :
    closure (positiveBoundary n ∩ Set.range (rationalBoundaryCast (n := n))) =
      positiveBoundary n :=
  (closure_minimal Set.inter_subset_left (isClosed_positiveBoundary n)).antisymm
    (positiveBoundary_subset_closure_rational n)

end QtSelection.LR.Cone
