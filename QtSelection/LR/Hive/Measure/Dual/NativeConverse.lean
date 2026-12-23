import QtSelection.LR.Hive.Measure.Dual.NativeCoverage
import QtSelection.LR.Hive.Measure.Planar.NativePaths

/-!
# Native line placement induces reflected dual coordinates

The raw reflected endpoints lie at native vertices. Every supported
unit edge of a raw strip preserves its line, so its two endpoints do
also. Collapsed strips remain collapsed through vertex identity.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone LatticePresentation

variable {m n : ℕ} {f : Vertex m → ℝ}

theorem exists_nativeVertex_of_integer_labels
    (hf : f ∈ positiveHiveLabels m) (hM : outputPart f 1 = (n : ℝ))
    (hZ : ∃ z : Vertex m → ℤ, ∀ p, f p = (z p : ℝ)) :
    ∃ v : DualNode m → Vertex n, ∀ a, point (v a) = reflectedDualPoint f a := by
  classical
  have h (a : DualNode m) : ∃ v : Vertex n, point v = reflectedDualPoint f a := by
    obtain ⟨⟨j, i⟩, hp⟩ := exists_integerPoint_of_integer_labels hf hZ a
    have ht := reflectedDualPoint_inTriangle hf a
    rw [hM, hp] at ht
    have hji : (j : ℝ) ≤ i := ht.2.1
    have hin : (i : ℝ) ≤ (n : ℝ) := ht.2.2
    exact ⟨Vertex.chart n j i (by exact_mod_cast hji) (by exact_mod_cast hin), hp.symm⟩
  exact ⟨fun a ↦ Classical.choose (h a), fun a ↦ Classical.choose_spec (h a)⟩

/-- A native vertex is determined by its real chart coordinates. -/
theorem nativePoint_injective : Function.Injective (point (n := n)) := by
  intro p q h
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · exact Nat.cast_injective (congrArg Prod.fst h)
  · exact Nat.cast_injective (congrArg Prod.snd h)

/-- All native line equations imply the line equation of every raw
reflected segment, including those of length zero. -/
theorem nativePlacement_reflected_edge_line
    (hf : f ∈ positiveHiveLabels m) (hM : outputPart f 1 = (n : ℝ))
    (hOutput : ∀ k : Fin m, 0 < outputPart f (k.val + 1))
    (D : PositiveLatticeMeasure n)
    (hSample : (reflectedDeflation hf hM hOutput).sample = D.val)
    (v : DualNode m → Vertex n) (hv : ∀ a, point (v a) = reflectedDualPoint f a)
    (x : Vertex n → ℝ × ℝ)
    (hLine : ∀ e : Edge n, 0 < edgeWeight D.val e →
      lineCoordinate e.val.1 (x (edgeSource e)) = lineCoordinate e.val.1 (x (edgeTarget e)))
    (e : GridEdge m) :
    lineCoordinate (reflectedDirection e.orientation) (x (v (dualSource e))) =
      lineCoordinate (reflectedDirection e.orientation) (x (v (dualTarget e))) := by
  by_cases he : 0 < dualEdgeLength f e
  · let a : PositiveDualEdge f := ⟨e, he⟩
    let P := rawReflectedDeflation hf hM hOutput
    let d := reflectedDirection e.orientation
    let p := ((v (dualSource e)).val.1.val, (v (dualSource e)).val.2.val)
    let q := ((v (dualTarget e)).val.1.val, (v (dualTarget e)).val.2.val)
    have hP : integerPoint p = reflectedDualPoint f (dualSource e) := hv _
    have hQ : integerPoint q = reflectedDualPoint f (dualTarget e) := hv _
    have hAlign : OrientedSegment d (integerPoint p) (integerPoint q) := by
      rw [hP, hQ]
      exact reflectedDualPoint_orientedSegment f e he
    have hp : InTriangle (n : ℝ) (integerPoint p) := by
      rw [hP]
      exact P.inside (dualSource e)
    have hq : InTriangle (n : ℝ) (integerPoint q) := by
      rw [hQ]
      exact P.inside (dualTarget e)
    have hvPos (j i : ℕ) (hOn : OnSegment d (integerPoint p) (integerPoint q) (integerPoint (j, i))) :
        0 < edgeDensity D.val d j i := by
      rw [hP, hQ] at hOn
      have hh := P.densityAt_pos_of_segment a (integerPoint (j, i)) hOn one_ne_zero
      change 0 < P.densityAt d (integerPoint (j, i)) at hh
      rw [← P.mergeNodes_densityAt] at hh
      change 0 < (reflectedDeflation hf hM hOutput).densityAt d (integerPoint (j, i)) at hh
      rw [← PlanarPresentation.sample_edgeArray, hSample] at hh
      have hEdge : edgeArray D.val d j i = edgeDensity D.val d j i := by
        cases e.orientation <;> rfl
      rwa [hEdge] at hh
    have hh := line_eq_of_integral_segment hLine hAlign hp hq hvPos
    have hP' : placedAt x p.1 p.2 = x (v (dualSource e)) := placedAt_native x _
    have hQ' : placedAt x q.1 q.2 = x (v (dualTarget e)) := placedAt_native x _
    rwa [hP', hQ'] at hh
  · have hz : dualEdgeLength f e = 0 := le_antisymm (not_lt.mp he) (dualEdgeLength_nonneg hf e)
    have hs := reflectedDualPoint_eq_of_length_zero f e hz
    have hV : v (dualTarget e) = v (dualSource e) := nativePoint_injective
      ((hv (dualTarget e)).trans (hs.trans (hv (dualSource e)).symm))
    rw [hV]

end QtSelection.LR.Hive.Measure.Inflation
