import QtSelection.LR.Hive.Measure.Dual.ExtendPlacement
import QtSelection.LR.Hive.Measure.Dual.IntegralCoordinates
import QtSelection.LR.Hive.Measure.Dual.ReflectedDeflation
import QtSelection.LR.Hive.Measure.Planar.HiveRigidity

/-!
# Native edges covered by the reflected dual segments

An integral-endpoint segment contributing to a lattice unit edge
covers both of its endpoints. The reflected deflation therefore
provides the same line constraints as all supported native edges.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone LatticePresentation

variable {m n : ℕ} {f : Vertex m → ℝ}

/-- Every positive native edge has both endpoints on one reflected dual
segment of its own direction. -/
theorem reflectedDeflation_covers_native_edge
    (hf : f ∈ positiveHiveLabels m)
    (hM : outputPart f 1 = (n : ℝ))
    (hOutput : ∀ k : Fin m, 0 < outputPart f (k.val + 1))
    (hGrid : ∀ v : DualNode m, ∃ p : ℕ × ℕ, reflectedDualPoint f v = integerPoint p)
    (D : PositiveLatticeMeasure n)
    (hSample : (reflectedDeflation hf hM hOutput).sample = D.val)
    (e : Edge n) (hPos : 0 < edgeWeight D.val e) :
    ∃ a : GridEdge m, reflectedDirection a.orientation = e.val.1 ∧
      CoveredByDualEdge f (point (edgeSource e)) a ∧
      CoveredByDualEdge f (point (edgeTarget e)) a := by
  let P := rawReflectedDeflation hf hM hOutput
  let j := e.val.2.val.1.val
  let i := e.val.2.val.2.val
  have hArray (d : EdgeOrientation) : edgeArray D.val d j i = edgeDensity D.val d j i := by
    cases d <;> rfl
  have hp : 0 < P.densityAt e.val.1 (integerPoint (j, i)) := by
    rw [← P.mergeNodes_densityAt]
    change 0 < (reflectedDeflation hf hM hOutput).densityAt e.val.1 (integerPoint (j, i))
    rw [← PlanarPresentation.sample_edgeArray, hSample, hArray]
    exact hPos
  obtain ⟨a, ha, hx⟩ := P.exists_segment_of_densityAt_pos hp
  have hDir : reflectedDirection a.val.orientation = e.val.1 := ha
  have hx' : OnSegment e.val.1 (reflectedDualPoint f (dualSource a.val))
      (reflectedDualPoint f (dualTarget a.val)) (integerPoint (j, i)) := hx
  obtain ⟨p, hp⟩ := hGrid (dualSource a.val)
  obtain ⟨q, hq⟩ := hGrid (dualTarget a.val)
  have hAlign := reflectedDualPoint_orientedSegment f a.val a.property
  rw [hDir, hp, hq] at hAlign
  rw [hp, hq] at hx'
  have hCovered := integerPoint_unit_mem_segment hAlign hx'
  rw [← hp, ← hq] at hCovered
  refine ⟨a.val, hDir, ?_, ?_⟩
  · rcases e with ⟨⟨d, v⟩, he⟩
    cases d
    · exact ⟨a.property, hCovered.1⟩
    · exact ⟨a.property, hCovered.1⟩
    · exact ⟨a.property, hCovered.2⟩
  · rcases e with ⟨⟨d, v⟩, he⟩
    cases d
    · exact ⟨a.property, hCovered.2⟩
    · exact ⟨a.property, hCovered.2⟩
    · exact ⟨a.property, hCovered.1⟩

end QtSelection.LR.Hive.Measure.Inflation
