import QtSelection.LR.Hive.Measure.Dual.FiniteDeflationNetwork

/-!
# Geometric realization of the unreflected network

Restoring the primal origin tripod translates the interior deflated
points. The AB segments extend to the left boundary, and all other
lengths are preserved. The construction also permits zero output rows.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {n : ℕ} {f : Vertex n → ℝ} {origin : ℝ}

/-- The actual deflated position of a triangle or a boundary ray node. -/
def restoredDeflationPoint (f : Vertex n → ℝ) (origin : ℝ) : DualNode n → ℝ × ℝ
  | .inl t => dualPoint f t + (origin, origin)
  | .inr a => dualBoundaryPointWithOrigin f origin a.val.orientation (boundaryGridIndex a)

/-- The deflated segment length is its primal density, with the restored
tripod contributing exactly on the first side. -/
def restoredDeflationLength (f : Vertex n → ℝ) (origin : ℝ) (e : GridEdge n) : ℝ :=
  dualEdgeLength f e + if e.dualRhombus = none ∧ e.orientation = .vertical then origin else 0

@[simp] theorem restoredDeflationPoint_boundary (f : Vertex n → ℝ) (origin : ℝ)
    (d : EdgeOrientation) (k : Fin n) :
    restoredDeflationPoint f origin (.inr (boundaryGridEdge d k)) =
      dualBoundaryPointWithOrigin f origin d k := by
  simp [restoredDeflationPoint]

private theorem restoredDeflationLength_boundary (f : Vertex n → ℝ) (origin : ℝ)
    (d : EdgeOrientation) (k : Fin n) :
    restoredDeflationLength f origin (boundaryGridEdge d k).val =
      boundaryEdgeDensity f d k + if d = .vertical then origin else 0 := by
  rw [restoredDeflationLength, dualEdgeLength_of_boundary]
  simp [(boundaryGridEdge d k).property]

theorem restoredDeflationPoint_sub_eq (f : Vertex n → ℝ) (origin : ℝ) (e : GridEdge n) :
    restoredDeflationPoint f origin (dualTarget e) - restoredDeflationPoint f origin (dualSource e) =
      restoredDeflationLength f origin e • dualBoundaryVector e.orientation := by
  cases h : e.dualRhombus with
  | none =>
    let a : BoundaryGridEdge n := ⟨e, h⟩
    obtain ⟨⟨d, k⟩, ha⟩ := (boundaryGridEquiv n).surjective a
    have he : (boundaryGridEdge d k).val = e :=
      congrArg Subtype.val (show boundaryGridEdge d k = a from ha)
    rw [← he, dualTarget_of_boundary, dualSource_boundaryGridEdge,
      restoredDeflationPoint_boundary, restoredDeflationLength_boundary, boundaryGridEdge_orientation,
      dualBoundaryPointWithOrigin_eq]
    change _ + _ + _ - (_ + _) = _
    abel
  | some r =>
    have hOld := reflectedDualPoint_sub_eq f e
    rw [dualTarget_of_interior h, dualSource] at hOld ⊢
    have hX := congrArg Prod.fst hOld
    have hY := congrArg Prod.snd hOld
    cases hd : e.orientation <;> apply Prod.ext <;>
      simp only [reflectedDualPoint, reflectChart, restoredDeflationPoint, restoredDeflationLength,
        h, Option.some_ne_none, false_and, ite_false, add_zero, hd, reflectedDirection,
        nativeDirectionVector, dualBoundaryVector, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hX hY ⊢ <;>
      linarith only [hX, hY]

private theorem restoredDeflationPoint_inside (hf : f ∈ positiveHiveLabels n) (hc : 0 ≤ origin)
    (v : DualNode n) : InTriangle (outputPart f 1 + origin) (restoredDeflationPoint f origin v) := by
  rcases v with t | a
  · have ht := dualPoint_inTriangle_of_positive hf t
    rw [weight_fromLabels_eq_outputPart] at ht
    obtain ⟨h₀, h₁, h₂⟩ := ht
    refine ⟨add_nonneg h₀ hc, ?_, ?_⟩
    · change (dualPoint f t).1 + origin ≤ (dualPoint f t).2 + origin
      linarith only [h₁]
    · change (dualPoint f t).2 + origin ≤ outputPart f 1 + origin
      linarith only [h₂]
  · obtain ⟨⟨d, k⟩, rfl⟩ := (boundaryGridEquiv n).surjective a
    have hOld := reflectedDualPoint_inTriangle hf (.inr (boundaryGridEdge d k))
    rw [reflectedDualPoint_boundary] at hOld
    change InTriangle (outputPart f 1 + origin) (restoredDeflationPoint f origin (.inr (boundaryGridEdge d k)))
    rw [restoredDeflationPoint_boundary]
    cases d <;>
      simp only [InTriangle, dualBoundaryPointWithOrigin, reduceCtorEq, ite_false, ite_true,
        dualBoundaryPoint, Prod.fst_add, Prod.snd_add] at hOld ⊢ <;>
      exact ⟨by linarith [hOld.1, hOld.2.1, hOld.2.2],
        by linarith [hOld.1, hOld.2.1, hOld.2.2],
        by linarith [hOld.1, hOld.2.1, hOld.2.2]⟩

/-- The finite unreflected dual network of a positive hive and its
possibly nonzero primal origin tripod. No restriction on padded zero
rows is imposed, and coincident boundary rays remain present. -/
noncomputable def restoredDeflationNetwork (hf : f ∈ positiveHiveLabels n) (hc : 0 ≤ origin) :
    FiniteDeflationNetwork n (outputPart f 1 + origin) where
  point := restoredDeflationPoint f origin
  inside := restoredDeflationPoint_inside hf hc
  length := restoredDeflationLength f origin
  length_nonneg e := by
    unfold restoredDeflationLength
    exact add_nonneg (dualEdgeLength_nonneg hf e) (by split_ifs <;> first | exact hc | exact le_rfl)
  displacement := restoredDeflationPoint_sub_eq f origin
  ray_anchor d k := by
    rw [restoredDeflationPoint_boundary]
    cases d <;> simp [DualRayAnchored, dualBoundaryPointWithOrigin, dualBoundaryPoint]

/-- At every real side coordinate, the network counts the previously
identified geometric boundary ray sites. -/
theorem restoredDeflationNetwork_exitDensity_eq_coordinateCount (hf : f ∈ positiveHiveLabels n)
    (hc : 0 ≤ origin) (d : EdgeOrientation) (x : ℝ) :
    (restoredDeflationNetwork hf hc).exitDensity d x =
      (List.ofFn (unreflectedDualSideCoordinate f origin d)).count x := by
  classical
  unfold FiniteDeflationNetwork.exitDensity
  congr 1
  apply congrArg List.ofFn
  funext k
  change dualRayCoordinate (outputPart f 1 + origin) d
    (restoredDeflationPoint f origin (.inr (boundaryGridEdge d (if d = .diagonal then k.rev else k)))) =
      unreflectedDualSideCoordinate f origin d k
  rw [restoredDeflationPoint_boundary]
  cases d <;> rfl

/-- The word uses the exits of this same full geometric network. -/
theorem restoredDeflationNetwork_exitDensity_natCast (hf : f ∈ positiveHiveLabels n)
    (hc : 0 ≤ origin) (d : EdgeOrientation) (j : ℕ) :
    (restoredDeflationNetwork hf hc).exitDensity d (j : ℝ) =
      unreflectedDualRayMultiplicity f origin d j :=
  restoredDeflationNetwork_exitDensity_eq_coordinateCount hf hc d j

end QtSelection.LR.Hive.Measure.Inflation
