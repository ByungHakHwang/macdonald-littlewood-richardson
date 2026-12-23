import QtSelection.LR.Hive.Measure.Dual.ExitMultiplicity
import QtSelection.LR.Hive.Measure.Dual.ReflectedDeflation
import QtSelection.LR.Hive.Measure.Planar.HiveRigidity
import QtSelection.LR.Schur

/-!
# The exits of the reflected deflation

Grouping all ray nodes that share a real exit coordinate yields the
padded row multiplicity. That gives the exact exit arrays of the
conjugated and exchanged hive boundary.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {n m : ℕ} {f : Vertex n → ℝ}

private theorem sum_rowExit_eq_extendExit (p : YoungDiagram) (hp : p.rowLen 0 ≤ m) (x : ℝ) :
    (∑ k : Fin n, if (p.rowLen k.val : ℝ) = x then (1 : ℝ) else 0) =
      PlanarPresentation.extendExit m (fun j ↦ (paddedRowMultiplicity n p j : ℝ)) x := by
  classical
  by_cases hx : ∃ j : Fin (m + 1), (j.val : ℝ) = x
  · obtain ⟨j, rfl⟩ := hx
    rw [PlanarPresentation.extendExit_natCast _ (Nat.le_of_lt_succ j.isLt)]
    unfold paddedRowMultiplicity
    rw [Finset.card_filter]
    simp only [Nat.cast_inj, Nat.cast_sum, Nat.cast_one, Nat.cast_zero, Nat.cast_ite]
  · have hRow (k : Fin n) : (p.rowLen k.val : ℝ) ≠ x := by
      intro hk
      have hle : p.rowLen k.val ≤ m := (p.rowLen_anti 0 k.val (Nat.zero_le _)).trans hp
      exact hx ⟨⟨p.rowLen k.val, Nat.lt_succ_of_le hle⟩, hk⟩
    have hNo (j : Fin (m + 1)) : (j.val : ℝ) ≠ x := fun hj ↦ hx ⟨j, hj⟩
    simp [PlanarPresentation.extendExit, hRow, hNo]

private theorem exitAt_eq_boundary_sum {E : Type*} [Fintype E]
    (P : PlanarPresentation m (DualNode n) E)
    (hPoint : ∀ v, P.point v = reflectedDualPoint f v)
    (hRay : ∀ d v, P.ray d v = rawDualRay (reflectedDirection d) v)
    (d : EdgeOrientation) (x : ℝ) :
    P.exitAt d x =
      ∑ k : Fin n, if PlanarPresentation.rayCoordinate d
        (reflectedDualPoint f (.inr (boundaryGridEdge (reflectedDirection d) k))) = x
        then 1 else 0 := by
  classical
  simp only [PlanarPresentation.exitAt, hPoint, hRay, Fintype.sum_sum_type, rawDualRay,
    ite_self, Finset.sum_const_zero, zero_add]
  calc
    _ = ∑ z : EdgeOrientation × Fin n, if z.1 = reflectedDirection d then
        (if PlanarPresentation.rayCoordinate d (reflectedDualPoint f (.inr
          (boundaryGridEdge z.1 z.2))) = x then (1 : ℝ) else 0) else 0 := by
      symm
      apply Fintype.sum_equiv (boundaryGridEquiv n)
      rintro ⟨e, k⟩
      change (if e = reflectedDirection d then
          (if PlanarPresentation.rayCoordinate d (reflectedDualPoint f (.inr
            (boundaryGridEdge e k))) = x then (1 : ℝ) else 0) else 0) =
        (if PlanarPresentation.rayCoordinate d (reflectedDualPoint f (.inr
            (boundaryGridEdge e k))) = x then
          (if (boundaryGridEdge e k).val.orientation = reflectedDirection d then 1 else 0) else 0)
      rw [boundaryGridEdge_orientation]
      by_cases he : e = reflectedDirection d <;> simp [he]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (reflectedDirection d)]
      · simp
      · intro e _ he
        simp [he]
      · simp

private theorem HasExits_of_reflected_point_ray {E : Type*} [Fintype E]
    (P : PlanarPresentation m (DualNode n) E)
    (hPoint : ∀ v, P.point v = reflectedDualPoint f v)
    (hRay : ∀ d v, P.ray d v = rawDualRay (reflectedDirection d) v)
    {lam mu nu : YoungDiagram} {g : Vertex m → ℝ}
    (hN : nu.colLen 0 = n) (hnL : lam.colLen 0 ≤ n) (hnR : mu.colLen 0 ≤ n)
    (hmL : lam.rowLen 0 ≤ m) (hmR : mu.rowLen 0 ≤ m) (hmO : nu.rowLen 0 ≤ m)
    (hfBoundary : boundaryMap f = realBoundary (shapeBoundary n lam mu nu))
    (hgBoundary : boundaryMap g = realBoundary (shapeBoundary m mu.transpose lam.transpose nu.transpose)) :
    P.HasExits (LatticeDensities.fromLabels g) := by
  classical
  have hEx := exits_of_conjugate_boundary_eq_paddedRowMultiplicities
    hN hnL hnR hmL hmR hmO hgBoundary
  intro d x
  rw [exitAt_eq_boundary_sum P hPoint hRay]
  cases d with
  | vertical =>
    simp only [reflectedDirection, reflectedDualPoint_boundary, PlanarPresentation.rayCoordinate,
      PlanarPresentation.exitArray, leftPart_succ_eq_rowLen hfBoundary hnL]
    rw [show (LatticeDensities.fromLabels g).rightExit = _ from
      congrArg (Prod.fst ∘ Prod.snd) hEx]
    exact sum_rowExit_eq_extendExit lam hmL x
  | horizontal =>
    simp only [reflectedDirection, reflectedDualPoint_boundary, PlanarPresentation.rayCoordinate,
      PlanarPresentation.exitArray, outputPart_succ_eq_rowLen hfBoundary hN.le]
    rw [show (LatticeDensities.fromLabels g).diagonalExit = _ from
      congrArg (Prod.snd ∘ Prod.snd) hEx]
    exact sum_rowExit_eq_extendExit nu hmO x
  | diagonal =>
    simp only [reflectedDirection, reflectedDualPoint_boundary, PlanarPresentation.rayCoordinate,
      PlanarPresentation.exitArray, rightPart_succ_eq_rowLen hfBoundary hnR]
    rw [show (LatticeDensities.fromLabels g).leftExit = _ from congrArg Prod.fst hEx]
    exact sum_rowExit_eq_extendExit mu hmR x

/-- The reflected deflation has the exact real exit coordinates and densities
of the hive with exchanged and conjugated boundary diagrams. -/
theorem reflectedDeflation_hasExits_of_conjugate_boundary
    (hf : f ∈ positiveHiveLabels n) (hM : outputPart f 1 = (m : ℝ))
    (hOutput : ∀ k : Fin n, 0 < outputPart f (k.val + 1))
    {lam mu nu : YoungDiagram} {g : Vertex m → ℝ}
    (hN : nu.colLen 0 = n) (hnL : lam.colLen 0 ≤ n) (hnR : mu.colLen 0 ≤ n)
    (hmL : lam.rowLen 0 ≤ m) (hmR : mu.rowLen 0 ≤ m) (hmO : nu.rowLen 0 ≤ m)
    (hfBoundary : boundaryMap f = realBoundary (shapeBoundary n lam mu nu))
    (hgBoundary : boundaryMap g = realBoundary (shapeBoundary m mu.transpose lam.transpose nu.transpose)) :
    (reflectedDeflation hf hM hOutput).HasExits (LatticeDensities.fromLabels g) := by
  rw [reflectedDeflation, PlanarPresentation.mergeNodes_hasExits_iff]
  exact HasExits_of_reflected_point_ray (rawReflectedDeflation hf hM hOutput)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) hN hnL hnR hmL hmR hmO hfBoundary hgBoundary

/-- Transposing all diagrams and exchanging the inputs preserves the coefficient. -/
theorem coefficient_transpose_inputSwap (lam mu nu : YoungDiagram) :
    coefficient mu.transpose lam.transpose nu.transpose = coefficient lam mu nu :=
  (coefficient_transpose mu lam nu).trans (coefficient_comm mu lam nu)

/-- For an LR-one boundary the reflected deflation agrees, at every real
point, with the planar lattice measure of the conjugated hive. -/
theorem reflectedDeflation_densityAt_eq_hive_of_LR_one
    (hf : f ∈ positiveHiveLabels n) (hM : outputPart f 1 = (m : ℝ))
    (hOutput : ∀ k : Fin n, 0 < outputPart f (k.val + 1))
    {lam mu nu : YoungDiagram}
    (hN : nu.colLen 0 = n) (hnL : lam.colLen 0 ≤ n) (hnR : mu.colLen 0 ≤ n)
    (hmL : lam.rowLen 0 ≤ m) (hmR : mu.rowLen 0 ≤ m) (hmO : nu.rowLen 0 ≤ m)
    (hOne : coefficient lam mu nu = 1)
    (hfBoundary : boundaryMap f = realBoundary (shapeBoundary n lam mu nu))
    (g : positiveHiveLabels m)
    (hgBoundary : boundaryMap g.val = realBoundary (shapeBoundary m mu.transpose lam.transpose nu.transpose))
    (d : EdgeOrientation) (x : ℝ × ℝ) :
    (reflectedDeflation hf hM hOutput).densityAt d x =
      (latticePresentation (positiveLabelsEquivLatticeMeasures m g)).densityAt d x := by
  have hOne' := (coefficient_transpose_inputSwap lam mu nu).trans hOne
  exact PlanarPresentation.densityAt_eq_hive_of_LR_one
    (by simpa using hmR) (by simpa using hmL) (by simpa using hmO) hOne' g hgBoundary
    (reflectedDeflation hf hM hOutput) (reflectedDeflation_balanced hf hM hOutput)
    (reflectedDeflation_hasExits_of_conjugate_boundary hf hM hOutput
      hN hnL hnR hmL hmR hmO hfBoundary hgBoundary) d x

/-- The reflected planar measure of a positive integral-shaped LR-one hive
is the canonical planar measure of a positive hive of the conjugated shape. -/
theorem reflectedDeflation_exists_latticePresentation_of_LR_one
    (hf : f ∈ positiveHiveLabels n) (hM : outputPart f 1 = (m : ℝ))
    (hOutput : ∀ k : Fin n, 0 < outputPart f (k.val + 1))
    {lam mu nu : YoungDiagram}
    (hN : nu.colLen 0 = n) (hnL : lam.colLen 0 ≤ n) (hnR : mu.colLen 0 ≤ n)
    (hmL : lam.rowLen 0 ≤ m) (hmR : mu.rowLen 0 ≤ m) (hmO : nu.rowLen 0 ≤ m)
    (hOne : coefficient lam mu nu = 1)
    (hfBoundary : boundaryMap f = realBoundary (shapeBoundary n lam mu nu)) :
    ∃ g : positiveHiveLabels m,
      boundaryMap g.val = realBoundary (shapeBoundary m mu.transpose lam.transpose nu.transpose) ∧
      (reflectedDeflation hf hM hOutput).HasExits (LatticeDensities.fromLabels g.val) ∧
      ∀ d x, (reflectedDeflation hf hM hOutput).densityAt d x =
        (latticePresentation (positiveLabelsEquivLatticeMeasures m g)).densityAt d x := by
  have hOne' := (coefficient_transpose_inputSwap lam mu nu).trans hOne
  have hPos : 0 < coefficient mu.transpose lam.transpose nu.transpose := hOne'.symm ▸ Nat.one_pos
  have hBoundary := (coefficient_pos_iff_mem_positiveBoundary
    (n := m) (lam := mu.transpose) (mu := lam.transpose) (nu := nu.transpose)
    (by simpa using hmR) (by simpa using hmL) (by simpa using hmO)).mp hPos
  obtain ⟨⟨g⟩, hL, hR⟩ := mem_positiveBoundary_iff.mp hBoundary
  have hg : g.val.val ∈ positiveHiveLabels m := by
    refine mem_positiveHiveLabels_iff.mpr ⟨g.val.property.1, g.val.rhombusConcave, ?_, ?_⟩
    · change ∀ i, 0 ≤ (boundary g.val).1 i
      rwa [g.property]
    · change ∀ i, 0 ≤ (boundary g.val).2.1 i
      rwa [g.property]
  refine ⟨⟨g.val.val, hg⟩, g.property, ?_, ?_⟩
  · exact reflectedDeflation_hasExits_of_conjugate_boundary hf hM hOutput
      hN hnL hnR hmL hmR hmO hfBoundary g.property
  · exact reflectedDeflation_densityAt_eq_hive_of_LR_one hf hM hOutput
      hN hnL hnR hmL hmR hmO hOne hfBoundary ⟨g.val.val, hg⟩ g.property

private theorem sample_congr {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    {P : PlanarPresentation m V E} {Q : PlanarPresentation m W F}
    (hDensity : ∀ d x, P.densityAt d x = Q.densityAt d x) (hExit : ∀ d x, P.exitAt d x = Q.exitAt d x) :
    P.sample = Q.sample := by
  simp only [PlanarPresentation.sample, hDensity, hExit]

/-- Sampling the reflected LR-one presentation gives precisely the native
lattice densities and exit arrays of the exchanged conjugate hive. -/
theorem reflectedDeflation_sample_eq_hive_of_LR_one
    (hf : f ∈ positiveHiveLabels n) (hM : outputPart f 1 = (m : ℝ))
    (hOutput : ∀ k : Fin n, 0 < outputPart f (k.val + 1))
    {lam mu nu : YoungDiagram}
    (hN : nu.colLen 0 = n) (hnL : lam.colLen 0 ≤ n) (hnR : mu.colLen 0 ≤ n)
    (hmL : lam.rowLen 0 ≤ m) (hmR : mu.rowLen 0 ≤ m) (hmO : nu.rowLen 0 ≤ m)
    (hOne : coefficient lam mu nu = 1)
    (hfBoundary : boundaryMap f = realBoundary (shapeBoundary n lam mu nu))
    (g : positiveHiveLabels m)
    (hgBoundary : boundaryMap g.val = realBoundary (shapeBoundary m mu.transpose lam.transpose nu.transpose)) :
    (reflectedDeflation hf hM hOutput).sample = LatticeDensities.fromLabels g.val := by
  let A := positiveLabelsEquivLatticeMeasures m g
  have hExits (d : EdgeOrientation) (x : ℝ) :=
    (reflectedDeflation_hasExits_of_conjugate_boundary hf hM hOutput
      hN hnL hnR hmL hmR hmO hfBoundary hgBoundary d x).trans (latticePresentation_hasExits A d x).symm
  exact (sample_congr (reflectedDeflation_densityAt_eq_hive_of_LR_one hf hM hOutput
    hN hnL hnR hmL hmR hmO hOne hfBoundary g hgBoundary) hExits).trans (sample_latticePresentation A)

end QtSelection.LR.Hive.Measure.Inflation
