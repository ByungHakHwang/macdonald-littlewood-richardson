import QtSelection.LR.Hive.Measure.Planar.Presentation

/-!
# Merging nodes at equal planar coordinates

The new node set is the finite image of the position map. Segments keep
their alignment and weight, and the rays at coincident nodes are added.
-/

namespace QtSelection.LR.Hive.Measure.PlanarPresentation

open Saturation

variable {n : ℕ} {V E : Type*} [Fintype V] [Fintype E]

/-- The finite set of planar coordinates occurring in the presentation. -/
noncomputable def mergedPointSet (P : PlanarPresentation n V E) : Finset (ℝ × ℝ) := by
  classical
  exact Finset.univ.image P.point

/-- One merged node for each distinct planar coordinate. -/
abbrev MergedNode (P : PlanarPresentation n V E) := ↥P.mergedPointSet

/-- Send an original node to the node at its coordinate. -/
noncomputable def nodeAt (P : PlanarPresentation n V E) (v : V) : P.MergedNode := by
  classical
  exact ⟨P.point v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩

@[simp] theorem nodeAt_val (P : PlanarPresentation n V E) (v : V) :
    (P.nodeAt v).val = P.point v := rfl

theorem nodeAt_surjective (P : PlanarPresentation n V E) : Function.Surjective P.nodeAt := by
  classical
  intro w
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp w.property
  exact ⟨v, Subtype.ext hv⟩

/-- Original nodes sent to the indicated merged node. -/
noncomputable def mergedFiber (P : PlanarPresentation n V E) (w : P.MergedNode) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ P.nodeAt v = w

@[simp] theorem mem_mergedFiber (P : PlanarPresentation n V E) (w : P.MergedNode) (v : V) :
    v ∈ P.mergedFiber w ↔ P.nodeAt v = w := by
  classical
  simp [mergedFiber]

theorem point_eq_of_mem_mergedFiber (P : PlanarPresentation n V E)
    {w : P.MergedNode} {v : V} (hv : v ∈ P.mergedFiber w) : P.point v = w.val :=
  congrArg Subtype.val ((P.mem_mergedFiber w v).mp hv)

private theorem mergedRay_eq_zero (P : PlanarPresentation n V E) (d : EdgeOrientation)
    (w : P.MergedNode) (h : ∀ v, P.point v = w.val → P.ray d v = 0) :
    (∑ v ∈ P.mergedFiber w, P.ray d v) = 0 := by
  exact Finset.sum_eq_zero fun v hv ↦ h v (P.point_eq_of_mem_mergedFiber hv)

/-- Merge coincident nodes and sum their outgoing ray densities. -/
noncomputable def mergeNodes (P : PlanarPresentation n V E) : PlanarPresentation n P.MergedNode E where
  point := Subtype.val
  inside w := by
    obtain ⟨v, rfl⟩ := P.nodeAt_surjective w
    exact P.inside v
  source := P.nodeAt ∘ P.source
  target := P.nodeAt ∘ P.target
  direction := P.direction
  aligned := P.aligned
  weight := P.weight
  ray d w := ∑ v ∈ P.mergedFiber w, P.ray d v
  weight_nonneg := P.weight_nonneg
  ray_nonneg d w := Finset.sum_nonneg fun v _ ↦ P.ray_nonneg d v
  right_anchor w hw := by
    by_contra h
    apply hw
    exact P.mergedRay_eq_zero .vertical w fun v hv ↦ by
      by_contra hn
      exact h (hv ▸ P.right_anchor v hn)
  diagonal_anchor w hw := by
    by_contra h
    apply hw
    exact P.mergedRay_eq_zero .horizontal w fun v hv ↦ by
      by_contra hn
      exact h (hv ▸ P.diagonal_anchor v hn)
  left_anchor w hw := by
    by_contra h
    apply hw
    exact P.mergedRay_eq_zero .diagonal w fun v hv ↦ by
      by_contra hn
      exact h (hv ▸ P.left_anchor v hn)
  diagonal_origin w hw := P.mergedRay_eq_zero .horizontal w fun v hv ↦
    P.diagonal_origin v (hv.symm ▸ hw)

/-- Merging does not change any bounded segment density. -/
@[simp] theorem mergeNodes_densityAt (P : PlanarPresentation n V E) (d : EdgeOrientation)
    (x : ℝ × ℝ) : P.mergeNodes.densityAt d x = P.densityAt d x := rfl

open Classical in
private theorem sum_endpoint_weights_eq_grouped (P : PlanarPresentation n V E)
    (endpt : E → V) (d : EdgeOrientation) (w : P.MergedNode) :
    (∑ e, if P.direction e = d ∧ P.nodeAt (endpt e) = w then P.weight e else 0) =
      ∑ v ∈ P.mergedFiber w, ∑ e, if P.direction e = d ∧ endpt e = v then P.weight e else 0 := by
  classical
  have h := Finset.sum_fiberwise_eq_sum_filter Finset.univ (P.mergedFiber w) endpt
    (fun e ↦ if P.direction e = d then P.weight e else 0)
  simp only [Finset.sum_filter, P.mem_mergedFiber] at h
  simpa only [← ite_and, and_comm] using h.symm

/-- The flux at a merged node is the sum of the original fluxes there. -/
theorem mergeNodes_flux (P : PlanarPresentation n V E) (d : EdgeOrientation) (w : P.MergedNode) :
    P.mergeNodes.flux d w = ∑ v ∈ P.mergedFiber w, P.flux d v := by
  classical
  have hRaw : P.mergeNodes.flux d w =
      (∑ v ∈ P.mergedFiber w, P.ray d v) +
        (∑ e, if P.direction e = d ∧ P.nodeAt (P.source e) = w then P.weight e else 0) -
        (∑ e, if P.direction e = d ∧ P.nodeAt (P.target e) = w then P.weight e else 0) := by
    unfold flux
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : P.direction e = d ∧ P.nodeAt (P.source e) = w <;>
        simp [mergeNodes, Function.comp_apply, he]
    · apply Finset.sum_congr rfl
      intro e _
      by_cases he : P.direction e = d ∧ P.nodeAt (P.target e) = w <;>
        simp [mergeNodes, Function.comp_apply, he]
  rw [hRaw, P.sum_endpoint_weights_eq_grouped P.source d w, P.sum_endpoint_weights_eq_grouped P.target d w]
  simp only [flux, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Pointwise balance of the grouped fluxes gives a balanced merged presentation. -/
theorem mergeNodes_balanced_of_grouped (P : PlanarPresentation n V E)
    (h : ∀ w : P.MergedNode,
      (∑ v ∈ P.mergedFiber w, P.flux .vertical v) = ∑ v ∈ P.mergedFiber w, P.flux .horizontal v)
    (h' : ∀ w : P.MergedNode,
      (∑ v ∈ P.mergedFiber w, P.flux .horizontal v) = ∑ v ∈ P.mergedFiber w, P.flux .diagonal v) :
    P.mergeNodes.Balanced := by
  intro w
  simpa only [P.mergeNodes_flux] using And.intro (h w) (h' w)

/-- Merging preserves all of the exit densities at every real coordinate. -/
@[simp] theorem mergeNodes_exitAt (P : PlanarPresentation n V E) (d : EdgeOrientation) (x : ℝ) :
    P.mergeNodes.exitAt d x = P.exitAt d x := by
  classical
  change (∑ w : P.MergedNode, if rayCoordinate d w.val = x
      then ∑ v ∈ P.mergedFiber w, P.ray d v else 0) =
    ∑ v, if rayCoordinate d (P.point v) = x then P.ray d v else 0
  calc
    _ = ∑ w : P.MergedNode, ∑ v ∈ P.mergedFiber w,
        if rayCoordinate d (P.point v) = x then P.ray d v else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      have hRay (v : V) (hv : v ∈ P.mergedFiber w) :
          rayCoordinate d (P.point v) = rayCoordinate d w.val :=
        congrArg (rayCoordinate d) (P.point_eq_of_mem_mergedFiber hv)
      by_cases hw : rayCoordinate d w.val = x
      · rw [ite_eq_left hw]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        simp [(hRay v hv).trans hw]
      · rw [ite_eq_right hw]
        symm
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        simp [hRay v hv, hw]
    _ = _ := by
      simpa only [mergedFiber] using
        (Finset.sum_fiberwise Finset.univ P.nodeAt
          (fun v ↦ if rayCoordinate d (P.point v) = x then P.ray d v else 0))

theorem mergeNodes_hasExits_iff (P : PlanarPresentation n V E) (D : LatticeDensities ℝ) :
    P.mergeNodes.HasExits D ↔ P.HasExits D := by
  simp only [HasExits, mergeNodes_exitAt]

end QtSelection.LR.Hive.Measure.PlanarPresentation
