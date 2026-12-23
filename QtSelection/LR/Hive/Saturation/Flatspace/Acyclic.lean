import QtSelection.LR.Hive.Saturation.Flatspace.EdgeAssignment
import QtSelection.LR.Hive.Saturation.Flatspace.PortIncidence

/-!
# Acyclicity for an extreme hive with small flatspaces

A circulation on the retained sides extends across each tight rhombus.
Its short edge receives the negative sum of the other two assignments in
the up triangle. The two channels ensure the down triangle has zero sum
as well. The resulting closed assignment integrates to a nonzero
fixed-boundary perturbation, contradicting extremality.
-/

open scoped Classical

namespace QtSelection.LR.Hive.Saturation

open Hive

variable {n : ℕ} {f : Vertex n → ℝ}

private noncomputable def retainedFlow (δ : RetainedEdge f → ℝ) (e : GridEdge n) : ℝ :=
  if h : e.Retained f then δ ⟨e, h⟩ else 0

private noncomputable def completeFlow (δ : RetainedEdge f → ℝ) (e : GridEdge n) : ℝ :=
  if h : e.Retained f then δ ⟨e, h⟩ else
    match e.dualRhombus with
    | none => 0
    | some r => -∑ d ∈ Finset.univ.erase e.orientation,
      retainedFlow δ (triangleSide (rhombusTriangles r).1 d)

private theorem completeFlow_retained (δ : RetainedEdge f → ℝ) (e : RetainedEdge f) :
    completeFlow δ e.val = δ e := by
  unfold completeFlow
  exact dite_eq_left e.property

private theorem completeFlow_short (δ : RetainedEdge f → ℝ) (r : RhombusIndex n)
    (hr : rhombusSlack r f = 0) : completeFlow δ (GridEdge.ofRhombus r) =
      -∑ d ∈ Finset.univ.erase (GridEdge.ofRhombus r).orientation,
        retainedFlow δ (triangleSide (rhombusTriangles r).1 d) := by
  have he : ¬ (GridEdge.ofRhombus r).Retained f :=
    fun h ↦ h r (GridEdge.dualRhombus_ofRhombus r) hr
  rw [completeFlow, dite_eq_right he, GridEdge.dualRhombus_ofRhombus]

private theorem completeFlow_sum_up (hSmall : SmallTiles f) (δ : RetainedEdge f → ℝ)
    {r : RhombusIndex n} (hr : rhombusSlack r f = 0) :
    ∑ d, completeFlow δ (triangleSide (rhombusTriangles r).1 d) = 0 := by
  let d₀ := (GridEdge.ofRhombus r).orientation
  have hErase := Finset.sum_erase_add (Finset.univ : Finset EdgeOrientation)
    (fun d ↦ completeFlow δ (triangleSide (rhombusTriangles r).1 d)) (Finset.mem_univ d₀)
  rw [← hErase]
  have hSum : (∑ d ∈ Finset.univ.erase d₀,
      completeFlow δ (triangleSide (rhombusTriangles r).1 d)) =
      ∑ d ∈ Finset.univ.erase d₀, retainedFlow δ (triangleSide (rhombusTriangles r).1 d) := by
    apply Finset.sum_congr rfl
    intro d hd
    let e := channelUpSide hSmall hr d (Finset.ne_of_mem_erase hd)
    change completeFlow δ e.val = retainedFlow δ e.val
    rw [completeFlow_retained δ e, retainedFlow, dite_eq_left e.property]
  rw [hSum, triangleSide_eq_of_mem_triangleSides (shortEdge_mem_triangleSides r).1,
    completeFlow_short δ r hr, add_neg_cancel]

private theorem completeFlow_opposite (hSmall : SmallTiles f) (δ : RetainedEdge f → ℝ)
    (hPort : ∀ p : TilePort n, (∑ e, if upTilePort e = p then δ e else 0) =
      ∑ e, if downTilePort e = some p then δ e else 0)
    {r : RhombusIndex n} (hr : rhombusSlack r f = 0) (d : EdgeOrientation) :
    completeFlow δ (triangleSide (rhombusTriangles r).1 d) =
      completeFlow δ (triangleSide (rhombusTriangles r).2 d) := by
  by_cases hd : d = (GridEdge.ofRhombus r).orientation
  · rw [(triangleSide_eq_iff_short_orientation r d).mpr hd]
  · let u := channelUpSide hSmall hr d hd
    let v := channelDownSide hSmall hr d hd
    change completeFlow δ u.val = completeFlow δ v.val
    rw [completeFlow_retained δ u, completeFlow_retained δ v]
    exact channel_flow_eq hSmall hr d hd δ (hPort (.inr (r, d)))

private theorem completeFlow_sum (hSmall : SmallTiles f) (δ : RetainedEdge f → ℝ)
    (hPort : ∀ p : TilePort n, (∑ e, if upTilePort e = p then δ e else 0) =
      ∑ e, if downTilePort e = some p then δ e else 0) (t : UnitTriangle n) :
    ∑ d, completeFlow δ (triangleSide t d) = 0 := by
  by_cases ht : SingletonTile f t
  · refine (Finset.sum_congr rfl fun d _ ↦ completeFlow_retained δ (singletonSide ht d)).trans ?_
    exact singleton_flow_sum_zero ht δ (hPort (.inl t))
  · obtain ⟨r, hr, he⟩ := not_not.mp ht
    rcases he with rfl | rfl
    · exact completeFlow_sum_up hSmall δ hr
    · refine (Finset.sum_congr rfl fun d _ ↦ (completeFlow_opposite hSmall δ hPort hr d).symm).trans ?_
      exact completeFlow_sum_up hSmall δ hr

/-- For an extreme point of the fixed-boundary fibre, the reduced graph
of single triangles and tight rhombi has no cycles. -/
theorem smallTilePorts_isAcyclic_of_extreme {b : HiveBoundary n ℝ} (h : Fibre b)
    (hExt : h.val.val ∈ (fibreLabels b).extremePoints ℝ) (hSmall : SmallTiles h.val.val) :
    (smallTilePorts hSmall).graph.IsAcyclic := by
  by_contra hCycle
  obtain ⟨δ, hBoundary, hPort, e₀, hne⟩ :=
    (smallTilePorts hSmall).exists_sideFlow_of_not_isAcyclic hCycle (one_ne_zero : (1 : ℝ) ≠ 0)
  have hB (e : GridEdge n) (he : e.dualRhombus = none) : completeFlow δ e = 0 := by
    have hKeep : e.Retained h.val.val := by simp [GridEdge.Retained, he]
    let s : RetainedEdge h.val.val := ⟨e, hKeep⟩
    exact (completeFlow_retained δ s).trans (hBoundary s ((downTilePort_eq_none_iff s).mpr he))
  let φ := completeFlow δ
  exact (GridEdge.coordinateIncrements φ).not_hasNonzeroEdge_of_extreme h hExt
    (GridEdge.coordinateIncrements_closed φ (completeFlow_sum hSmall δ hPort))
    (GridEdge.coordinateIncrements_boundaryZero φ hB)
    (fun r hr ↦ GridEdge.coordinateIncrements_opposite φ r fun d _ ↦
      completeFlow_opposite hSmall δ hPort hr d)
    (GridEdge.coordinateIncrements_hasNonzeroEdge φ e₀.val
      fun hZero ↦ hne ((completeFlow_retained δ e₀).symm.trans hZero))

end QtSelection.LR.Hive.Saturation
