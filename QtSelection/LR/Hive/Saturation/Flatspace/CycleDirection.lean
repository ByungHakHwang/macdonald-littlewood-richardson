import QtSelection.LR.Hive.Saturation.FixedFace
import QtSelection.LR.Hive.Saturation.Flatspace.Potential

/-!
# A discrete obstruction at an extreme hive

A nonzero closed edge assignment with zero boundary increments cannot
preserve the equalities on all tight rhombi of an extreme hive. This is the
linear obstruction used in Buch's winding-number argument. Integrating the
edge increments directly gives the same boundary-fixed perturbation.
-/

namespace QtSelection.LR.Hive.Saturation

open Cone

variable {n : ℕ}

/-- At an extreme hive, the normalization, boundary, and tight rhombi leave
no nonzero two-sided direction. -/
theorem fixedDirectionSpace_eq_bot_of_extreme {b : HiveBoundary n ℝ} (h : Fibre b)
    (hExt : h.val.val ∈ (fibreLabels b).extremePoints ℝ) :
    fixedDirectionSpace (tightRhombi h.val.val) = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  obtain ⟨hO, hB, hRh⟩ := (mem_fixedDirectionSpace_iff _ _).mp hv
  have hFeasible : h.val.val ∈ halfspaceCone rhombusSlack :=
    (rhombusConcave_iff_nonneg_rhombusSlack _).mp h.val.rhombusConcave
  have hv' : v ∈ activeKernel rhombusSlack h.val.val := fun r hr ↦
    hRh r ((mem_tightRhombi _ _).mpr hr)
  change v ∈ (activeKernel rhombusSlack h.val.val : Set _) at hv'
  rw [← twoSidedDirections_halfspaceCone rhombusSlack hFeasible] at hv'
  obtain ⟨ε, hε, hp, hm⟩ := hv'
  have hpF : h.val.val + ε • v ∈ fibreLabels b := by
    refine ⟨by simp [hO], (rhombusConcave_iff_nonneg_rhombusSlack _).mpr hp, ?_⟩
    change boundaryLinearMap n (h.val.val + ε • v) = b
    rw [map_add, map_smul, hB, smul_zero, add_zero]
    exact h.property
  have hmF : h.val.val - ε • v ∈ fibreLabels b := by
    refine ⟨by simp [hO], (rhombusConcave_iff_nonneg_rhombusSlack _).mpr hm, ?_⟩
    change boundaryLinearMap n (h.val.val - ε • v) = b
    rw [map_sub, map_smul, hB, smul_zero, sub_zero]
    exact h.property
  have hEq := (mem_extremePoints_iff_left.mp hExt).2 _ hpF _ hmF
    (mem_openSegment_add_sub (𝕜 := ℝ) _ _)
  have hZero : ε • v = 0 := add_left_cancel (hEq.trans (add_zero _).symm)
  exact (smul_eq_zero.mp hZero).resolve_left (ne_of_gt hε)

namespace GridIncrements

/-- There is no change to the edge increments along the three boundary sides. -/
structure BoundaryZero (e : GridIncrements ℝ) (n : ℕ) : Prop where
  left : ∀ i < n, e.vertical 0 i = 0
  right : ∀ j < n, e.horizontal j n = 0
  diagonal : ∀ i < n, e.diagonal i i = 0

/-- At least one actual grid edge has nonzero increment. -/
def HasNonzeroEdge (e : GridIncrements ℝ) (n : ℕ) : Prop :=
  (∃ j i, j ≤ i ∧ i < n ∧ e.vertical j i ≠ 0) ∨
  (∃ j i, j < i ∧ i ≤ n ∧ e.horizontal j i ≠ 0) ∨
  (∃ j i, j ≤ i ∧ i < n ∧ e.diagonal j i ≠ 0)

/-- The increments agree across a pair of parallel perimeter edges of the
rhombus. Triangle closure then implies equality across the other pair. -/
def OppositeIncrementsEq (e : GridIncrements ℝ) : RhombusIndex n → Prop
  | .inl ⟨⟨j, i⟩, _⟩ => e.horizontal j (i + 1) = e.horizontal j i
  | .inr (.inl ⟨⟨j, i⟩, _⟩) => e.horizontal j i = e.horizontal (j + 1) (i + 1)
  | .inr (.inr ⟨⟨⟨j, i⟩, _⟩, _⟩) => e.vertical j i = e.vertical (j + 1) (i + 1)

theorem boundaryLinearMap_potential_eq_zero (e : GridIncrements ℝ) (he : e.Closed n)
    (hb : e.BoundaryZero n) : boundaryLinearMap n (e.potential n) = 0 := by
  obtain ⟨hl, hr, hd⟩ := e.potential_zero_on_border he hb.left hb.right hb.diagonal
  ext i <;> simp [boundaryLinearMap, Hive.boundaryMap, hl, hr, hd]

theorem potential_mem_fixedDirectionSpace (e : GridIncrements ℝ) (he : e.Closed n)
    (hb : e.BoundaryZero n) (S : Finset (RhombusIndex n))
    (hs : ∀ r ∈ S, e.OppositeIncrementsEq r) :
    e.potential n ∈ fixedDirectionSpace S := by
  refine (mem_fixedDirectionSpace_iff _ _).mpr
    ⟨e.potential_origin, e.boundaryLinearMap_potential_eq_zero he hb, fun r hr ↦ ?_⟩
  have hOpp := hs r hr
  rcases r with (r | (r | r))
  · rw [e.potential_rhombusSlack_diagonal, sub_eq_zero]
    exact hOpp
  · rw [e.potential_rhombusSlack_vertical, sub_eq_zero]
    exact hOpp
  · rw [e.potential_rhombusSlack_horizontal he, sub_eq_zero]
    exact hOpp

/-- No nonzero closed edge assignment can vanish on the boundary and agree
across opposite edges of every tight rhombus of an extreme hive. -/
theorem not_hasNonzeroEdge_of_extreme (e : GridIncrements ℝ) {b : HiveBoundary n ℝ}
    (h : Fibre b) (hExt : h.val.val ∈ (fibreLabels b).extremePoints ℝ)
    (he : e.Closed n) (hb : e.BoundaryZero n)
    (hr : ∀ r, rhombusSlack r h.val.val = 0 → e.OppositeIncrementsEq r) :
    ¬ e.HasNonzeroEdge n := by
  intro hne
  have hp := e.potential_mem_fixedDirectionSpace he hb (tightRhombi h.val.val) (by simpa using hr)
  rw [fixedDirectionSpace_eq_bot_of_extreme h hExt, Submodule.mem_bot] at hp
  exact (e.potential_ne_zero_of_increment_ne_zero he hne) hp

end GridIncrements

end QtSelection.LR.Hive.Saturation
