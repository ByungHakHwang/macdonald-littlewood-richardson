import QtSelection.LR.Hive.Measure.Dual.BoundaryWordSwap

/-!
# The unreflected dual word from actual boundary rays

The three sides AB, BC, and CA of the triangle are traversed from A, B, and C,
respectively. An origin ray in the second direction is separated as a
corner tripod. Its dual operation translates the triangle coordinates
by its weight and extends the adjoining strips to the left side.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation BoundaryWord

variable {n : ℕ}

/-- Native exit density at the coordinate `j` of a side, measured from the corner
where the traversal of that side starts. Here the orientation labels the parallel
bounded edges: AB, BC, or CA. -/
def latticeSideExit (D : LatticeDensities ℝ) (n : ℕ) (d : EdgeOrientation) (j : ℕ) : ℝ :=
  match d with
  | .vertical => D.leftExit j
  | .horizontal => D.rightExit j
  | .diagonal => D.diagonalExit (n - j)

/-- Restore the removed corner tripod on each side of a normalized hive. -/
def sideExitWithOrigin (f : Vertex n → ℝ) (origin : ℝ) (d : EdgeOrientation) (j : ℕ) : ℝ :=
  latticeSideExit (LatticeDensities.fromLabels f) n d j +
    if j = (if d = .diagonal then n else 0) then origin else 0

/-- The actual unreflected exit point after restoring the corner tripod.
On AB the ray is extended horizontally to the left boundary. -/
def dualBoundaryPointWithOrigin (f : Vertex n → ℝ) (origin : ℝ)
    (d : EdgeOrientation) (k : Fin n) : ℝ × ℝ :=
  dualBoundaryPoint f d k + (if d = .vertical then (0, origin) else (origin, origin))

/-- The restored ray starts at the end of the dual segment whose length
is the original primal edge density, including the corner tripod. -/
theorem dualBoundaryPointWithOrigin_eq (f : Vertex n → ℝ) (origin : ℝ)
    (d : EdgeOrientation) (k : Fin n) :
    dualBoundaryPointWithOrigin f origin d k =
      dualPoint f (.inl (triangleAtBoundaryEdge d k)) + (origin, origin) +
        (boundaryEdgeDensity f d k + (if d = .vertical then origin else 0)) • dualBoundaryVector d := by
  rw [dualBoundaryPointWithOrigin, dualBoundaryPoint_eq]
  cases d <;> apply Prod.ext <;>
    simp [dualBoundaryVector, smul_eq_mul] <;> ring

/-- The unit rays on CA are indexed from C, the reverse of the raw diagonal
edge order. The other two sides keep their primal index order. -/
def unreflectedDualSideCoordinate (f : Vertex n → ℝ) (origin : ℝ)
    (d : EdgeOrientation) (k : Fin n) : ℝ :=
  match d with
  | .vertical => (dualBoundaryPointWithOrigin f origin .vertical k).2
  | .horizontal => (dualBoundaryPointWithOrigin f origin .horizontal k).1
  | .diagonal => outputPart f 1 + origin - (dualBoundaryPointWithOrigin f origin .diagonal k.rev).1

/-- The density at a dual exit site counts every unit ray landing there. -/
noncomputable def unreflectedDualRayMultiplicity (f : Vertex n → ℝ) (origin : ℝ)
    (d : EdgeOrientation) (site : ℕ) : ℕ :=
  open Classical in
  (List.ofFn (unreflectedDualSideCoordinate f origin d)).count (site : ℝ)

private theorem sum_forward_exits (part : ℕ → ℝ) (width : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
      if j = 0 then width - part 1 else part j - part (j + 1)) = width - part (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k + 1), ih, ite_eq_right (Nat.succ_ne_zero k)]
    ring

private theorem sum_reversed_output_exits (f : Vertex n → ℝ) (k : ℕ) (hk : k < n) :
    (∑ j ∈ Finset.range (k + 1), diagonalRay f (n - j)) = outputPart f (n - k) := by
  induction k with
  | zero =>
    rw [Finset.sum_range_one, Nat.sub_zero, diagonalRay, ite_eq_right (Nat.ne_of_gt hk)]
    have hNext : outputPart f (n + 1) = 0 := by simp [outputPart]
    rw [hNext, sub_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k + 1), ih (Nat.lt_of_succ_lt hk), diagonalRay,
      ite_eq_right (show n - (k + 1) ≠ 0 by omega),
      show n - (k + 1) + 1 = n - k by omega]
    ring

private theorem sum_reversed_output_exits_full (f : Vertex n → ℝ) :
    (∑ j ∈ Finset.range (n + 1), diagonalRay f (n - j)) = outputPart f 1 := by
  rw [Finset.sum_range_succ, Nat.sub_self]
  have hOrigin : diagonalRay f 0 = 0 := by simp [diagonalRay]
  rw [hOrigin, add_zero]
  by_cases hn : n = 0
  · subst n
    simp [outputPart]
  · have h := sum_reversed_output_exits f (n - 1) (by omega)
    simpa only [show n - 1 + 1 = n by omega, show n - (n - 1) = 1 by omega] using h

/-- The geometric landing coordinate on the unreflected side is exactly
the total of the primal exit densities before the unit side edge. -/
theorem unreflectedDualSideCoordinate_eq_exitPrefix (f : Vertex n → ℝ) (origin : ℝ)
    (d : EdgeOrientation) (k : Fin n) :
    unreflectedDualSideCoordinate f origin d k =
      ∑ j ∈ Finset.range (k.val + 1), sideExitWithOrigin f origin d j := by
  have hlt := k.isLt
  have hZero : 0 < k.val + 1 := by omega
  have hNotLast : ¬ n < k.val + 1 := by omega
  cases d with
  | vertical =>
    simp only [sideExitWithOrigin, reduceCtorEq, ite_false, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_range, hZero, ite_true, latticeSideExit, LatticeDensities.fromLabels]
    rw [show (∑ j ∈ Finset.range (k.val + 1), leftRay f j) =
      outputPart f 1 - leftPart f (k.val + 1) from sum_forward_exits (leftPart f) _ _]
    rfl
  | horizontal =>
    simp only [sideExitWithOrigin, reduceCtorEq, ite_false, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_range, hZero, ite_true, latticeSideExit, LatticeDensities.fromLabels]
    rw [show (∑ j ∈ Finset.range (k.val + 1), rightRay f j) =
      outputPart f 1 - rightPart f (k.val + 1) from sum_forward_exits (rightPart f) _ _]
    rfl
  | diagonal =>
    simp only [sideExitWithOrigin, ite_true, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_range, hNotLast, ite_false, add_zero, latticeSideExit, LatticeDensities.fromLabels,
      sum_reversed_output_exits f k.val hlt]
    simp only [unreflectedDualSideCoordinate, dualBoundaryPointWithOrigin, reduceCtorEq, ite_false,
      dualBoundaryPoint, Prod.fst_add, Fin.val_rev]
    rw [show n - (k.val + 1) + 1 = n - k.val by omega]
    ring

/-- The entire side has its geometric width as total exit density. -/
theorem sum_sideExitWithOrigin (f : Vertex n → ℝ) (origin : ℝ) (d : EdgeOrientation) :
    (∑ j ∈ Finset.range (n + 1), sideExitWithOrigin f origin d j) = outputPart f 1 + origin := by
  have hZero : 0 < n + 1 := by omega
  have hAll : n < n + 1 := by omega
  have hL : leftPart f (n + 1) = 0 := by simp [leftPart]
  have hR : rightPart f (n + 1) = 0 := by simp [rightPart]
  cases d with
  | vertical =>
    simp only [sideExitWithOrigin, reduceCtorEq, ite_false, latticeSideExit, LatticeDensities.fromLabels,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, hZero, ite_true]
    rw [show (∑ j ∈ Finset.range (n + 1), leftRay f j) =
      outputPart f 1 - leftPart f (n + 1) from sum_forward_exits (leftPart f) _ _, hL, sub_zero]
  | horizontal =>
    simp only [sideExitWithOrigin, reduceCtorEq, ite_false, latticeSideExit, LatticeDensities.fromLabels,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, hZero, ite_true]
    rw [show (∑ j ∈ Finset.range (n + 1), rightRay f j) =
      outputPart f 1 - rightPart f (n + 1) from sum_forward_exits (rightPart f) _ _, hR, sub_zero]
  | diagonal =>
    simp only [sideExitWithOrigin, ite_true, latticeSideExit, LatticeDensities.fromLabels,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, hAll,
      sum_reversed_output_exits_full f]

/-- The actual unreflected dual boundary word is obtained by exchanging
letters on each side with nonnegative integral exit densities. -/
theorem unreflectedDual_exitWord_of_integral_side (f : Vertex n → ℝ) (origin : ℝ)
    (d : EdgeOrientation) (density : ℕ → ℕ)
    (hDensity : ∀ j ≤ n, (density j : ℝ) = sideExitWithOrigin f origin d j) :
    let weight := ∑ j ∈ Finset.range (n + 1), density j
    (weight : ℝ) = outputPart f 1 + origin ∧
    exitWord weight (unreflectedDualRayMultiplicity f origin d) =
      (exitWord n density).map Step.swap := by
  classical
  have hSum (k : ℕ) (hk : k ≤ n) :
      ((∑ j ∈ Finset.range (k + 1), density j : ℕ) : ℝ) =
        ∑ j ∈ Finset.range (k + 1), sideExitWithOrigin f origin d j := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun j hj ↦ hDensity j
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk))
  have hSite (k : Fin n) :
      unreflectedDualSideCoordinate f origin d k = (dualRaySite density k : ℝ) :=
    (unreflectedDualSideCoordinate_eq_exitPrefix f origin d k).trans (hSum k.val k.isLt.le).symm
  have hRay : unreflectedDualRayMultiplicity f origin d = dualExitDensity n density := by
    funext site
    unfold unreflectedDualRayMultiplicity dualExitDensity
    have hList : List.ofFn (unreflectedDualSideCoordinate f origin d) =
        (List.ofFn (dualRaySite (size := n) density)).map (fun k : ℕ ↦ (k : ℝ)) := by
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext hSite)
    rw [hList, List.count_map_of_injective _ _ Nat.cast_injective]
  exact ⟨(hSum n le_rfl).trans (sum_sideExitWithOrigin f origin d),
    hRay.symm ▸ unreflectedDual_exitWord n density⟩

end QtSelection.LR.Hive.Measure.Inflation
