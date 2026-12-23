import QtSelection.LR.Hive.Measure.Planar.GridSampleFlux

/-!
# Lattice realization of planar submeasures

The samples of a dominated balanced presentation recover its density at
every real query. Along an integral supporting line, the density is
constant from each lattice coordinate up to the next one.
-/

namespace QtSelection.LR.Hive.Measure.PlanarPresentation

open Saturation

variable {n : ℕ} {V E : Type*} [Fintype V] [Fintype E]

private noncomputable def floorChartPoint (x : ℝ × ℝ) : ℝ × ℝ :=
  integerPoint (⌊x.1⌋₊, ⌊x.2⌋₊)

private theorem prefixAxis_floorChartPoint (d : EdgeOrientation) (x : ℝ × ℝ) :
    prefixAxis d (floorChartPoint x) = (⌊prefixAxis d x⌋₊ : ℝ) := by cases d <;> rfl

private theorem lineCoordinate_floorChartPoint {d : EdgeOrientation} {x : ℝ × ℝ}
    (hx : InTriangle (n : ℝ) x) (hLine : ∃ z : ℤ, (z : ℝ) = lineCoordinate d x) :
    lineCoordinate d (floorChartPoint x) = lineCoordinate d x := by
  obtain ⟨z, hz⟩ := hLine
  cases d with
  | vertical =>
    change (z : ℝ) = x.1 at hz
    have hZ : 0 ≤ z := by exact_mod_cast (hz.symm ▸ hx.1)
    have hCast : (z.toNat : ℝ) = x.1 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hZ, hz]
    change (⌊x.1⌋₊ : ℝ) = x.1
    rw [← hCast, Nat.floor_natCast]
  | horizontal =>
    change (z : ℝ) = x.2 at hz
    have hx₂ : 0 ≤ x.2 := hx.1.trans hx.2.1
    have hZ : 0 ≤ z := by exact_mod_cast (hz.symm ▸ hx₂)
    have hCast : (z.toNat : ℝ) = x.2 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hZ, hz]
    change (⌊x.2⌋₊ : ℝ) = x.2
    rw [← hCast, Nat.floor_natCast]
  | diagonal =>
    change (z : ℝ) = x.2 - x.1 at hz
    have hZ : 0 ≤ z := by exact_mod_cast (hz.symm ▸ sub_nonneg.mpr hx.2.1)
    have hCast : (z.toNat : ℝ) = x.2 - x.1 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hZ, hz]
    have h₂ : x.2 = x.1 + (z.toNat : ℝ) := by linarith only [hCast]
    change (⌊x.2⌋₊ : ℝ) - ⌊x.1⌋₊ = x.2 - x.1
    rw [h₂, Nat.floor_add_natCast hx.1, Nat.cast_add]
    ring

private theorem densityAt_floorChartPoint (P : PlanarPresentation n V E) (d : EdgeOrientation)
    {x : ℝ × ℝ} (hx : InTriangle (n : ℝ) x) (hLine : ∃ z : ℤ, (z : ℝ) = lineCoordinate d x)
    (hZero : ∀ v, ¬ IsLatticePoint (P.point v) → P.flux d v - P.ray d v = 0) :
    P.densityAt d x = P.densityAt d (floorChartPoint x) := by
  classical
  have hNonneg : 0 ≤ prefixAxis d x := by
    cases d
    · exact hx.1.trans hx.2.1
    · exact hx.1
    · exact hx.1
  apply P.densityAt_eq_of_prefixGate_iff d
  intro v hv
  have hNode : IsLatticePoint (P.point v) := by_contra fun h ↦ hv (hZero v h)
  obtain ⟨q, hq⟩ := hNode
  have hAxis : ∃ a : ℕ, prefixAxis d (integerPoint q) = (a : ℝ) := by
    cases d
    · exact ⟨q.2, rfl⟩
    · exact ⟨q.1, rfl⟩
    · exact ⟨q.1, rfl⟩
  obtain ⟨a, ha⟩ := hAxis
  unfold PrefixGate
  rw [lineCoordinate_floorChartPoint hx hLine, prefixAxis_floorChartPoint, hq, ha,
    Nat.cast_le, Nat.le_floor_iff hNonneg]

private theorem sample_densityAt_eq_latticePresentation (P : PlanarPresentation n V E)
    (D : PositiveLatticeMeasure n) (hD : D.val = P.sample) (d : EdgeOrientation) (j i : ℕ) :
    P.densityAt d (integerPoint (j, i)) = (latticePresentation D).densityAt d (integerPoint (j, i)) := by
  have hNative := latticePresentation_densityAt D d j i
  rw [hD] at hNative
  have hP := P.sample_edgeArray d j i
  cases d <;> exact hP.symm.trans hNative.symm

/-- An arbitrary dominated balanced presentation admits one native lattice
measure with exactly the same bounded densities and exit-ray densities. Its
coordinates are the integer samples and are bounded by the base measure. -/
theorem existsUnique_latticeRealization_of_dominated (P : PlanarPresentation n V E)
    {m : PositiveLatticeMeasure n} (h : P.DominatedBy m) (hBal : P.Balanced) :
    ∃! D : PositiveLatticeMeasure n, D.val = P.sample ∧
      (∀ a : DensityIndex n, D.val.atIndex a ≤ m.val.atIndex a) ∧
      (∀ d x, P.densityAt d x = (latticePresentation D).densityAt d x) ∧
      ∀ d x, P.exitAt d x = (latticePresentation D).exitAt d x := by
  classical
  obtain ⟨D, hD, hLe⟩ := P.positiveLatticeMeasure_sample_of_dominated h hBal
  refine ⟨D, ⟨hD, hLe, ?_, ?_⟩, fun D' hD' ↦ Subtype.ext (hD'.1.trans hD.symm)⟩
  · intro d x
    let Q := latticePresentation D
    by_cases hx : InTriangle (n : ℝ) x
    · by_cases hLine : ∃ z : ℤ, (z : ℝ) = lineCoordinate d x
      · have hP := P.densityAt_floorChartPoint d hx hLine fun v hv ↦ by
          rw [h.flux_eq_zero_of_not_latticePoint hBal hv d, h.ray_eq_zero_of_not_latticePoint hv d, sub_zero]
        have hQ := Q.densityAt_floorChartPoint d hx hLine fun v hv ↦ by
          exact (hv ⟨(v.val.1.val, v.val.2.val), rfl⟩).elim
        rw [hP, hQ]
        apply P.sample_densityAt_eq_latticePresentation D hD
      · have hP : P.densityAt d x = 0 := by
          refine le_antisymm (le_of_not_gt ?_) (P.densityAt_nonnegative d x)
          intro hp
          exact hLine (latticePresentation_integral_line_of_pos_density m (hp.trans_le (h.1 d x)))
        have hQ : Q.densityAt d x = 0 := by
          refine le_antisymm (le_of_not_gt ?_) (Q.densityAt_nonnegative d x)
          intro hp
          exact hLine (latticePresentation_integral_line_of_pos_density D hp)
        exact hP.trans hQ.symm
    · rw [P.densityAt_eq_zero_of_not_inside hx, Q.densityAt_eq_zero_of_not_inside hx]
  · intro d x
    rw [latticePresentation_hasExits D]
    by_cases hx : ∃ k : Fin (n + 1), (k.val : ℝ) = x
    · obtain ⟨k, rfl⟩ := hx
      rw [extendExit_natCast _ (Nat.le_of_lt_succ k.isLt), hD, P.sample_exitArray]
    · have hZero (a : ℕ → ℝ) : extendExit n a x = 0 := by
        unfold extendExit
        exact Finset.sum_eq_zero (fun k _ ↦ ite_eq_right (fun hk ↦ hx ⟨k, hk⟩))
      have hMZero : (latticePresentation m).exitAt d x = 0 := by
        rw [latticePresentation_hasExits m]
        exact hZero _
      exact (le_antisymm ((h.2 d x).trans_eq hMZero) (P.exitAt_nonnegative d x)).trans (hZero _).symm

/-- Distinct positive supporting lines of a dominated balanced measure can
cross in the triangle only at a lattice point. In particular a bounded
lattice edge cannot acquire a positive branch point in its interior. -/
theorem DominatedBy.isLatticePoint_of_positiveLines {P : PlanarPresentation n V E}
    {m : PositiveLatticeMeasure n} (h : P.DominatedBy m) (hBal : P.Balanced)
    {x : ℝ × ℝ} (hx : InTriangle (n : ℝ) x) {d e : EdgeOrientation} (hne : d ≠ e)
    (hd : P.HasPositiveLine x d) (he : P.HasPositiveLine x e) : IsLatticePoint x := by
  obtain ⟨D, ⟨_, _, hDensity, hExit⟩, _⟩ := P.existsUnique_latticeRealization_of_dominated h hBal
  have hExits : P.HasExits D.val := fun direction coordinate ↦
    (hExit direction coordinate).trans (latticePresentation_hasExits D direction coordinate)
  exact P.exists_gridPoint_of_positiveLines (latticePresentation D)
    (fun p ↦ (p.val.1.val, p.val.2.val)) (fun _ ↦ rfl) hDensity hExits hx hne hd he

end QtSelection.LR.Hive.Measure.PlanarPresentation
