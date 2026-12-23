import QtSelection.LR.Hive.Measure.Planar.BranchFluxSupport

/-!
# Lattice realization of planar measures with lattice branches

Only nonzero bounded flux matters for changing the density along a line.
The sampling therefore keeps the complete planar measure even if a
presentation subdivides a straight segment at points outside the lattice.
-/

namespace QtSelection.LR.Hive.Measure.PlanarPresentation

open Saturation LatticePresentation

variable {n : ℕ} {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] in
private theorem sampled_edge_allowed_of_pos (P : PlanarPresentation n V E)
    (d : EdgeOrientation) (j i : ℕ) (hPos : 0 < P.densityAt d (integerPoint (j, i))) :
    valid n d j i := by
  obtain ⟨e, hd, hx⟩ := P.exists_segment_of_densityAt_pos hPos
  have hAligned := P.aligned e
  rw [hd] at hAligned
  have hp := P.inside (P.source e)
  have hq := P.inside (P.target e)
  have hInside := hAligned.inTriangle_onSegment hp hq hx
  have hLower : (j : ℝ) ≤ i := hInside.2.1
  have hUpper : (i : ℝ) ≤ n := hInside.2.2
  have hji : j ≤ i := by exact_mod_cast hLower
  have hin : i ≤ n := by exact_mod_cast hUpper
  cases d with
  | vertical =>
    have hLt : (i : ℝ) < n := hx.2.2.trans_le hq.2.2
    exact ⟨hji, by exact_mod_cast hLt⟩
  | horizontal =>
    have hEq : (i : ℝ) = (P.point (P.target e)).2 := hx.1.trans hAligned.1
    have hLt : (j : ℝ) < i := hx.2.2.trans_le (hq.2.1.trans_eq hEq.symm)
    exact ⟨by exact_mod_cast hLt, hin⟩
  | diagonal =>
    have hEq : (i : ℝ) - j = (P.point (P.source e)).2 - (P.point (P.source e)).1 := hx.1
    have hAxis : (j : ℝ) < (P.point (P.source e)).1 := hx.2.2
    have hLt : (i : ℝ) < (P.point (P.source e)).2 := by linarith only [hEq, hAxis]
    exact ⟨hji, by exact_mod_cast hLt.trans_le hp.2.2⟩

private theorem rayCoordinate_le_triangle (d : EdgeOrientation) {p : ℝ × ℝ}
    (hp : InTriangle (n : ℝ) p) : rayCoordinate d p ≤ n := by
  cases d
  · exact hp.2.1.trans hp.2.2
  · exact hp.2.1.trans hp.2.2
  · exact hp.2.2

private theorem exitAt_eq_zero_of_matching_rays_zero (P : PlanarPresentation n V E)
    (d : EdgeOrientation) (x : ℝ) (h : ∀ v, rayCoordinate d (P.point v) = x → P.ray d v = 0) :
    P.exitAt d x = 0 := by
  classical
  unfold exitAt
  exact Finset.sum_eq_zero fun v _ ↦ by split_ifs with hv <;> first | exact h v hv | rfl

private theorem sample_supported_of_triangle (P : PlanarPresentation n V E) :
    P.sample.Supported n := by
  have hNone (d : EdgeOrientation) (j i : ℕ) (hInvalid : ¬ valid n d j i) :
      edgeArray P.sample d j i = 0 := by
    rw [P.sample_edgeArray]
    exact le_antisymm (le_of_not_gt
      (fun hp ↦ hInvalid (P.sampled_edge_allowed_of_pos d j i hp)))
      (P.densityAt_nonnegative d (integerPoint (j, i)))
  have hExit (d : EdgeOrientation) (k : ℕ) (hk : n < k) : exitArray P.sample d k = 0 := by
    rw [P.sample_exitArray]
    apply P.exitAt_eq_zero_of_matching_rays_zero d k
    intro v hv
    have hn := rayCoordinate_le_triangle d (P.inside v)
    rw [hv] at hn
    exact (hk.not_ge (by exact_mod_cast hn)).elim
  have hOrigin : exitArray P.sample .horizontal 0 = 0 := by
    rw [P.sample_exitArray]
    exact P.exitAt_eq_zero_of_matching_rays_zero .horizontal _ fun v hv ↦
      P.diagonal_origin v (by simpa only [rayCoordinate, Nat.cast_zero] using hv)
  exact ⟨hNone .vertical, hNone .horizontal, hNone .diagonal,
    hExit .diagonal, hExit .vertical, hExit .horizontal, hOrigin⟩

private theorem sample_balanced_of_lattice_flux (P : PlanarPresentation n V E)
    (hBal : P.Balanced)
    (hFlux : ∀ v, ¬ IsLatticePoint (P.point v) → ∀ d, P.flux d v = 0)
    (hRay : ∀ v, ¬ IsLatticePoint (P.point v) → ∀ d, P.ray d v = 0) :
    P.sample.Balanced n := by
  classical
  intro j i hji hin
  let p := Vertex.chart n j i hji hin
  change nativeFlux P.sample .vertical p = nativeFlux P.sample .horizontal p ∧
    nativeFlux P.sample .horizontal p = nativeFlux P.sample .diagonal p
  simp_rw [P.sample_nativeFlux_eq_sum_at_gridPoint hFlux hRay]
  exact ⟨Finset.sum_congr rfl (fun v _ ↦ by rw [(hBal v).1]),
    Finset.sum_congr rfl (fun v _ ↦ by rw [(hBal v).2])⟩

private theorem sample_hasExits_of_lattice_rays (P : PlanarPresentation n V E)
    (hRay : ∀ v, ¬ IsLatticePoint (P.point v) → ∀ d, P.ray d v = 0) :
    P.HasExits P.sample := by
  classical
  intro d x
  by_cases hx : ∃ k : Fin (n + 1), (k.val : ℝ) = x
  · obtain ⟨k, rfl⟩ := hx
    rw [extendExit_natCast _ (Nat.le_of_lt_succ k.isLt), P.sample_exitArray]
  · have hOut : extendExit n (exitArray P.sample d) x = 0 := by
      unfold extendExit
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun hk ↦ hx ⟨k, hk⟩)
    rw [hOut]
    apply P.exitAt_eq_zero_of_matching_rays_zero d x
    intro v hv
    by_contra hr
    have hGrid : IsLatticePoint (P.point v) := by_contra (fun hg ↦ hr (hRay v hg d))
    obtain ⟨⟨j, i⟩, hPoint⟩ := hGrid
    have hRaw : ∃ k : ℕ, (k : ℝ) = rayCoordinate d (P.point v) := by
      rw [hPoint]
      cases d
      · exact ⟨j, rfl⟩
      · exact ⟨j, rfl⟩
      · exact ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := hRaw
    have hBound := rayCoordinate_le_triangle d (P.inside v)
    rw [← hk] at hBound
    have hNat : k ≤ n := by exact_mod_cast hBound
    exact hx ⟨⟨k, Nat.lt_succ_of_le hNat⟩, hk.trans hv⟩

private theorem integerPoint_pointOnLine (d : EdgeOrientation) (c a : ℕ) :
    integerPoint (pointOnLine d c a) = pointOnLine d (c : ℝ) (a : ℝ) := by
  cases d <;> simp [integerPoint, pointOnLine]

private theorem densityAt_eq_grid_sample_on_line (P : PlanarPresentation n V E)
    (d : EdgeOrientation) {x : ℝ × ℝ} (hx : InTriangle (n : ℝ) x)
    {c : ℕ} (hc : (c : ℝ) = lineCoordinate d x)
    (hZero : ∀ v, ¬ IsLatticePoint (P.point v) → P.flux d v - P.ray d v = 0) :
    P.densityAt d x =
      P.densityAt d (integerPoint (pointOnLine d c ⌊prefixAxis d x⌋₊)) := by
  apply P.densityAt_eq_of_prefixGate_iff
  intro v hv
  have hGrid : IsLatticePoint (P.point v) := by_contra fun hg ↦ hv (hZero v hg)
  obtain ⟨q, hq⟩ := hGrid
  have hAxis : ∃ a : ℕ, (a : ℝ) = prefixAxis d (integerPoint q) := by
    cases d
    · exact ⟨q.2, rfl⟩
    · exact ⟨q.1, rfl⟩
    · exact ⟨q.1, rfl⟩
  obtain ⟨a, ha⟩ := hAxis
  unfold PrefixGate
  rw [integerPoint_pointOnLine, lineCoordinate_pointOnLine, prefixAxis_pointOnLine,
    hc, hq, ← ha, Nat.cast_le, Nat.le_floor_iff (prefixAxis_bounds_of_inside d hx).1]

private theorem densityAt_eq_zero_on_nonlattice_line (P : PlanarPresentation n V E)
    (d : EdgeOrientation) {x : ℝ × ℝ} (hx : ¬ ∃ c : ℕ, (c : ℝ) = lineCoordinate d x)
    (hZero : ∀ v, ¬ IsLatticePoint (P.point v) → P.flux d v - P.ray d v = 0) :
    P.densityAt d x = 0 := by
  classical
  have hp : P.fluxPrefix d x = 0 := by
    unfold fluxPrefix
    apply Finset.sum_eq_zero
    intro v hv
    apply hZero v
    intro hGrid
    obtain ⟨c, hc⟩ := nat_lineCoordinate_of_latticePoint d (P.inside v) hGrid
    exact hx ⟨c, hc.trans (Finset.mem_filter.mp hv).2.1.symm⟩
  rw [P.densityAt_eq_signed_fluxPrefix, hp]
  split_ifs <;> simp

/-- A finite balanced planar presentation whose branches lie on the
lattice has exactly one lattice realization. The complete densities at
real query points agree, including those outside the triangle and on the
outgoing rays. Zero-flux subdivisions at arbitrary points are allowed. -/
theorem existsUnique_latticeRealization_of_latticeBranches (P : PlanarPresentation n V E)
    (hBranch : P.HasLatticeBranches) (hBal : P.Balanced) :
    ∃! D : PositiveLatticeMeasure n, D.val = P.sample ∧
      (∀ d x, P.densityAt d x = (latticePresentation D).densityAt d x) ∧
      ∀ d x, P.exitAt d x = (latticePresentation D).exitAt d x := by
  have hFlux (v : V) (hv : ¬ IsLatticePoint (P.point v)) (d : EdgeOrientation) :=
    hBranch.flux_eq_zero_off_lattice hBal hv d
  have hRay (v : V) (hv : ¬ IsLatticePoint (P.point v)) (d : EdgeOrientation) :=
    P.ray_eq_zero_off_lattice_of_flux hFlux hv d
  let D : PositiveLatticeMeasure n := ⟨P.sample, P.sample_supported_of_triangle,
    P.sample_balanced_of_lattice_flux hBal hFlux hRay, P.sample_atIndex_nonnegative⟩
  let Q := latticePresentation D
  refine ⟨D, ⟨rfl, ?_, ?_⟩, fun D' hD' ↦ Subtype.ext hD'.1⟩
  · intro d x
    have hPzero v (hv : ¬ IsLatticePoint (P.point v)) : P.flux d v - P.ray d v = 0 := by
      rw [hFlux v hv d, hRay v hv d, sub_zero]
    have hQzero v (hv : ¬ IsLatticePoint (Q.point v)) : Q.flux d v - Q.ray d v = 0 :=
      (hv ⟨(v.val.1.val, v.val.2.val), rfl⟩).elim
    by_cases hx : InTriangle (n : ℝ) x
    · by_cases hLine : ∃ c : ℕ, (c : ℝ) = lineCoordinate d x
      · obtain ⟨c, hc⟩ := hLine
        rw [P.densityAt_eq_grid_sample_on_line d hx hc hPzero,
          Q.densityAt_eq_grid_sample_on_line d hx hc hQzero]
        let p := pointOnLine d c ⌊prefixAxis d x⌋₊
        have hP := P.sample_edgeArray d p.1 p.2
        have hQ := latticePresentation_densityAt D d p.1 p.2
        change P.densityAt d (integerPoint (p.1, p.2)) = Q.densityAt d (integerPoint (p.1, p.2))
        cases d <;> exact hP.symm.trans hQ.symm
      · exact (P.densityAt_eq_zero_on_nonlattice_line d hLine hPzero).trans
          (Q.densityAt_eq_zero_on_nonlattice_line d hLine hQzero).symm
    · rw [P.densityAt_eq_zero_of_not_inside hx d, Q.densityAt_eq_zero_of_not_inside hx d]
  · intro d x
    exact (P.sample_hasExits_of_lattice_rays hRay d x).trans
      ((latticePresentation_hasExits D d x).symm)

/-- Under the standard origin-ray convention, the unique positive hive
of such a planar measure recovers all of its bounded and exit densities. -/
theorem existsUnique_positiveHive_realization_of_latticeBranches (P : PlanarPresentation n V E)
    (hBranch : P.HasLatticeBranches) (hBal : P.Balanced) :
    ∃! f : Cone.positiveHiveLabels n,
      let D := positiveLabelsEquivLatticeMeasures n f
      D.val = P.sample ∧
      (∀ d x, P.densityAt d x = (latticePresentation D).densityAt d x) ∧
      ∀ d x, P.exitAt d x = (latticePresentation D).exitAt d x := by
  obtain ⟨D, hD, hUnique⟩ := P.existsUnique_latticeRealization_of_latticeBranches hBranch hBal
  let e := positiveLabelsEquivLatticeMeasures n
  let f := e.symm D
  have hEq : e f = D := e.apply_symm_apply D
  refine ⟨f, ?_, ?_⟩
  · dsimp only
    rw [show positiveLabelsEquivLatticeMeasures n f = D from hEq]
    exact hD
  · intro g hg
    apply e.injective
    rw [hEq]
    exact hUnique (e g) hg

end QtSelection.LR.Hive.Measure.PlanarPresentation
