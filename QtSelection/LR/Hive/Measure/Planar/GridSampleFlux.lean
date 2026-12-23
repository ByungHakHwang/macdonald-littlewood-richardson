import QtSelection.LR.Hive.Measure.Planar.DominatedSupport
import QtSelection.LR.Hive.Measure.Planar.FluxPrefix

/-!
# Native flux from integer samples of a planar presentation

Across one lattice interval, the density change is the sum of the fluxes
at the lattice endpoint. Off-lattice nodes contribute zero, so this
calculation is independent of subdivisions along the interval.
-/

namespace QtSelection.LR.Hive.Measure.PlanarPresentation

open Saturation LatticePresentation

variable {n : ℕ} {V E : Type*} [Fintype V] [Fintype E]

private def previousGridQuery (d : EdgeOrientation) (j i : ℕ) : ℝ × ℝ :=
  match d with
  | .vertical => (j, (i : ℝ) - 1)
  | .horizontal => ((j : ℝ) - 1, i)
  | .diagonal => ((j : ℝ) - 1, (i : ℝ) - 1)

private theorem nat_eq_of_gridInterval {a b : ℕ} (h₁ : (b : ℝ) - 1 < a) (h₂ : (a : ℝ) ≤ b) : a = b := by
  have hLe : a ≤ b := by exact_mod_cast h₂
  by_contra hNe
  have hLt : a + 1 ≤ b := Nat.succ_le_of_lt (lt_of_le_of_ne hLe hNe)
  have hCast : (a : ℝ) + 1 ≤ b := by exact_mod_cast hLt
  linarith only [h₁, hCast]

private theorem on_gridInterval_iff (d : EdgeOrientation) (j i : ℕ) (u : ℕ × ℕ) :
    (lineCoordinate d (integerPoint (j, i)) = lineCoordinate d (integerPoint u) ∧
      prefixAxis d (previousGridQuery d j i) < prefixAxis d (integerPoint u) ∧
      prefixAxis d (integerPoint u) ≤ prefixAxis d (integerPoint (j, i))) ↔
      integerPoint u = integerPoint (j, i) := by
  rcases u with ⟨a, b⟩
  constructor
  · rintro ⟨hLine, hLt, hLe⟩
    cases d with
    | vertical =>
      have hEq : b = i := nat_eq_of_gridInterval hLt hLe
      subst b
      exact Prod.ext hLine.symm rfl
    | horizontal =>
      have hEq : a = j := nat_eq_of_gridInterval hLt hLe
      subst a
      exact Prod.ext rfl hLine.symm
    | diagonal =>
      have hEq : a = j := nat_eq_of_gridInterval hLt hLe
      subst a
      change (i : ℝ) - j = (b : ℝ) - j at hLine
      exact Prod.ext rfl (sub_left_inj.mp hLine.symm)
  · intro h
    rw [h]
    refine ⟨rfl, ?_, le_rfl⟩
    cases d <;> simp [prefixAxis, previousGridQuery, integerPoint]

private theorem densityAt_previousGridQuery (P : PlanarPresentation n V E) (d : EdgeOrientation)
    (j i : ℕ) (hji : j ≤ i) :
    P.densityAt d (previousGridQuery d j i) =
      match d with
      | .vertical => if 0 < i then P.sample.vertical j (i - 1) else 0
      | .horizontal => if 0 < j then P.sample.horizontal (j - 1) i else 0
      | .diagonal => if 0 < j then P.sample.diagonal (j - 1) (i - 1) else 0 := by
  have hPrevVertical (hi : 0 < i) : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub hi, Nat.cast_one]
  have hPrevHorizontal (hj : 0 < j) : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub hj, Nat.cast_one]
  cases d with
  | vertical =>
    by_cases hi : 0 < i
    · have he := P.sample_edgeArray .vertical j (i - 1)
      simp only [edgeArray, integerPoint, hPrevVertical hi] at he
      simpa only [previousGridQuery, ite_eq_left hi] using he.symm
    · simp only [previousGridQuery, Nat.eq_zero_of_not_pos hi, Nat.cast_zero, zero_sub,
        ite_eq_right (lt_irrefl (0 : ℕ))]
      exact P.densityAt_eq_zero_of_not_inside (fun h ↦ by
        have hn := h.1.trans h.2.1
        change (0 : ℝ) ≤ -1 at hn
        linarith) _
  | horizontal =>
    by_cases hj : 0 < j
    · have he := P.sample_edgeArray .horizontal (j - 1) i
      simp only [edgeArray, integerPoint, hPrevHorizontal hj] at he
      simpa only [previousGridQuery, ite_eq_left hj] using he.symm
    · simp only [previousGridQuery, Nat.eq_zero_of_not_pos hj, Nat.cast_zero, zero_sub,
        ite_eq_right (lt_irrefl (0 : ℕ))]
      exact P.densityAt_eq_zero_of_not_inside (fun h ↦ by
        have hn := h.1
        change (0 : ℝ) ≤ -1 at hn
        linarith) _
  | diagonal =>
    by_cases hj : 0 < j
    · have he := P.sample_edgeArray .diagonal (j - 1) (i - 1)
      simp only [edgeArray, integerPoint, hPrevHorizontal hj, hPrevVertical (hj.trans_le hji)] at he
      simpa only [previousGridQuery, ite_eq_left hj] using he.symm
    · simp only [previousGridQuery, Nat.eq_zero_of_not_pos hj, Nat.cast_zero, zero_sub,
        ite_eq_right (lt_irrefl (0 : ℕ))]
      exact P.densityAt_eq_zero_of_not_inside (fun h ↦ by
        have hn := h.1
        change (0 : ℝ) ≤ -1 at hn
        linarith) _

private theorem sample_ray_eq_sum_at_gridPoint (P : PlanarPresentation n V E)
    (d : EdgeOrientation) (j i : ℕ) :
    (match d with
      | .vertical => if i = n then P.sample.rightExit j else 0
      | .horizontal => if j = i then P.sample.diagonalExit i else 0
      | .diagonal => if j = 0 then P.sample.leftExit i else 0) =
      (open Classical in ∑ v, if P.point v = integerPoint (j, i) then P.ray d v else 0) := by
  classical
  let valid : Prop := match d with
    | .vertical => i = n
    | .horizontal => j = i
    | .diagonal => j = 0
  let k : ℕ := match d with
    | .vertical => j
    | .horizontal | .diagonal => i
  have hLhs : (match d with
      | .vertical => if i = n then P.sample.rightExit j else 0
      | .horizontal => if j = i then P.sample.diagonalExit i else 0
      | .diagonal => if j = 0 then P.sample.leftExit i else 0) =
        if valid then P.exitAt d k else 0 := by
    cases d <;> simp [valid, k, sample]
  rw [hLhs]
  by_cases hvalid : valid
  · simp only [hvalid, ite_true, exitAt]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hRay : P.ray d v = 0
    · simp [hRay]
    have hAnchor : rayCoordinate d (P.point v) = (k : ℝ) ↔ P.point v = integerPoint (j, i) := by
      rw [Prod.ext_iff]
      cases d
      · simp [rayCoordinate, k, integerPoint, P.right_anchor v hRay, show i = n from hvalid]
      · simp [rayCoordinate, k, integerPoint, P.diagonal_anchor v hRay, show j = i from hvalid]
      · simp [rayCoordinate, k, integerPoint, P.left_anchor v hRay, show j = 0 from hvalid]
    simp only [hAnchor]
  · rw [ite_eq_right hvalid]
    symm
    apply Finset.sum_eq_zero
    intro v _
    split_ifs with hv
    · by_contra hRay
      apply hvalid
      cases d
      · have ha := P.right_anchor v hRay
        rw [hv] at ha
        change (i : ℝ) = n at ha
        change i = n
        exact_mod_cast ha
      · have ha := P.diagonal_anchor v hRay
        rw [hv] at ha
        change (j : ℝ) = i at ha
        change j = i
        exact_mod_cast ha
      · have ha := P.left_anchor v hRay
        rw [hv] at ha
        change (j : ℝ) = 0 at ha
        change j = 0
        exact_mod_cast ha
    · rfl

/-- If every off-lattice node contributes zero flux and zero ray density,
the sampled flux is the grouped planar flux at each lattice vertex. -/
theorem sample_nativeFlux_eq_sum_at_gridPoint (P : PlanarPresentation n V E)
    (hFlux : ∀ v, ¬ IsLatticePoint (P.point v) → ∀ d, P.flux d v = 0)
    (hRay : ∀ v, ¬ IsLatticePoint (P.point v) → ∀ d, P.ray d v = 0)
    (p : Vertex n) (d : EdgeOrientation) :
    nativeFlux P.sample d p = (open Classical in ∑ v,
      if P.point v = LatticePresentation.point p then P.flux d v else 0) := by
  classical
  let j := p.val.1.val
  let i := p.val.2.val
  have hji : j ≤ i := p.property
  let x := previousGridQuery d j i
  let y := integerPoint (j, i)
  have hLine : lineCoordinate d x = lineCoordinate d y := by
    cases d with
    | vertical => rfl
    | horizontal => rfl
    | diagonal => change ((i : ℝ) - 1) - ((j : ℝ) - 1) = (i : ℝ) - j; ring
  have hOrder : prefixAxis d x ≤ prefixAxis d y := by
    cases d <;> simp [x, y, integerPoint, previousGridQuery, prefixAxis]
  have hJump := P.densityAt_sub_eq_signed_fluxInterval d hLine hOrder
  dsimp only at hJump
  have hTerm (v : V) :
      (if lineCoordinate d y = lineCoordinate d (P.point v) ∧
          prefixAxis d x < prefixAxis d (P.point v) ∧ prefixAxis d (P.point v) ≤ prefixAxis d y
        then P.flux d v - P.ray d v else 0) =
        (if P.point v = y then P.flux d v else 0) - (if P.point v = y then P.ray d v else 0) := by
    by_cases hv : IsLatticePoint (P.point v)
    · obtain ⟨u, hu⟩ := hv
      simp only [hu, show x = previousGridQuery d j i from rfl,
        show y = integerPoint (j, i) from rfl, on_gridInterval_iff d j i u]
      split_ifs <;> simp
    · simp [hFlux v hv d, hRay v hv d]
  simp_rw [hTerm, Finset.sum_sub_distrib] at hJump
  have hRayAt := P.sample_ray_eq_sum_at_gridPoint d j i
  have hNow := P.sample_edgeArray d j i
  have hPrev := P.densityAt_previousGridQuery d j i hji
  change P.densityAt d x = _ at hPrev
  change nativeFlux P.sample d p = (∑ v, if P.point v = y then P.flux d v else 0)
  cases d with
  | vertical =>
    dsimp only at hRayAt hPrev
    simp only [reduceCtorEq, ite_false] at hJump
    change P.sample.vertical j i + (if i = n then P.sample.rightExit j else 0) -
      (if 0 < i then P.sample.vertical j (i - 1) else 0) = _
    rw [show P.sample.vertical j i = P.densityAt .vertical y from hNow, hRayAt, ← hPrev]
    linarith only [hJump]
  | horizontal =>
    dsimp only at hRayAt hPrev
    simp only [reduceCtorEq, ite_false] at hJump
    change P.sample.horizontal j i + (if j = i then P.sample.diagonalExit i else 0) -
      (if 0 < j then P.sample.horizontal (j - 1) i else 0) = _
    rw [show P.sample.horizontal j i = P.densityAt .horizontal y from hNow, hRayAt, ← hPrev]
    linarith only [hJump]
  | diagonal =>
    dsimp only at hRayAt hPrev
    simp only [ite_true] at hJump
    change (if 0 < j then P.sample.diagonal (j - 1) (i - 1) else 0) +
      (if j = 0 then P.sample.leftExit i else 0) - P.sample.diagonal j i = _
    rw [show P.sample.diagonal j i = P.densityAt .diagonal y from hNow, hRayAt, ← hPrev]
    linarith only [hJump]

/-- The integer samples of a dominated balanced presentation form a
positive balanced lattice measure. -/
theorem positiveLatticeMeasure_sample_of_dominated (P : PlanarPresentation n V E)
    {m : PositiveLatticeMeasure n} (h : P.DominatedBy m) (hBal : P.Balanced) :
    ∃ D : PositiveLatticeMeasure n, D.val = P.sample ∧
      ∀ a : DensityIndex n, D.val.atIndex a ≤ m.val.atIndex a := by
  classical
  have hFlux (v : V) (hv : ¬ IsLatticePoint (P.point v)) (d : EdgeOrientation) :=
    h.flux_eq_zero_of_not_latticePoint hBal hv d
  have hRay (v : V) (hv : ¬ IsLatticePoint (P.point v)) (d : EdgeOrientation) :=
    h.ray_eq_zero_of_not_latticePoint hv d
  have hSample : P.sample.Balanced n := by
    intro j i hji hin
    let p := Vertex.chart n j i hji hin
    change nativeFlux P.sample .vertical p = nativeFlux P.sample .horizontal p ∧
      nativeFlux P.sample .horizontal p = nativeFlux P.sample .diagonal p
    simp_rw [P.sample_nativeFlux_eq_sum_at_gridPoint hFlux hRay]
    exact ⟨Finset.sum_congr rfl (fun v _ ↦ by rw [(hBal v).1]),
      Finset.sum_congr rfl (fun v _ ↦ by rw [(hBal v).2])⟩
  exact ⟨⟨P.sample, h.sample_supported, hSample, P.sample_atIndex_nonnegative⟩, rfl, h.sample_atIndex_le⟩

end QtSelection.LR.Hive.Measure.PlanarPresentation
