import QtSelection.LR.Hive.Measure.Planar.Presentation

/-!
# Integral refinement of real planar configurations

All line coincidences and orders are preserved under a single common
refinement. Integral anchor points are sent to their exact dilates.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation

/-- Read a point with nonnegative integral coordinates in the real chart. -/
noncomputable def natPoint (p : ℕ × ℕ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

@[simp] theorem natPoint_fst (j i : ℕ) : (natPoint (j, i)).1 = (j : ℝ) := rfl
@[simp] theorem natPoint_snd (j i : ℕ) : (natPoint (j, i)).2 = (i : ℝ) := rfl

/-- The finite incidence and anchor data recorded by a common lattice refinement. -/
structure DilationRefinement {ι : Type*} (n : ℕ) (points : ι → ℝ × ℝ) where
  scale : ℕ
  scale_pos : 0 < scale
  lattice : ι → ℕ × ℕ
  inside (v : ι) : InTriangle ((scale * n : ℕ) : ℝ) (natPoint (lattice v))
  coord_lt (d : EdgeOrientation) (v w : ι) :
    lineCoordinate d (natPoint (lattice v)) < lineCoordinate d (natPoint (lattice w)) ↔
      lineCoordinate d (points v) < lineCoordinate d (points w)
  coord_eq (d : EdgeOrientation) (v w : ι) :
    lineCoordinate d (natPoint (lattice v)) = lineCoordinate d (natPoint (lattice w)) ↔
      lineCoordinate d (points v) = lineCoordinate d (points w)
  exact_dilate (v : ι) (j i : ℕ) : points v = natPoint (j, i) →
    lattice v = (scale * j, scale * i)

namespace DilationRefinement

variable {ι : Type*} {n : ℕ} {points : ι → ℝ × ℝ}

theorem coord_le (T : DilationRefinement n points) (d : EdgeOrientation) (v w : ι) :
    lineCoordinate d (natPoint (T.lattice v)) ≤ lineCoordinate d (natPoint (T.lattice w)) ↔
      lineCoordinate d (points v) ≤ lineCoordinate d (points w) := by
  rw [le_iff_lt_or_eq, T.coord_lt, T.coord_eq, ← le_iff_lt_or_eq]

theorem orientedSegment_iff (T : DilationRefinement n points)
    (d : EdgeOrientation) (p q : ι) :
    OrientedSegment d (natPoint (T.lattice p)) (natPoint (T.lattice q)) ↔
      OrientedSegment d (points p) (points q) := by
  have h := T.coord_eq d p q
  cases d with
  | vertical => exact and_congr h (T.coord_lt .horizontal p q)
  | horizontal => exact and_congr h (T.coord_lt .vertical p q)
  | diagonal => exact and_congr h (T.coord_lt .vertical q p)

theorem onSegment_iff (T : DilationRefinement n points)
    (d : EdgeOrientation) (p q x : ι) :
    OnSegment d (natPoint (T.lattice p)) (natPoint (T.lattice q)) (natPoint (T.lattice x)) ↔
      OnSegment d (points p) (points q) (points x) := by
  have h := T.coord_eq d x p
  cases d with
  | vertical =>
    exact and_congr h (and_congr (T.coord_le .horizontal p x) (T.coord_lt .horizontal x q))
  | horizontal =>
    exact and_congr h (and_congr (T.coord_le .vertical p x) (T.coord_lt .vertical x q))
  | diagonal =>
    exact and_congr h (and_congr (T.coord_le .vertical q x) (T.coord_lt .vertical x p))

/-- A finite set of points in the triangle admits an incidence-preserving
placement on the grid of one common positive integer dilation. -/
theorem exists_of_inside [Fintype ι] (points : ι → ℝ × ℝ)
    (hInside : ∀ v, InTriangle (n : ℝ) (points v)) :
    Nonempty (DilationRefinement n points) := by
  classical
  let complete : ι ⊕ Bool → ℝ × ℝ
    | .inl v => points v
    | .inr false => (0, 0)
    | .inr true => (n, n)
  obtain ⟨q, hFixed, _, hOrders⟩ := exists_rational_placement complete zero_lt_one
  obtain ⟨a, z, ha, hz⟩ := exists_integral_dilation_of_rational_placement q
  have hA : q (.inr false) = (0, 0) := hFixed (.inr false) 0 0 (by simp [complete])
  have hC : q (.inr true) = ((n : ℚ), (n : ℚ)) :=
    hFixed (.inr true) n n (by simp [complete])
  have hLE (d : EdgeOrientation) (v w : ι ⊕ Bool) :
      lineCoordinate d (q v) ≤ lineCoordinate d (q w) ↔
        lineCoordinate d (complete v) ≤ lineCoordinate d (complete w) := by
    rw [le_iff_lt_or_eq, (hOrders d v w).1, (hOrders d v w).2, ← le_iff_lt_or_eq]
  have hQ (v : ι) : InTriangle (n : ℚ) (q (.inl v)) := by
    have h1 := (hLE .vertical (.inr false) (.inl v)).mpr (hInside v).1
    have h2 := (hLE .diagonal (.inr false) (.inl v)).mpr
      (by simpa [lineCoordinate, complete] using (hInside v).2.1)
    have h3 := (hLE .horizontal (.inl v) (.inr true)).mpr (hInside v).2.2
    simpa [InTriangle, lineCoordinate, hA, hC, sub_nonneg] using And.intro h1 (And.intro h2 h3)
  let k (v : ι) : ℕ × ℕ := ((z (.inl v)).1.toNat, (z (.inl v)).2.toNat)
  have hAz : (0 : ℚ) < a := by exact_mod_cast ha
  have hz₁ (v : ι) : ((z (.inl v)).1 : ℚ) = (a : ℚ) * (q (.inl v)).1 := (hz _).1
  have hz₂ (v : ι) : ((z (.inl v)).2 : ℚ) = (a : ℚ) * (q (.inl v)).2 := (hz _).2
  have hNonneg₁ (v : ι) : 0 ≤ (z (.inl v)).1 := by
    have h : (0 : ℚ) ≤ ((z (.inl v)).1 : ℚ) :=
      (hz₁ v).symm ▸ mul_nonneg hAz.le (hQ v).1
    exact_mod_cast h
  have hNonneg₂ (v : ι) : 0 ≤ (z (.inl v)).2 := by
    have h : (0 : ℚ) ≤ ((z (.inl v)).2 : ℚ) :=
      (hz₂ v).symm ▸ mul_nonneg hAz.le ((hQ v).1.trans (hQ v).2.1)
    exact_mod_cast h
  have hk₁ (v : ι) : ((k v).1 : ℚ) = (a : ℚ) * (q (.inl v)).1 := by
    change (((z (.inl v)).1.toNat : ℕ) : ℚ) = _
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (hNonneg₁ v), hz₁]
  have hk₂ (v : ι) : ((k v).2 : ℚ) = (a : ℚ) * (q (.inl v)).2 := by
    change (((z (.inl v)).2.toNat : ℕ) : ℚ) = _
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (hNonneg₂ v), hz₂]
  have scaled₁ (v : ι) : (natPoint (k v)).1 = (a : ℝ) * (q (.inl v)).1 := by
    change ((k v).1 : ℝ) = _
    exact_mod_cast hk₁ v
  have scaled₂ (v : ι) : (natPoint (k v)).2 = (a : ℝ) * (q (.inl v)).2 := by
    change ((k v).2 : ℝ) = _
    exact_mod_cast hk₂ v
  have scaled (d : EdgeOrientation) (v : ι) :
      lineCoordinate d (natPoint (k v)) = (a : ℝ) * (lineCoordinate d (q (.inl v)) : ℚ) := by
    cases d <;> simp [lineCoordinate, scaled₁, scaled₂, mul_sub]
  have hAreal : (0 : ℝ) < a := by exact_mod_cast ha
  refine ⟨⟨a, ha, k, ?_, ?_, ?_, ?_⟩⟩
  · intro v
    have h1 : (0 : ℝ) ≤ (q (.inl v)).1 := by exact_mod_cast (hQ v).1
    have h2 : ((q (.inl v)).1 : ℝ) ≤ (q (.inl v)).2 := by exact_mod_cast (hQ v).2.1
    have h3 : ((q (.inl v)).2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hQ v).2.2
    unfold InTriangle
    rw [scaled₁, scaled₂, Nat.cast_mul]
    exact ⟨mul_nonneg hAreal.le h1, mul_le_mul_of_nonneg_left h2 hAreal.le,
      mul_le_mul_of_nonneg_left h3 hAreal.le⟩
  · intro d v w
    rw [scaled, scaled, mul_lt_mul_iff_right₀ hAreal, Rat.cast_lt]
    exact (hOrders d (.inl v) (.inl w)).1
  · intro d v w
    rw [scaled, scaled, mul_right_inj' hAreal.ne', Rat.cast_inj]
    exact (hOrders d (.inl v) (.inl w)).2
  · intro v j i hv
    have hFix : q (.inl v) = ((j : ℚ), (i : ℚ)) :=
      hFixed (.inl v) j i (by simpa [complete, natPoint] using hv)
    apply Prod.ext
    · have h := hk₁ v
      rw [hFix] at h
      change ((k v).1 : ℚ) = (a : ℚ) * j at h
      change (k v).1 = a * j
      exact_mod_cast h
    · have h := hk₂ v
      rw [hFix] at h
      change ((k v).2 : ℚ) = (a : ℚ) * i at h
      change (k v).2 = a * i
      exact_mod_cast h

end DilationRefinement

end QtSelection.LR.Hive.Measure
