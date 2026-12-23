import QtSelection.LR.Hive.Saturation.Flatspace

/-!
# The real triangular mesh of a hive

Embed the hive chart in the real plane. The convex hulls of the vertices of
the unit triangles cover the closed triangular domain.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

/-- The real coordinates of a hive vertex. -/
def vertexPoint (p : Vertex n) : ℝ × ℝ :=
  ((p.val.1.val : ℝ), (p.val.2.val : ℝ))

theorem vertexPoint_injective : Function.Injective (vertexPoint (n := n)) := by
  intro p q he
  have hj : (p.val.1.val : ℝ) = (q.val.1.val : ℝ) := congrArg Prod.fst he
  have hi : (p.val.2.val : ℝ) = (q.val.2.val : ℝ) := congrArg Prod.snd he
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · exact_mod_cast hj
  · exact_mod_cast hi

/-- The three real vertices of a unit triangle of the hive. -/
def triangleRealVertices (t : UnitTriangle n) : Set (ℝ × ℝ) :=
  vertexPoint '' (triangleVertices t : Set (Vertex n))

/-- Every vertex is incident to a unit triangle if the dimension is positive. -/
theorem exists_mem_triangleVertices (hn : 0 < n) (p : Vertex n) :
    ∃ t : UnitTriangle n, p ∈ triangleVertices t := by
  have hp : p.val.1.val ≤ p.val.2.val := p.property
  have hChart {j i : ℕ} (hji : j ≤ i) (hin : i ≤ n)
      (hj : j = p.val.1.val) (hi : i = p.val.2.val) : Vertex.chart n j i hji hin = p := by
    apply vertexPoint_injective
    change ((j : ℝ), (i : ℝ)) = _
    rw [hj, hi]
    rfl
  by_cases hi : p.val.2.val < n
  · let j : Fin n := ⟨p.val.1.val, hp.trans_lt hi⟩
    let i : Fin n := ⟨p.val.2.val, hi⟩
    refine ⟨.inl ⟨(j, i), hp⟩, ?_⟩
    rw [triangleVertices, ← hChart hp hi.le rfl rfl]
    exact Finset.mem_insert_self _ _
  let i : Fin n := ⟨n - 1, by omega⟩
  have hiSucc : i.val + 1 = p.val.2.val := by dsimp [i]; omega
  by_cases hj : p.val.1.val < n
  · let j : Fin n := ⟨p.val.1.val, hj⟩
    have hji : j ≤ i := by change p.val.1.val ≤ n - 1; omega
    refine ⟨.inl ⟨(j, i), hji⟩, ?_⟩
    rw [triangleVertices, ← hChart (show j.val ≤ i.val + 1 by omega)
      (show i.val + 1 ≤ n by omega) rfl hiSucc]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hjSucc : i.val + 1 = p.val.1.val := by omega
  refine ⟨.inl ⟨(i, i), le_rfl⟩, ?_⟩
  rw [triangleVertices, ← hChart (show i.val + 1 ≤ i.val + 1 from le_rfl)
    (show i.val + 1 ≤ n by omega) hjSucc hiSucc]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Coordinates of the three vertices of an upward triangle. -/
theorem triangleRealVertices_up (j i : Fin n) (hji : j ≤ i) :
    triangleRealVertices (.inl ⟨(j, i), hji⟩) =
      {((j.val : ℝ), (i.val : ℝ)), ((j.val : ℝ), (i.val : ℝ) + 1),
        ((j.val : ℝ) + 1, (i.val : ℝ) + 1)} := by
  rw [triangleRealVertices, triangleVertices, Finset.coe_insert, Finset.coe_insert,
    Finset.coe_singleton, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  change {((j.val : ℝ), (i.val : ℝ)), ((j.val : ℝ), ((i.val + 1 : ℕ) : ℝ)),
    (((j.val + 1 : ℕ) : ℝ), ((i.val + 1 : ℕ) : ℝ))} = _
  simp only [Nat.cast_add, Nat.cast_one]

/-- Coordinates of the three vertices of a downward triangle. -/
theorem triangleRealVertices_down (j i : Fin n) (hji : j < i) :
    triangleRealVertices (.inr ⟨(j, i), hji⟩) =
      {((j.val : ℝ), (i.val : ℝ)), ((j.val : ℝ) + 1, (i.val : ℝ)),
        ((j.val : ℝ) + 1, (i.val : ℝ) + 1)} := by
  rw [triangleRealVertices, triangleVertices, Finset.coe_insert, Finset.coe_insert,
    Finset.coe_singleton, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  change {((j.val : ℝ), (i.val : ℝ)), (((j.val + 1 : ℕ) : ℝ), (i.val : ℝ)),
    (((j.val + 1 : ℕ) : ℝ), ((i.val + 1 : ℕ) : ℝ))} = _
  simp only [Nat.cast_add, Nat.cast_one]

private theorem mem_convexHull_three {p q r x : ℝ × ℝ} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hSum : a + b + c = 1)
    (hPoint : a • p + b • q + c • r = x) : x ∈ convexHull ℝ {p, q, r} := by
  refine mem_convexHull_of_exists_fintype (![a, b, c] : Fin 3 → ℝ)
    (![p, q, r] : Fin 3 → ℝ × ℝ) ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> assumption
  · simpa [Fin.sum_univ_three] using hSum
  · intro i
    fin_cases i <;> simp
  · simpa [Fin.sum_univ_three] using hPoint

/-- Clip the floor at the greatest valid cell index, so the chart also
covers points on its top boundary. -/
private theorem clipped_floor_bounds (hn : 0 < n) {x : ℝ}
    (h₀ : 0 ≤ x) (h₁ : x ≤ (n : ℝ)) :
    ((min ⌊x⌋₊ (n - 1) : ℕ) : ℝ) ≤ x ∧ x ≤ ((min ⌊x⌋₊ (n - 1) : ℕ) : ℝ) + 1 := by
  constructor
  · exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le h₀)
  · by_cases h : ⌊x⌋₊ ≤ n - 1
    · rw [min_eq_left h]
      exact (Nat.lt_floor_add_one x).le
    · rw [min_eq_right (by omega)]
      have hn' : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        exact_mod_cast (show n - 1 + 1 = n by omega)
      exact hn' ▸ h₁

/-- Every point in the closed triangular domain belongs to the convex hull
of the vertices of a unit triangle of the hive. -/
theorem exists_mem_convexHull_triangleRealVertices (hn : 0 < n)
    (x : ℝ × ℝ) (h₀ : 0 ≤ x.1) (h₁ : x.1 ≤ x.2) (h₂ : x.2 ≤ (n : ℝ)) :
    ∃ t : UnitTriangle n, x ∈ convexHull ℝ (triangleRealVertices t) := by
  let j : Fin n := ⟨min ⌊x.1⌋₊ (n - 1), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩
  let i : Fin n := ⟨min ⌊x.2⌋₊ (n - 1), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩
  have hji : j ≤ i := min_le_min_right (n - 1) (Nat.floor_mono h₁)
  obtain ⟨hjL, hjR⟩ := clipped_floor_bounds hn h₀ (h₁.trans h₂)
  obtain ⟨hiL, hiR⟩ := clipped_floor_bounds hn (h₀.trans h₁) h₂
  change (j.val : ℝ) ≤ x.1 at hjL
  change x.1 ≤ (j.val : ℝ) + 1 at hjR
  change (i.val : ℝ) ≤ x.2 at hiL
  change x.2 ≤ (i.val : ℝ) + 1 at hiR
  let u := x.1 - (j.val : ℝ)
  let v := x.2 - (i.val : ℝ)
  have hu₀ : 0 ≤ u := sub_nonneg.mpr hjL
  have hu₁ : u ≤ 1 := by dsimp [u]; linarith only [hjR]
  have hv₀ : 0 ≤ v := sub_nonneg.mpr hiL
  have hv₁ : v ≤ 1 := by dsimp [v]; linarith only [hiR]
  by_cases h : u ≤ v
  · refine ⟨.inl ⟨(j, i), hji⟩, ?_⟩
    rw [triangleRealVertices_up]
    apply mem_convexHull_three (a := 1 - v) (b := v - u) (c := u)
      (sub_nonneg.mpr hv₁) (sub_nonneg.mpr h) hu₀ (by ring)
    apply Prod.ext <;> dsimp [u, v] <;> ring
  · have hlt : j < i := lt_of_le_of_ne hji fun hEq => by
      apply h
      dsimp only [u, v]
      rw [hEq]
      exact sub_le_sub_right h₁ _
    refine ⟨.inr ⟨(j, i), hlt⟩, ?_⟩
    rw [triangleRealVertices_down]
    apply mem_convexHull_three (a := 1 - u) (b := u - v) (c := v)
      (sub_nonneg.mpr hu₁) (sub_nonneg.mpr (le_of_not_ge h)) hv₀ (by ring)
    apply Prod.ext <;> dsimp [u, v] <;> ring

end QtSelection.LR.Hive.Saturation
