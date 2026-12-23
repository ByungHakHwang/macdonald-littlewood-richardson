import QtSelection.LR.Hive.Saturation.Perturbation

/-!
# Integrating closed edge increments on the triangular grid

A closed assignment of oriented increments on the unit lattice edges has a
unique normalized potential. This gives a discrete way to obtain changes in
hive labels from a circulation in the graph of triangle centers and flatspace
sides.
-/

namespace QtSelection.LR.Hive.Saturation

/-- Oriented increments in the three increasing coordinate directions.
Only edges whose endpoints lie in the grid are constrained. -/
structure GridIncrements (R : Type*) where
  vertical : ℕ → ℕ → R
  horizontal : ℕ → ℕ → R
  diagonal : ℕ → ℕ → R

namespace GridIncrements

variable {R : Type*} [AddCommGroup R] {n : ℕ}

/-- The increment along the diagonal equals the two-step increment on
each unit triangle. -/
structure Closed (e : GridIncrements R) (n : ℕ) : Prop where
  vertical_horizontal : ∀ j i, j ≤ i → i < n →
    e.diagonal j i = e.vertical j i + e.horizontal j (i + 1)
  horizontal_vertical : ∀ j i, j < i → i < n →
    e.diagonal j i = e.horizontal j i + e.vertical (j + 1) i

/-- Integrate along the left side up to row `i`, then across that row. -/
def potentialAt (e : GridIncrements R) (j i : ℕ) : R :=
  (∑ k ∈ Finset.range i, e.vertical 0 k) + ∑ k ∈ Finset.range j, e.horizontal k i

/-- The potential restricted to the hive triangle. -/
def potential (n : ℕ) (e : GridIncrements R) (p : Vertex n) : R :=
  e.potentialAt p.val.1.val p.val.2.val

@[simp] theorem potential_chart (e : GridIncrements R) {j i : ℕ} (hji : j ≤ i) (hin : i ≤ n) :
    e.potential n (Vertex.chart n j i hji hin) = e.potentialAt j i := rfl

@[simp] theorem potential_origin (e : GridIncrements R) :
    e.potential n (Vertex.origin n) = 0 := by
  simp [potentialAt]

theorem potentialAt_horizontal (e : GridIncrements R) (j i : ℕ) :
    e.potentialAt (j + 1) i - e.potentialAt j i = e.horizontal j i := by
  unfold potentialAt
  rw [Finset.sum_range_succ]
  abel

theorem potentialAt_vertical (e : GridIncrements R) (he : e.Closed n) {j i : ℕ}
    (hji : j ≤ i) (hin : i < n) :
    e.potentialAt j (i + 1) - e.potentialAt j i = e.vertical j i := by
  induction j with
  | zero => simp [potentialAt, Finset.sum_range_succ]
  | succ j ih =>
      have h := ih (by omega : j ≤ i)
      have ht := he.vertical_horizontal j i (by omega) hin
      have hb := he.horizontal_vertical j i (by omega) hin
      have hTop := e.potentialAt_horizontal j (i + 1)
      have hBottom := e.potentialAt_horizontal j i
      rw [sub_eq_iff_eq_add] at hTop hBottom
      calc
        _ = (e.potentialAt j (i + 1) - e.potentialAt j i) +
            (e.horizontal j (i + 1) - e.horizontal j i) := by
              rw [hTop, hBottom]
              abel
        _ = e.vertical (j + 1) i := by
          rw [h, ← add_sub_assoc, ← ht, hb, add_sub_cancel_left]

theorem potentialAt_diagonal (e : GridIncrements R) (he : e.Closed n) {j i : ℕ}
    (hji : j ≤ i) (hin : i < n) :
    e.potentialAt (j + 1) (i + 1) - e.potentialAt j i = e.diagonal j i := by
  rw [he.vertical_horizontal j i hji hin, ← e.potentialAt_vertical he hji hin,
    ← e.potentialAt_horizontal j (i + 1)]
  abel

/-- A normalized vertex labelling whose differences agree with all actual
edge increments. -/
structure IsPotential (e : GridIncrements R) (f : Vertex n → R) : Prop where
  origin : f (Vertex.origin n) = 0
  vertical : ∀ j i (hji : j ≤ i) (hin : i < n),
    f (Vertex.chart n j (i + 1) (by omega) (by omega)) -
      f (Vertex.chart n j i hji hin.le) = e.vertical j i
  horizontal : ∀ j i (hji : j < i) (hin : i ≤ n),
    f (Vertex.chart n (j + 1) i (by omega) hin) -
      f (Vertex.chart n j i hji.le hin) = e.horizontal j i
  diagonal : ∀ j i (hji : j ≤ i) (hin : i < n),
    f (Vertex.chart n (j + 1) (i + 1) (by omega) (by omega)) -
      f (Vertex.chart n j i hji hin.le) = e.diagonal j i

theorem potential_spec (e : GridIncrements R) (he : e.Closed n) :
    e.IsPotential (e.potential n) where
  origin := e.potential_origin
  vertical _ _ hji hin := e.potentialAt_vertical he hji hin
  horizontal j i _ _ := e.potentialAt_horizontal j i
  diagonal _ _ hji hin := e.potentialAt_diagonal he hji hin

/-- The left and horizontal edges already determine any normalized
potential. -/
theorem eq_potential (e : GridIncrements R) {f : Vertex n → R} (hf : e.IsPotential f) :
    f = e.potential n := by
  have hleft (i : ℕ) (hi : i ≤ n) :
      f (Vertex.chart n 0 i (Nat.zero_le i) hi) = e.potentialAt 0 i := by
    induction i with
    | zero => simpa [potentialAt] using hf.origin
    | succ i ih =>
        have hv := hf.vertical 0 i (Nat.zero_le i) (by omega)
        rw [sub_eq_iff_eq_add, ih (by omega)] at hv
        rw [hv]
        simp [potentialAt, Finset.sum_range_succ, add_comm]
  have hchart (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
      f (Vertex.chart n j i hji hin) = e.potentialAt j i := by
    induction j with
    | zero => exact hleft i hin
    | succ j ih =>
        have h := hf.horizontal j i (by omega) hin
        rw [sub_eq_iff_eq_add, ih (by omega)] at h
        exact h.trans (sub_eq_iff_eq_add.mp (e.potentialAt_horizontal j i)).symm
  funext p
  obtain ⟨⟨⟨j, hj⟩, ⟨i, hi⟩⟩, hji⟩ := p
  have hji' : j ≤ i := hji
  exact hchart j i hji' (by omega)

/-- The potential vanishes on all boundary vertices if its boundary edge
increments vanish. -/
theorem potential_zero_on_border (e : GridIncrements R) (he : e.Closed n)
    (hleft : ∀ i < n, e.vertical 0 i = 0)
    (hright : ∀ j < n, e.horizontal j n = 0)
    (hdiag : ∀ i < n, e.diagonal i i = 0) :
    (∀ i : Fin (n + 1), e.potential n (Vertex.left n i) = 0) ∧
    (∀ j : Fin (n + 1), e.potential n (Vertex.right n j) = 0) ∧
    (∀ i : Fin (n + 1), e.potential n (Vertex.diagonal n i) = 0) := by
  have left (i : ℕ) (hi : i ≤ n) : e.potentialAt 0 i = 0 := by
    simp only [potentialAt, Finset.range_zero, Finset.sum_empty, add_zero]
    exact Finset.sum_eq_zero fun k hk ↦ hleft k ((Finset.mem_range.mp hk).trans_le hi)
  have right (j : ℕ) (hj : j ≤ n) : e.potentialAt j n = 0 := by
    have h0 := left n le_rfl
    simp only [potentialAt, Finset.range_zero, Finset.sum_empty, add_zero] at h0
    unfold potentialAt
    rw [h0, zero_add]
    exact Finset.sum_eq_zero fun k hk ↦ hright k ((Finset.mem_range.mp hk).trans_le hj)
  have diagonal (i : ℕ) (hi : i ≤ n) : e.potentialAt i i = 0 := by
    induction i with
    | zero => simp [potentialAt]
    | succ i ih =>
        have h := e.potentialAt_diagonal he (j := i) (i := i) le_rfl (by omega)
        rwa [ih (by omega), sub_zero, hdiag i (by omega)] at h
  exact ⟨fun i ↦ left i (by omega), fun j ↦ right j (by omega), fun i ↦ diagonal i (by omega)⟩

/-- A closed increment assignment with any nonzero actual edge produces a
nonzero normalized change of vertex labels. -/
theorem potential_ne_zero_of_increment_ne_zero (e : GridIncrements R) (he : e.Closed n)
    (hne : (∃ j i, j ≤ i ∧ i < n ∧ e.vertical j i ≠ 0) ∨
      (∃ j i, j < i ∧ i ≤ n ∧ e.horizontal j i ≠ 0) ∨
      (∃ j i, j ≤ i ∧ i < n ∧ e.diagonal j i ≠ 0)) : e.potential n ≠ 0 := by
  intro hzero
  have hf := e.potential_spec he
  rw [hzero] at hf
  rcases hne with ⟨j, i, hji, hin, hne⟩ | ⟨j, i, hji, hin, hne⟩ | ⟨j, i, hji, hin, hne⟩
  · exact hne (by simpa using (hf.vertical j i hji hin).symm)
  · exact hne (by simpa using (hf.horizontal j i hji hin).symm)
  · exact hne (by simpa using (hf.diagonal j i hji hin).symm)

theorem potential_boundaryMap_eq_zero (e : GridIncrements R) (he : e.Closed n)
    (hleft : ∀ i < n, e.vertical 0 i = 0)
    (hright : ∀ j < n, e.horizontal j n = 0)
    (hdiag : ∀ i < n, e.diagonal i i = 0) : Hive.boundaryMap (e.potential n) = 0 := by
  obtain ⟨hl, hr, hd⟩ := e.potential_zero_on_border he hleft hright hdiag
  ext i <;> simp [Hive.boundaryMap, hl, hr, hd]

/-- A rhombus with a diagonal short edge compares the two horizontal
increments on its opposite sides. -/
theorem potential_rhombusSlack_diagonal (e : GridIncrements ℝ) (p : Cone.UpperWindow n) :
    rhombusSlack (.inl p) (e.potential n) =
      e.horizontal p.val.1 (p.val.2 + 1 : ℕ) - e.horizontal p.val.1 p.val.2 := by
  rcases p with ⟨⟨j, i⟩, _⟩
  change e.potentialAt j i + e.potentialAt (j + 1) (i + 1) -
      (e.potentialAt (j + 1) i + e.potentialAt j (i + 1)) = _
  calc
    _ = (e.potentialAt (j + 1) (i + 1) - e.potentialAt j (i + 1)) -
        (e.potentialAt (j + 1) i - e.potentialAt j i) := by abel
    _ = _ := by rw [e.potentialAt_horizontal, e.potentialAt_horizontal]

/-- A rhombus with a vertical short edge also compares opposite horizontal
increments, with the sign dictated by the obtuse corners. -/
theorem potential_rhombusSlack_vertical (e : GridIncrements ℝ) (p : Cone.UpperWindow n) :
    rhombusSlack (.inr (.inl p)) (e.potential n) =
      e.horizontal p.val.1 p.val.2 - e.horizontal (p.val.1 + 1 : ℕ) (p.val.2 + 1 : ℕ) := by
  rcases p with ⟨⟨j, i⟩, _⟩
  change e.potentialAt (j + 1) i + e.potentialAt (j + 1) (i + 1) -
      (e.potentialAt j i + e.potentialAt (j + 2) (i + 1)) = _
  calc
    _ = (e.potentialAt (j + 1) i - e.potentialAt j i) -
        (e.potentialAt (j + 1 + 1) (i + 1) - e.potentialAt (j + 1) (i + 1)) := by abel
    _ = _ := by rw [e.potentialAt_horizontal, e.potentialAt_horizontal]

/-- A rhombus with a horizontal short edge compares opposite vertical sides. -/
theorem potential_rhombusSlack_horizontal (e : GridIncrements ℝ) (he : e.Closed n)
    (p : Cone.AcrossWindow n) :
    rhombusSlack (.inr (.inr p)) (e.potential n) =
      e.vertical p.val.val.1 p.val.val.2 -
        e.vertical (p.val.val.1 + 1 : ℕ) (p.val.val.2 + 1 : ℕ) := by
  rcases p with ⟨⟨⟨j, i⟩, hji⟩, hin⟩
  have hji' : (j : ℕ) ≤ (i : ℕ) := hji
  have hin' : (i : ℕ) + 2 ≤ n := hin
  change e.potentialAt j (i + 1) + e.potentialAt (j + 1) (i + 1) -
      (e.potentialAt j i + e.potentialAt (j + 1) (i + 2)) = _
  calc
    _ = (e.potentialAt j (i + 1) - e.potentialAt j i) -
        (e.potentialAt (j + 1) (i + 1 + 1) - e.potentialAt (j + 1) (i + 1)) := by abel
    _ = _ := by
      rw [e.potentialAt_vertical he hji' (by omega),
        e.potentialAt_vertical he (by omega : (j : ℕ) + 1 ≤ (i : ℕ) + 1) (by omega)]

end GridIncrements

end QtSelection.LR.Hive.Saturation
