import QtSelection.LR.Hive.Saturation.Flatspace

/-!
# From unit-edge differences to hive label integrality

The label at a vertex is the sum of the label at the normalization vertex,
edge differences along the left side, and edge differences along its row.
This supplies the passage from side labels to hive labels in Buch's argument.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

/-- Propagate membership in an additive subgroup along the left side and then
along each row of the triangular chart. -/
theorem labels_mem_of_left_and_row_differences {A : Type*} [AddCommGroup A]
    (L : AddSubgroup A) (f : Vertex n → A) (hOrigin : f (Vertex.origin n) ∈ L)
    (hLeft : ∀ i : Fin n, f (Vertex.left n i.succ) - f (Vertex.left n i.castSucc) ∈ L)
    (hRow : ∀ (j i : ℕ) (hji : j < i) (hin : i ≤ n),
      f (Vertex.chart n (j + 1) i (Nat.succ_le_of_lt hji) hin) -
        f (Vertex.chart n j i hji.le hin) ∈ L) :
    ∀ p, f p ∈ L := by
  have hLeftLabel (i : Fin (n + 1)) : f (Vertex.left n i) ∈ L := by
    induction i using Fin.induction with
    | zero => exact hOrigin
    | succ i ih =>
      have h := L.add_mem (hLeft i) ih
      rwa [sub_add_cancel] at h
  have hRowLabel (i : ℕ) (hin : i ≤ n) (j : ℕ) (hji : j ≤ i) :
      f (Vertex.chart n j i hji hin) ∈ L := by
    induction j with
    | zero => exact hLeftLabel ⟨i, Nat.lt_succ_of_le hin⟩
    | succ j ih =>
      have hlt : j < i := Nat.lt_of_succ_le hji
      have h := L.add_mem (hRow j i hlt hin) (ih hlt.le)
      rwa [sub_add_cancel] at h
  rintro ⟨⟨j, i⟩, hji⟩
  exact hRowLabel i.val (Nat.le_of_lt_succ i.isLt) j.val hji

/-- In a real hive with integral boundary slopes, integral unit-edge
differences along each row imply integral labels at every vertex. -/
theorem exists_integer_labels_of_integral_row_differences {b : HiveBoundary n ℤ}
    (h : Fibre (realBoundary b))
    (hRow : ∀ (j i : ℕ) (hji : j < i) (hin : i ≤ n),
      ∃ z : ℤ, (z : ℝ) = h.val.val (Vertex.chart n (j + 1) i (Nat.succ_le_of_lt hji) hin) -
        h.val.val (Vertex.chart n j i hji.le hin)) :
    ∃ f : Vertex n → ℤ, ∀ p, (f p : ℝ) = h.val.val p := by
  let L : AddSubgroup ℝ := (Int.castAddHom ℝ).range
  have hOrigin : h.val.val (Vertex.origin n) ∈ L := by
    rw [h.val.apply_origin]
    exact L.zero_mem
  have hLeft (i : Fin n) :
      h.val.val (Vertex.left n i.succ) - h.val.val (Vertex.left n i.castSucc) ∈ L := by
    refine ⟨b.1 i, ?_⟩
    rw [← boundary_left, h.property]
    rfl
  have hEach p := labels_mem_of_left_and_row_differences L h.val.val hOrigin hLeft hRow p
  exact ⟨fun p ↦ Classical.choose (hEach p), fun p ↦ Classical.choose_spec (hEach p)⟩

/-- Every row edge is the top side of an upward unit triangle, and its
label difference is the first affine coefficient of that triangle. -/
theorem exists_upTriangle_gradient_eq_row_difference (f : Vertex n → ℝ)
    (j i : ℕ) (hji : j < i) (hin : i ≤ n) :
    ∃ t : UpTriangle n, (triangleAffine f (.inl t)).deltaJ =
      f (Vertex.chart n (j + 1) i (Nat.succ_le_of_lt hji) hin) -
        f (Vertex.chart n j i hji.le hin) := by
  have hPred : i - 1 + 1 = i := by omega
  let row : Fin n := ⟨i - 1, by omega⟩
  let col : Fin n := ⟨j, by omega⟩
  have ht : col ≤ row := by change j ≤ i - 1; omega
  have hSame (a : ℕ) (ha : a ≤ i) :
      Vertex.chart n a (i - 1 + 1) (by omega) (by omega) = Vertex.chart n a i ha hin := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · rfl
    · exact hPred
  refine ⟨⟨(col, row), ht⟩, ?_⟩
  change f (Vertex.chart n (j + 1) (i - 1 + 1) (by omega) (by omega)) -
    f (Vertex.chart n j (i - 1 + 1) (by omega) (by omega)) = _
  rw [hSame (j + 1) (Nat.succ_le_of_lt hji), hSame j hji.le]

/-- An upward-triangle formulation of label integrality for the native hive
with integral boundary. -/
theorem exists_integer_labels_of_integral_upTriangle_gradients {b : HiveBoundary n ℤ}
    (h : Fibre (realBoundary b))
    (hTriangle : ∀ t : UpTriangle n,
      ∃ z : ℤ, (z : ℝ) = (triangleAffine h.val.val (.inl t)).deltaJ) :
    ∃ f : Vertex n → ℤ, ∀ p, (f p : ℝ) = h.val.val p := by
  apply exists_integer_labels_of_integral_row_differences h
  intro j i hji hin
  obtain ⟨t, ht⟩ := exists_upTriangle_gradient_eq_row_difference h.val.val j i hji hin
  obtain ⟨z, hz⟩ := hTriangle t
  exact ⟨z, hz.trans ht⟩

end QtSelection.LR.Hive.Saturation
