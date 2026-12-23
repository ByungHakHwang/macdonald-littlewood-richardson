import QtSelection.LR.Hive.Saturation.Flatspace.ContactSlabs

/-!
# The finite set of affine patches of a hive

This indexes the contact regions by affine function rather than by a
chosen unit triangle. Different reference triangles for the same plane
therefore determine the same patch.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

/-- The affine labels occurring on the unit triangles of a hive. -/
abbrev AffinePatch (f : Vertex n → ℝ) := {a : AffineLabel // a ∈ Set.range (triangleAffine f)}

namespace AffinePatch

variable {f : Vertex n → ℝ}

def ofTriangle (t : UnitTriangle n) : AffinePatch f := ⟨triangleAffine f t, t, rfl⟩

noncomputable instance : Fintype (AffinePatch f) := by
  classical
  exact Fintype.ofSurjective (ofTriangle (f := f)) fun a ↦ by
    obtain ⟨t, ht⟩ := a.property
    exact ⟨t, Subtype.ext ht⟩

/-- A unit triangle with the patch's affine label. -/
noncomputable def representative (a : AffinePatch f) : UnitTriangle n := a.property.choose

@[simp] theorem triangleAffine_representative (a : AffinePatch f) :
    triangleAffine f a.representative = a.val := a.property.choose_spec

/-- The closed integer polygon formed by the points of the patch. -/
noncomputable def polygon (hf : RhombusConcave f) (a : AffinePatch f) : HexagonalRegion :=
  (exists_contactRegion_eq_realClosed hf a.representative).choose

theorem polygon_inside (hf : RhombusConcave f) (a : AffinePatch f) :
    (a.polygon hf).InsideTriangle n :=
  (exists_contactRegion_eq_realClosed hf a.representative).choose_spec.1

theorem polygon_tight (hf : RhombusConcave f) (a : AffinePatch f) :
    (a.polygon hf).TightBounds :=
  (exists_contactRegion_eq_realClosed hf a.representative).choose_spec.2.1

theorem mem_contactRegion_iff (hf : RhombusConcave f) (a : AffinePatch f) (x : ℝ × ℝ) :
    x ∈ contactRegion f a.val ↔ (a.polygon hf).realClosed x := by
  have h : x ∈ contactRegion f (triangleAffine f a.representative) ↔ (a.polygon hf).realClosed x :=
    (exists_contactRegion_eq_realClosed hf a.representative).choose_spec.2.2 x
  simpa only [a.triangleAffine_representative] using h

theorem polygon_closed_iff (hf : RhombusConcave f) (a : AffinePatch f) (p : Vertex n) :
    (a.polygon hf).Closed (coordJ p) (coordI p) ↔ a.val.atVertex p = f p := by
  rw [← HexagonalRegion.realClosed_vertexPoint, ← a.mem_contactRegion_iff hf]
  rw [← a.triangleAffine_representative]
  exact vertexPoint_mem_contactRegion_iff hf _ p

theorem polygon_of_triangle (hf : RhombusConcave f) (a : AffinePatch f) (t : UnitTriangle n) :
    ofTriangle t = a ↔ ∀ p ∈ triangleVertices t, (a.polygon hf).Closed (coordJ p) (coordI p) := by
  rw [Subtype.ext_iff]
  apply (triangleAffine_eq_iff_vertexLabels f t a.val).trans
  exact ⟨fun h p hp ↦ (a.polygon_closed_iff hf p).mpr (h p hp),
    fun h p hp ↦ (a.polygon_closed_iff hf p).mp (h p hp)⟩

/-- Each affine patch contains a triangle and thus has positive width in
each grid coordinate. -/
theorem polygon_widths_pos (hf : RhombusConcave f) (a : AffinePatch f) :
    let H := a.polygon hf
    H.minJ < H.maxJ ∧ H.minI < H.maxI ∧ H.minD < H.maxD := by
  let H := a.polygon hf
  have hClosed : ∀ p ∈ triangleVertices a.representative, H.Closed (coordJ p) (coordI p) :=
    (a.polygon_of_triangle hf a.representative).mp (Subtype.ext a.triangleAffine_representative)
  generalize a.representative = t at hClosed
  rcases t with ⟨⟨j, i⟩, hji⟩ | ⟨⟨j, i⟩, hji⟩
  · have hj : (j : ℕ) ≤ i := hji
    let p := Vertex.chart n j i hj i.isLt.le
    let q := Vertex.chart n j (i + 1) (by omega) i.isLt
    let r := Vertex.chart n (j + 1) (i + 1) (by omega) i.isLt
    have hp := hClosed p (Finset.mem_insert_self ..)
    have hq := hClosed q (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have hr := hClosed r (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    change H.Closed (j : ℕ) (i : ℕ) at hp
    change H.Closed (j : ℕ) ((i : ℕ) + 1 : ℕ) at hq
    change H.Closed ((j : ℕ) + 1 : ℕ) ((i : ℕ) + 1 : ℕ) at hr
    simp only [HexagonalRegion.Closed, Nat.cast_add, Nat.cast_one] at hp hq hr
    change H.minJ < H.maxJ ∧ H.minI < H.maxI ∧ H.minD < H.maxD
    exact ⟨by omega, by omega, by omega⟩
  · have hj : (j : ℕ) < i := hji
    let p := Vertex.chart n j i hj.le i.isLt.le
    let q := Vertex.chart n (j + 1) i (by omega) i.isLt.le
    let r := Vertex.chart n (j + 1) (i + 1) (by omega) i.isLt
    have hp := hClosed p (Finset.mem_insert_self ..)
    have hq := hClosed q (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have hr := hClosed r (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    change H.Closed (j : ℕ) (i : ℕ) at hp
    change H.Closed ((j : ℕ) + 1 : ℕ) (i : ℕ) at hq
    change H.Closed ((j : ℕ) + 1 : ℕ) ((i : ℕ) + 1 : ℕ) at hr
    simp only [HexagonalRegion.Closed, Nat.cast_add, Nat.cast_one] at hp hq hr
    change H.minJ < H.maxJ ∧ H.minI < H.maxI ∧ H.minD < H.maxD
    exact ⟨by omega, by omega, by omega⟩

end AffinePatch

end QtSelection.LR.Hive.Saturation
