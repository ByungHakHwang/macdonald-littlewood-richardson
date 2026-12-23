import QtSelection.LR.Hive.Saturation.Flatspace.SideNeighbors
import QtSelection.LR.Hive.Saturation.Flatspace.SidePoint

/-!
# The increasable set of a marked patch collection

The selected triangles are those whose affine patches have a marked side.
The selected vertices lie in the interior of a selected patch or in the
relative interior of a marked side. When these sides are paired, all the
incident triangles at a selected vertex are selected.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

/-- The local marking requirements needed for the indicator perturbation.
The paired-side condition records its geometric consequences at lattice
points, including which patches meet there. -/
structure MarkedPatches (h : Hive n ℝ) where
  marks : AffinePatch h.val → Finset (Fin 6)
  hasMark : ∃ a, (marks a).Nonempty
  covers (a : AffinePatch h.val) : (marks a).Nonempty →
    (a.polygon h.rhombusConcave).sideLengths.Covers (marks a)
  separated (a : AffinePatch h.val) (k : Fin 6) : k ∈ marks a → k + 1 ∉ marks a
  long (a : AffinePatch h.val) (k : Fin 6) : k ∈ marks a →
    2 ≤ (a.polygon h.rhombusConcave).sideLengths k
  paired (a : AffinePatch h.val) (k : Fin 6) : k ∈ marks a →
    ∃ b, k + 3 ∈ marks b ∧ ∀ p : Vertex n,
      (a.polygon h.rhombusConcave).StrictSidePoint k (coordJ p) (coordI p) →
      (b.polygon h.rhombusConcave).StrictSidePoint (k + 3) (coordJ p) (coordI p) ∧
      ∀ c : AffinePatch h.val, (c.polygon h.rhombusConcave).Closed (coordJ p) (coordI p) →
        c = a ∨ c = b

namespace MarkedPatches

variable {h : Hive n ℝ} (M : MarkedPatches h)

noncomputable def selectedTriangles : Finset (UnitTriangle n) := by
  classical
  exact Finset.univ.filter fun t => (M.marks (AffinePatch.ofTriangle t)).Nonempty

noncomputable def selectedVertices : Finset (Vertex n) := by
  classical
  exact Finset.univ.filter fun p => ∃ a : AffinePatch h.val, (M.marks a).Nonempty ∧
    ((a.polygon h.rhombusConcave).Interior (coordJ p) (coordI p) ∨
      ∃ k ∈ M.marks a, (a.polygon h.rhombusConcave).StrictSidePoint k (coordJ p) (coordI p))

theorem mem_selectedTriangles (t : UnitTriangle n) :
    t ∈ M.selectedTriangles ↔ (M.marks (AffinePatch.ofTriangle t)).Nonempty :=
  Finset.mem_filter_univ _

theorem mem_selectedVertices (p : Vertex n) :
    p ∈ M.selectedVertices ↔ ∃ a : AffinePatch h.val, (M.marks a).Nonempty ∧
      ((a.polygon h.rhombusConcave).Interior (coordJ p) (coordI p) ∨
        ∃ k ∈ M.marks a, (a.polygon h.rhombusConcave).StrictSidePoint k (coordJ p) (coordI p)) := by
  classical
  exact Finset.mem_filter_univ _

private theorem isInterior_of_strict_coordinates (p : Vertex n)
    (hJ : 0 < coordJ p) (hJI : coordJ p < coordI p) (hI : coordI p < (n : ℤ)) : IsInterior p := by
  change 0 < (p.val.1.val : ℤ) at hJ
  change (p.val.1.val : ℤ) < (p.val.2.val : ℤ) at hJI
  change (p.val.2.val : ℤ) < (n : ℤ) at hI
  refine ⟨?_, ?_, ?_⟩
  · intro hp
    have hh := congrArg Fin.val hp
    change p.val.1.val = 0 at hh
    omega
  · change p.val.1.val < p.val.2.val
    omega
  · intro hp
    have hh := congrArg Fin.val hp
    change p.val.2.val = n at hh
    omega

private theorem exists_vertex_of_polygon_closed {H : HexagonalRegion}
    (hBox : H.InsideTriangle n) {j i : ℤ} (hClosed : H.Closed j i) :
    ∃ p : Vertex n, coordJ p = j ∧ coordI p = i := by
  simp only [HexagonalRegion.InsideTriangle] at hBox
  simp only [HexagonalRegion.Closed] at hClosed
  have hJ : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
  have hI : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by omega)
  exact ⟨Vertex.chart n j.toNat i.toNat (by omega) (by omega), hJ, hI⟩

private theorem marked_point_interior (hReg : RegularBoundary (boundary h)) {a : AffinePatch h.val}
    {k : Fin 6} (hk : k ∈ M.marks a) {p : Vertex n}
    (hp : (a.polygon h.rhombusConcave).StrictSidePoint k (coordJ p) (coordI p)) :
    IsInterior p := by
  let H := a.polygon h.rhombusConcave
  have hBox := a.polygon_inside h.rhombusConcave
  have hTight := a.polygon_tight h.rhombusConcave
  have hAgree q := (a.polygon_closed_iff h.rhombusConcave q).mp
  have hMid := long_side_midpoint_inside h hReg H a.val hBox hTight hAgree k (M.long a k hk)
  obtain ⟨hJ, hJI, hI⟩ := HexagonalRegion.strictSidePoint_coordinates_inside hBox hp hMid
  exact isInterior_of_strict_coordinates p hJ hJI hI

private theorem patch_eq_of_interior_of_closed {a b : AffinePatch h.val} {p : Vertex n}
    (ha : (a.polygon h.rhombusConcave).Interior (coordJ p) (coordI p))
    (hb : (b.polygon h.rhombusConcave).Closed (coordJ p) (coordI p)) :
    b = a := by
  have hA : ∀ x, x ∈ contactRegion h.val (triangleAffine h.val a.representative) ↔
      (a.polygon h.rhombusConcave).realClosed x := by
    simpa only [a.triangleAffine_representative] using a.mem_contactRegion_iff h.rhombusConcave
  have hB : vertexPoint p ∈ contactRegion h.val (triangleAffine h.val b.representative) := by
    rw [b.triangleAffine_representative, b.mem_contactRegion_iff h.rhombusConcave,
      HexagonalRegion.realClosed_vertexPoint]
    exact hb
  have hInt := vertexPoint_mem_interior_contactRegion_of_hexagonalInterior hA ha
  apply Subtype.ext
  simpa only [a.triangleAffine_representative, b.triangleAffine_representative] using
    triangleAffine_eq_of_mem_interior_contactRegion hInt hB

private theorem not_exposedAt_of_interior {H : HexagonalRegion}
    (M : Finset (Fin 6)) {j i : ℤ} (h : H.Interior j i) : ¬ H.ExposedAt (H.exposure M) j i := by
  intro he
  obtain ⟨k, _, _, hk⟩ := (HexagonalRegion.exposedAt_exposure_iff M j i).mp he
  simp only [HexagonalRegion.Interior] at h
  fin_cases k <;> simp [HexagonalRegion.OnSide] at hk <;> omega

private theorem not_exposedAt_of_strict_marked_side {H : HexagonalRegion}
    (M : Finset (Fin 6)) {k : Fin 6} (hk : k ∈ M) {j i : ℤ} (h : H.StrictSidePoint k j i) :
    ¬ H.ExposedAt (H.exposure M) j i := by
  intro he
  obtain ⟨l, _, hl, hOn⟩ := (HexagonalRegion.exposedAt_exposure_iff M j i).mp he
  by_cases heq : l = k
  · exact hl (heq ▸ hk)
  · exact h.2.2 l heq hOn

private theorem selectedVertices_nonempty (hReg : RegularBoundary (boundary h)) :
    M.selectedVertices.Nonempty := by
  obtain ⟨a, ha⟩ := M.hasMark
  obtain ⟨k, hk⟩ := ha
  have hBox := a.polygon_inside h.rhombusConcave
  have hTight := a.polygon_tight h.rhombusConcave
  obtain ⟨hJ, hI, hD⟩ := a.polygon_widths_pos h.rhombusConcave
  have hAgree q := (a.polygon_closed_iff h.rhombusConcave q).mp
  obtain ⟨p, _, hp⟩ := HexagonalRegion.exists_interior_vertex_on_long_side h hReg a.val
    hBox hTight hJ hI hD hAgree k (M.long a k hk)
  exact ⟨p, (M.mem_selectedVertices p).mpr ⟨a, ⟨k, hk⟩, Or.inr ⟨k, hk, hp⟩⟩⟩

private theorem selectedVertex_support (hReg : RegularBoundary (boundary h)) {p : Vertex n}
    (hp : p ∈ M.selectedVertices) :
    IsInterior p ∧ ∀ t, p ∈ triangleVertices t → t ∈ M.selectedTriangles := by
  obtain ⟨a, hA, hInt | ⟨k, hk, hStrict⟩⟩ := (M.mem_selectedVertices p).mp hp
  · have hBox := a.polygon_inside h.rhombusConcave
    simp only [HexagonalRegion.InsideTriangle] at hBox
    simp only [HexagonalRegion.Interior] at hInt
    refine ⟨isInterior_of_strict_coordinates p (by omega) (by omega) (by omega), ?_⟩
    intro t ht
    let b := AffinePatch.ofTriangle (f := h.val) t
    have hB : (b.polygon h.rhombusConcave).Closed (coordJ p) (coordI p) :=
      (b.polygon_of_triangle h.rhombusConcave t).mp rfl p ht
    have hEq : b = a := patch_eq_of_interior_of_closed hInt hB
    apply (M.mem_selectedTriangles t).mpr
    change (M.marks b).Nonempty
    rwa [hEq]
  · refine ⟨M.marked_point_interior hReg hk hStrict, ?_⟩
    obtain ⟨b, hb, hPair⟩ := M.paired a k hk
    intro t ht
    let c := AffinePatch.ofTriangle (f := h.val) t
    have hC : (c.polygon h.rhombusConcave).Closed (coordJ p) (coordI p) :=
      (c.polygon_of_triangle h.rhombusConcave t).mp rfl p ht
    apply (M.mem_selectedTriangles t).mpr
    change (M.marks c).Nonempty
    rcases (hPair p hStrict).2 c hC with he | he
    · rwa [he]
    · rw [he]
      exact ⟨_, hb⟩

private theorem exposureSpec_of_selected (a : AffinePatch h.val)
    (ha : (M.marks a).Nonempty) :
    let H := a.polygon h.rhombusConcave
    H.ExposureSpec (H.exposure (M.marks a)) (gridPointIn M.selectedVertices) := by
  let H := a.polygon h.rhombusConcave
  have hTight := a.polygon_tight h.rhombusConcave
  refine ⟨?_, ?_, HexagonalRegion.not_sharpExposedAt_of_covers hTight (M.marks a) (M.covers a ha)⟩
  · intro j i hClosed he
    rintro ⟨p, hp, rfl, rfl⟩
    obtain ⟨b, _, hInterior | ⟨k, hk, hStrict⟩⟩ := (M.mem_selectedVertices p).mp hp
    · have hEq : a = b := patch_eq_of_interior_of_closed hInterior hClosed
      subst b
      exact not_exposedAt_of_interior (M.marks a) hInterior he
    · obtain ⟨c, hc, hPair⟩ := M.paired b k hk
      obtain ⟨hStrict', hOnly⟩ := hPair p hStrict
      rcases hOnly a hClosed with heq | heq
      · subst b
        exact not_exposedAt_of_strict_marked_side (M.marks a) hk hStrict he
      · subst c
        exact not_exposedAt_of_strict_marked_side (M.marks a) hc hStrict' he
  · intro j i hClosed hNotSharp hOutside
    by_contra hNo
    obtain ⟨p, rfl, rfl⟩ := exists_vertex_of_polygon_closed (a.polygon_inside h.rhombusConcave) hClosed
    have hLoc := HexagonalRegion.interior_or_marked_strictSidePoint hTight
      (a.polygon_widths_pos h.rhombusConcave) (M.marks a) (M.separated a)
      hClosed hNotSharp hNo
    exact hOutside ⟨p, (M.mem_selectedVertices p).mpr ⟨a, ha, hLoc⟩, rfl, rfl⟩

/-- The marks specify an increasable set in any regular hive. -/
theorem increasable_selectedVertices (hReg : RegularBoundary (boundary h)) :
    Increasable h M.selectedVertices := by
  apply increasable_of_flatspace_union_exposures h M.selectedTriangles M.selectedVertices
    (M.selectedVertices_nonempty hReg) (fun _ hp => M.selectedVertex_support hReg hp)
  · intro r hr
    have hEq : AffinePatch.ofTriangle (f := h.val) (rhombusTriangles r).1 =
        AffinePatch.ofTriangle (f := h.val) (rhombusTriangles r).2 :=
      Subtype.ext ((triangleAffine_eq_iff_rhombusSlack_eq_zero h.val r).mpr hr)
    rw [M.mem_selectedTriangles, M.mem_selectedTriangles, hEq]
  · intro t ht
    let a := AffinePatch.ofTriangle (f := h.val) t
    let H := a.polygon h.rhombusConcave
    have ha := (M.mem_selectedTriangles t).mp ht
    refine ⟨H, H.exposure (M.marks a), M.exposureSpec_of_selected a ha, ?_⟩
    intro u hu p hp
    have hEq : AffinePatch.ofTriangle u = a :=
      Subtype.ext (triangleAffine_eq_of_sameFlatspace hu).symm
    exact (a.polygon_of_triangle h.rhombusConcave u).mp hEq p hp

end MarkedPatches

/-- A nonempty collection of long sides paired across their supporting
lines yields an increasable set in the regular hive. -/
theorem exists_increasable_of_marked_region (h : Hive n ℝ) (hReg : RegularBoundary (boundary h))
    (marks : AffinePatch h.val → Finset (Fin 6))
    (hLength : ∀ a k, k ∈ marks a → 2 ≤ (a.polygon h.rhombusConcave).sideLengths k)
    (hSeparated : ∀ a k, k ∈ marks a → k + 1 ∉ marks a)
    (hCovers : ∀ a, (marks a).Nonempty → (a.polygon h.rhombusConcave).sideLengths.Covers (marks a))
    (hNeighbors : ∀ a k, k ∈ marks a → ∃ b,
      AffinePatch.OppositeSide h.rhombusConcave a k b ∧ k + 3 ∈ marks b)
    (hMarked : ∃ a k, k ∈ marks a) :
    ∃ S : Finset (Vertex n), Increasable h S := by
  let M : MarkedPatches h :=
    { marks := marks
      hasMark := by
        obtain ⟨a, k, hk⟩ := hMarked
        exact ⟨a, k, hk⟩
      covers := hCovers
      separated := hSeparated
      long := hLength
      paired := by
        intro a k hk
        obtain ⟨b, hSide, hMarkedB⟩ := hNeighbors a k hk
        refine ⟨b, hMarkedB, fun p hp => ⟨?_, ?_⟩⟩
        · exact hp.transfer_of_reversed_corners (a.polygon_tight h.rhombusConcave)
            (b.polygon_tight h.rhombusConcave) (b.polygon_widths_pos h.rhombusConcave)
            hSide.first_eq hSide.last_eq
        · intro c hc
          obtain ⟨hkPos, r, s, hr, hs, hrs, hPoint⟩ :=
            hp.pos_length_and_exists_convexCombo (a.polygon_tight h.rhombusConcave)
          apply AffinePatch.active_eq_or_eq_of_oppositeSide hSide hkPos hr hs hrs
          have hActive : vertexPoint p ∈ contactRegion h.val c.val :=
            (c.mem_contactRegion_iff h.rhombusConcave (vertexPoint p)).mpr
              (((c.polygon h.rhombusConcave).realClosed_vertexPoint p).mpr hc)
          rw [hPoint, intPoint_coordVertex]
          exact hActive }
  exact ⟨M.selectedVertices, M.increasable_selectedVertices hReg⟩

end QtSelection.LR.Hive.Saturation
