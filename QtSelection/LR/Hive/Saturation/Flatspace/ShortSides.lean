import QtSelection.LR.Hive.Saturation.Flatspace.ContactSlabs
import QtSelection.LR.Hive.Saturation.Flatspace.SmallTiles

/-!
# Short-sided flatspaces

Two distinct tight rhombi incident to a unit triangle widen its flatspace in
two coordinate directions. If every side has length at most one, this forces
a proper hexagon. Lifting its interior gives a feasible increasing direction.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

private def triangleBase : UnitTriangle n → ℕ × ℕ
  | .inl p => (p.val.1.val, p.val.2.val)
  | .inr p => (p.val.1.val, p.val.2.val)

private theorem width_of_rhombus (H : HexagonalRegion) (r : RhombusIndex n)
    (hLeft : ∀ p ∈ triangleVertices (rhombusTriangles r).1, H.Closed (coordJ p) (coordI p))
    (hRight : ∀ p ∈ triangleVertices (rhombusTriangles r).2, H.Closed (coordJ p) (coordI p)) :
    match r with
    | .inl _ => H.minD + 2 ≤ H.maxD
    | .inr (.inl _) => H.minJ + 2 ≤ H.maxJ
    | .inr (.inr _) => H.minI + 2 ≤ H.maxI := by
  rcases r with ⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hi⟩)
  · have hOF := hLeft _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..) :
      (rhombusOppositeVertices (.inl ⟨(j, i), hji⟩)).1 ∈ _)
    have hOL := hRight _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..) :
      (rhombusOppositeVertices (.inl ⟨(j, i), hji⟩)).2 ∈ _)
    change H.Closed (j : ℕ) ((i : ℕ) + 1 : ℕ) at hOF
    change H.Closed ((j : ℕ) + 1 : ℕ) (i : ℕ) at hOL
    simp only [HexagonalRegion.Closed, Nat.cast_add, Nat.cast_one] at hOF hOL
    dsimp
    omega
  · let r : RhombusIndex n := .inr (.inl ⟨(j, i), hji⟩)
    have hOF := hLeft _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) :
      (rhombusOppositeVertices r).1 ∈ _)
    have hOL := hRight _ (Finset.mem_insert_self .. : (rhombusOppositeVertices r).2 ∈ _)
    change H.Closed ((j : ℕ) + 2 : ℕ) ((i : ℕ) + 1 : ℕ) at hOF
    change H.Closed (j : ℕ) (i : ℕ) at hOL
    simp only [HexagonalRegion.Closed, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hOF
    unfold HexagonalRegion.Closed at hOL
    dsimp
    omega
  · let r : RhombusIndex n := .inr (.inr ⟨⟨(j, i), hji⟩, hi⟩)
    have hOF := hLeft _ (Finset.mem_insert_self .. : (rhombusOppositeVertices r).1 ∈ _)
    have hOL := hRight _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) :
      (rhombusOppositeVertices r).2 ∈ _)
    change H.Closed (j : ℕ) (i : ℕ) at hOF
    change H.Closed ((j : ℕ) + 1 : ℕ) ((i : ℕ) + 2 : ℕ) at hOL
    unfold HexagonalRegion.Closed at hOF
    simp only [HexagonalRegion.Closed, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hOL
    dsimp
    omega

private theorem eq_or_two_wide (H : HexagonalRegion) (r s : RhombusIndex n)
    (hR : ∀ u ∈ ({(rhombusTriangles r).1, (rhombusTriangles r).2} : Finset (UnitTriangle n)),
      ∀ p ∈ triangleVertices u, H.Closed (coordJ p) (coordI p))
    (hS : ∀ u ∈ ({(rhombusTriangles s).1, (rhombusTriangles s).2} : Finset (UnitTriangle n)),
      ∀ p ∈ triangleVertices u, H.Closed (coordJ p) (coordI p))
    (hShare : (rhombusTriangles r).1 = (rhombusTriangles s).1 ∨
      (rhombusTriangles r).2 = (rhombusTriangles s).2) :
    r = s ∨
      (H.minJ + 2 ≤ H.maxJ ∧ H.minI + 2 ≤ H.maxI) ∨
      (H.minJ + 2 ≤ H.maxJ ∧ H.minD + 2 ≤ H.maxD) ∨
      (H.minI + 2 ≤ H.maxI ∧ H.minD + 2 ≤ H.maxD) := by
  have hWR := width_of_rhombus H r (hR _ (by simp)) (hR _ (by simp))
  have hWS := width_of_rhombus H s (hS _ (by simp)) (hS _ (by simp))
  rcases r with ⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hi⟩) <;>
    rcases s with ⟨⟨j', i'⟩, hji'⟩ | (⟨⟨j', i'⟩, hji'⟩ | ⟨⟨⟨j', i'⟩, hji'⟩,hi'⟩)
  all_goals
    first
    | exact Or.inr (Or.inl ⟨hWR, hWS⟩)
    | exact Or.inr (Or.inl ⟨hWS, hWR⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨hWR, hWS⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨hWS, hWR⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨hWR, hWS⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨hWS, hWR⟩))
    | left
      rcases hShare with hs | hs <;>
        have hBase := congrArg triangleBase hs <;>
        simp [triangleBase, rhombusTriangles] at hBase <;>
        have hj : j = j' := Fin.ext (by omega) <;>
        have hi : i = i' := Fin.ext (by omega) <;>
        subst j' <;> subst i' <;> rfl

/-- If the sides of every flatspace have length at most one, a hive without
increasable sets is tiled by single triangles and single rhombi. -/
theorem smallTiles_of_no_increasable_of_short_sides (h : Hive n ℝ)
    (hNo : ∀ S : Finset (Vertex n), ¬ Increasable h S)
    (hShort : ∀ t : UnitTriangle n, ∃ H : HexagonalRegion,
      H.InsideTriangle n ∧ H.TightBounds ∧
      (∀ u, triangleAffine h.val u = triangleAffine h.val t ↔
        ∀ p ∈ triangleVertices u, H.Closed (coordJ p) (coordI p)) ∧
      ∀ k, H.sideLengths k ≤ 1) : SmallTiles h.val := by
  intro t r s hr hs hrt hst
  obtain ⟨H, hBox, hTight, hFlat, hShort⟩ := hShort t
  have hClosed (q : RhombusIndex n) (hq : rhombusSlack q h.val = 0) (hqt : IncidentRhombus t q) :
      ∀ u ∈ ({(rhombusTriangles q).1, (rhombusTriangles q).2} : Finset (UnitTriangle n)),
        ∀ p ∈ triangleVertices u, H.Closed (coordJ p) (coordI p) := by
    have hPair := (triangleAffine_eq_iff_rhombusSlack_eq_zero h.val q).mpr hq
    have hLeft : triangleAffine h.val (rhombusTriangles q).1 = triangleAffine h.val t :=
      hqt.elim (congrArg (triangleAffine h.val)) fun heq ↦ hPair.trans (congrArg (triangleAffine h.val) heq)
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact (hFlat _).mp hLeft
    · exact (hFlat _).mp (hPair.symm.trans hLeft)
  have hShare : (rhombusTriangles r).1 = (rhombusTriangles s).1 ∨
      (rhombusTriangles r).2 = (rhombusTriangles s).2 := by
    rcases t with (p | p)
    · exact Or.inl ((left_eq_of_incident_up hrt).trans (left_eq_of_incident_up hst).symm)
    · exact Or.inr ((right_eq_of_incident_down hrt).trans (right_eq_of_incident_down hst).symm)
  rcases eq_or_two_wide H r s (hClosed r hr hrt) (hClosed s hs hst) hShare with hEq | hWide
  · exact hEq
  · have hUnit := H.all_sideLengths_eq_one_of_two_wide hTight hShort hWide
    have hBlunt := (H.isBlunt_iff_sideLengths_pos hTight).mpr fun k ↦ by simp [hUnit k]
    have hInc := increasable_of_hexagonal_region h H hBlunt hBox
      (fun u ↦ triangleAffine h.val u = triangleAffine h.val t) hFlat fun q hq ↦ by
        rw [(triangleAffine_eq_iff_rhombusSlack_eq_zero h.val q).mpr hq]
    exact (hNo _ hInc).elim

end QtSelection.LR.Hive.Saturation
