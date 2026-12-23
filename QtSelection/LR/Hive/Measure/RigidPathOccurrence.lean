import QtSelection.LR.Hive.Saturation.Flatspace

/-!
# Perturbation by vertex occurrences in a hive

An interior path may visit a vertex more than once. Lower its label in
proportion to the number of visits. At a tight rhombus, an injection from
visits at obtuse corners to visits at acute corners preserves concavity.
-/

namespace QtSelection.LR.Hive.Measure

open Cone Saturation

variable {n : ℕ}

/-- Each occurrence of an obtuse corner can be assigned a distinct
occurrence of an acute corner of the same rhombus. -/
def RhombusOccurrenceInjection {ι : Type*} (pos : ι → Vertex n) (r : RhombusIndex n) : Prop :=
  Nonempty ({i : ι // pos i = (rhombusSharedVertices r).1 ∨ pos i = (rhombusSharedVertices r).2} ↪
    {i : ι // pos i = (rhombusOppositeVertices r).1 ∨ pos i = (rhombusOppositeVertices r).2})

private theorem sharedVertices_ne (r : RhombusIndex n) :
    (rhombusSharedVertices r).1 ≠ (rhombusSharedVertices r).2 := by
  rcases r with (⟨⟨j,i⟩,hji⟩ | (⟨⟨j,i⟩,hji⟩ | ⟨⟨⟨j,i⟩,hji⟩,hi⟩)) <;> intro he
  · have h := congrArg (fun p : Vertex n ↦ p.val.1.val) he
    change j.val = j.val + 1 at h
    omega
  · have h := congrArg (fun p : Vertex n ↦ p.val.2.val) he
    change i.val = i.val + 1 at h
    omega
  · have h := congrArg (fun p : Vertex n ↦ p.val.1.val) he
    change j.val = j.val + 1 at h
    omega

private theorem oppositeVertices_ne (r : RhombusIndex n) :
    (rhombusOppositeVertices r).1 ≠ (rhombusOppositeVertices r).2 := by
  rcases r with (⟨⟨j,i⟩,hji⟩ | (⟨⟨j,i⟩,hji⟩ | ⟨⟨⟨j,i⟩,hji⟩,hi⟩)) <;> intro he <;>
    have h := congrArg (fun p : Vertex n ↦ p.val.1.val) he
  · change j.val = j.val + 1 at h
    omega
  · change j.val + 1 + 1 = j.val at h
    omega
  · change j.val = j.val + 1 at h
    omega

/-- Occurrence injections on all tight rhombi force a second real hive
with the same boundary whenever the collection of interior visits is nonempty. -/
theorem exists_second_realHive_of_rhombusOccurrenceInjections {h : Hive n ℝ}
    {ι : Type*} [Fintype ι] [Nonempty ι] (pos : ι → Vertex n)
    (hInterior : ∀ i, IsInterior (pos i))
    (hInject : ∀ r, rhombusSlack r h.val = 0 → RhombusOccurrenceInjection pos r) :
    ∃ g : Fibre (boundary h), g ≠ ⟨h, rfl⟩ := by
  classical
  let count (p : Vertex n) := (Finset.univ.filter fun i ↦ pos i = p).card
  let v (p : Vertex n) : ℝ := -(count p : ℝ)
  have v_zero (p : Vertex n) (hp : ¬ IsInterior p) : v p = 0 := by
    have hEmpty : Finset.univ.filter (fun i ↦ pos i = p) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ hp (hi ▸ hInterior i)
    simp only [v, count, hEmpty, Finset.card_empty, Nat.cast_zero, neg_zero]
  have v_left (i : Fin (n + 1)) : v (Vertex.left n i) = 0 :=
    v_zero _ fun hp ↦ hp.1 rfl
  have v_right (i : Fin (n + 1)) : v (Vertex.right n i) = 0 :=
    v_zero _ fun hp ↦ hp.2.2 rfl
  have v_diagonal (i : Fin (n + 1)) : v (Vertex.diagonal n i) = 0 :=
    v_zero _ fun hp ↦ (lt_irrefl i) hp.2.1
  have hBoundary : boundaryLinearMap n v = 0 := by
    ext i <;> simp [boundaryLinearMap, boundaryMap, v_left, v_right, v_diagonal]
  have count_pair (a b : Vertex n) (hab : a ≠ b) :
      Fintype.card {i : ι // pos i = a ∨ pos i = b} = count a + count b := by
    rw [Fintype.card_subtype, Finset.filter_or, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun i ha hb ↦ hab
      ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have hTight (r : RhombusIndex n) (hr : rhombusSlack r h.val = 0) : 0 ≤ rhombusSlack r v := by
    obtain ⟨f⟩ := hInject r hr
    have hCard := Fintype.card_le_of_injective f f.injective
    rw [count_pair _ _ (sharedVertices_ne r), count_pair _ _ (oppositeVertices_ne r)] at hCard
    have hReal : (count (rhombusSharedVertices r).1 : ℝ) + count (rhombusSharedVertices r).2 ≤
        (count (rhombusOppositeVertices r).1 : ℝ) + count (rhombusOppositeVertices r).2 := by
      exact_mod_cast hCard
    rw [rhombusSlack_eq_cornerLabels]
    dsimp only [v]
    linarith only [hReal]
  obtain ⟨ε, hε, g, hg⟩ := (exists_positiveStep_iff h v (v_left 0) hBoundary).mpr hTight
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hCount : 0 < count (pos i) := Finset.card_pos.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hChange : v (pos i) < 0 := neg_neg_of_pos (by exact_mod_cast hCount)
  refine ⟨g, fun he ↦ ?_⟩
  have hAt := congrFun hg (pos i)
  rw [he] at hAt
  change h.val (pos i) = h.val (pos i) + ε * v (pos i) at hAt
  exact (mul_neg_of_pos_of_neg hε hChange).ne (add_left_cancel (hAt.symm.trans (add_zero _).symm))

/-- A real hive with singleton boundary fibre excludes any nonempty
collection of interior visits satisfying the tight-rhombus injections. -/
theorem not_rhombusOccurrenceInjections_of_subsingleton_fibre {h : Hive n ℝ}
    (hu : Subsingleton (Fibre (boundary h))) {ι : Type*} [Fintype ι] [Nonempty ι]
    (pos : ι → Vertex n) (hInterior : ∀ i, IsInterior (pos i)) :
    ¬ ∀ r, rhombusSlack r h.val = 0 → RhombusOccurrenceInjection pos r := by
  intro hInject
  obtain ⟨g, hg⟩ := exists_second_realHive_of_rhombusOccurrenceInjections pos hInterior hInject
  exact hg (hu.elim _ _)

end QtSelection.LR.Hive.Measure
