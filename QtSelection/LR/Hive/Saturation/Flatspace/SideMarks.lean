import QtSelection.LR.Hive.Saturation.Flatspace.PolygonSides

/-!
# Marking maximum length sides

For a fixed motion direction and a transverse maximum side, triangles and
parallelograms continue through a second maximum side. The other polygon
shapes need only the first side. Every sharp corner then meets a marked
side, and the two marked sides of a polygon are never consecutive.
-/

namespace QtSelection.LR.Hive.Saturation.SideLengths

/-- Moving in direction `d` crosses side `k` from outside to inside. -/
abbrev Enters (d k : Fin 6) : Prop := d = k + 1 ∨ d = k + 2

/-- Moving in direction `d` crosses side `k` from inside to outside. -/
abbrev Leaves (d k : Fin 6) : Prop := d = k + 4 ∨ d = k + 5

/-- The moving direction crosses the side rather than following it. -/
abbrev Transverse (d k : Fin 6) : Prop := Enters d k ∨ Leaves d k

/-- The two sides have opposite crossing directions for the motion. -/
abbrev OppositeCrossing (d k l : Fin 6) : Prop :=
  (Enters d k ∧ Leaves d l) ∨ (Leaves d k ∧ Enters d l)

/-- A chosen side covers a sharp corner if it borders its missing direction. -/
abbrev Adjoins (k s : Fin 6) : Prop := k = s - 1 ∨ k = s + 1

theorem enters_opposite_iff_leaves : ∀ d k : Fin 6, Enters d (k + 3) ↔ Leaves d k := by decide

theorem leaves_opposite_iff_enters : ∀ d k : Fin 6, Leaves d (k + 3) ↔ Enters d k := by decide

theorem not_enters_and_leaves : ∀ d k : Fin 6, ¬ (Enters d k ∧ Leaves d k) := by decide

private abbrev EvenDirection (k : Fin 6) : Prop := k.val % 2 = 0

private def triangleMate (d k : Fin 6) : Fin 6 :=
  if Transverse d (k + 2) then k + 2 else k + 4

private theorem triangleMate_offset (d k : Fin 6) :
    triangleMate d k = k + 2 ∨ triangleMate d k = k + 4 := by
  unfold triangleMate
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem triangleMate_crossing : ∀ d k : Fin 6, Transverse d k →
    OppositeCrossing d k (triangleMate d k) := by decide

private theorem triangleMate_involution : ∀ d k : Fin 6, Transverse d k →
    triangleMate d (triangleMate d k) = k := by decide

private theorem opposite_crossing : ∀ d k : Fin 6, Transverse d k →
    OppositeCrossing d k (k + 3) := by decide

theorem opposite_involution : ∀ k : Fin 6, k + 3 + 3 = k := by decide

private theorem evenDirection_of_offset : ∀ k l : Fin 6,
    l = k + 2 ∨ l = k + 4 → (EvenDirection l ↔ EvenDirection k) := by decide

private theorem triangle_pair_covers : ∀ k l s : Fin 6, l = k + 2 ∨ l = k + 4 →
    (EvenDirection k ↔ ¬ EvenDirection s) → Adjoins k s ∨ Adjoins l s := by decide

private theorem opposite_pair_covers : ∀ k s : Fin 6, s ≠ k → s ≠ k + 3 →
    Adjoins k s ∨ Adjoins (k + 3) s := by decide

private theorem nonconsecutive_of_offset : ∀ k l : Fin 6,
    l = k + 2 ∨ l = k + 3 ∨ l = k + 4 → l ≠ k ∧ l ≠ k + 1 ∧ k ≠ l + 1 := by decide

private theorem alternating_values {w : SideLengths} (hw : w.Closed) (ht : w.HasAlternatingMissing) :
    (∀ k, w k = if EvenDirection k then 0 else w 1) ∨
      (∀ k, w k = if EvenDirection k then w 0 else 0) := by
  rcases hw with ⟨hJ, hI⟩
  rcases ht with ⟨h₀, h₂, h₄⟩ | ⟨h₁, h₃, h₅⟩
  · left
    intro k
    fin_cases k <;> norm_num [EvenDirection] <;> omega
  · right
    intro k
    fin_cases k <;> norm_num [EvenDirection] <;> omega

private theorem alternating_mates {w : SideLengths} (hw : w.Closed) (ht : w.HasAlternatingMissing)
    {k l : Fin 6} (hk : 0 < w k) (hl : l = k + 2 ∨ l = k + 4) :
    w l = w k ∧ ∀ s, w s = 0 → Adjoins k s ∨ Adjoins l s := by
  have hp := evenDirection_of_offset k l hl
  rcases alternating_values hw ht with h | h
  · have hkOdd : ¬ EvenDirection k := by
      intro hkEven
      rw [h k, ite_eq_left hkEven] at hk
      exact (Nat.lt_irrefl _) hk
    have hlOdd : ¬ EvenDirection l := fun h' ↦ hkOdd (hp.mp h')
    have hMain : w k = w 1 := (h k).trans (ite_eq_right hkOdd)
    refine ⟨(h l).trans ((ite_eq_right hlOdd).trans hMain.symm), fun s hs ↦ ?_⟩
    have hsEven : EvenDirection s := by
      by_contra hne
      rw [h s, ite_eq_right hne, ← hMain] at hs
      exact (Nat.ne_of_gt hk) hs
    exact triangle_pair_covers k l s hl (iff_of_false hkOdd (not_not_intro hsEven))
  · have hkEven : EvenDirection k := by
      by_contra hkOdd
      rw [h k, ite_eq_right hkOdd] at hk
      exact (Nat.lt_irrefl _) hk
    have hlEven : EvenDirection l := hp.mpr hkEven
    have hMain : w k = w 0 := (h k).trans (ite_eq_left hkEven)
    refine ⟨(h l).trans ((ite_eq_left hlEven).trans hMain.symm), fun s hs ↦ ?_⟩
    have hsOdd : ¬ EvenDirection s := by
      intro hsEven
      rw [h s, ite_eq_left hsEven, ← hMain] at hs
      exact (Nat.ne_of_gt hk) hs
    exact triangle_pair_covers k l s hl (iff_of_true hkEven hsOdd)

private theorem opposite_values {w : SideLengths} (hw : w.Closed) (hp : w.HasOppositeMissing) :
    ∀ k : Fin 6, w (k + 3) = w k := by
  rcases hw with ⟨hJ, hI⟩
  rcases hp with ⟨h₀, h₃⟩ | ⟨h₁, h₄⟩ | ⟨h₂, h₅⟩ <;>
    intro k <;> fin_cases k <;> norm_num [Fin.add_def] <;> omega

/-- The additional marked side, if the polygon has a continuation. -/
noncomputable def sweepMate (w : SideLengths) (d k : Fin 6) : Option (Fin 6) := by
  classical
  exact if w.HasAlternatingMissing then some (triangleMate d k)
    else if w.HasOppositeMissing then some (k + 3) else none

/-- The marked side and its continuation, when there is one. -/
noncomputable def markedSides (w : SideLengths) (d k : Fin 6) : Finset (Fin 6) :=
  insert k (sweepMate w d k).toFinset

@[simp] theorem mem_markedSides_iff {w : SideLengths} {d k l : Fin 6} :
    l ∈ w.markedSides d k ↔ l = k ∨ w.sweepMate d k = some l := by
  simp [markedSides, Option.mem_def]

@[simp] theorem start_mem_markedSides (w : SideLengths) (d k : Fin 6) :
    k ∈ w.markedSides d k := by
  simp [markedSides]

theorem sweepMate_spec {w : SideLengths} (hw : w.Closed) {d k l : Fin 6}
    (hk : 0 < w k) (hTrans : Transverse d k) (hMate : w.sweepMate d k = some l) :
    w l = w k ∧ OppositeCrossing d k l ∧ l ≠ k ∧ l ≠ k + 1 ∧ k ≠ l + 1 := by
  classical
  unfold sweepMate at hMate
  split_ifs at hMate with ht hp
  · obtain rfl := Option.some.inj hMate.symm
    have hOffset := triangleMate_offset d k
    refine ⟨(alternating_mates hw ht hk hOffset).1, triangleMate_crossing d k hTrans, ?_⟩
    exact nonconsecutive_of_offset k _ (hOffset.imp_right Or.inr)
  · obtain rfl := Option.some.inj hMate.symm
    exact ⟨opposite_values hw hp k, opposite_crossing d k hTrans,
      nonconsecutive_of_offset k _ (Or.inr (Or.inl rfl))⟩

/-- In a continuing flatspace, either starting side produces the same pair. -/
theorem sweepMate_reverse {w : SideLengths} {d k l : Fin 6} (hTrans : Transverse d k)
    (hMate : w.sweepMate d k = some l) : w.sweepMate d l = some k := by
  classical
  unfold sweepMate at *
  split_ifs at hMate with ht hp
  · obtain rfl := Option.some.inj hMate.symm
    rw [ite_eq_left ht, triangleMate_involution d k hTrans]
  · obtain rfl := Option.some.inj hMate.symm
    rw [ite_eq_right ht, ite_eq_left hp, opposite_involution k]

/-- Each sharp corner of a flatspace meets a marked maximum side. -/
theorem exists_marked_cover {w : SideLengths} (hw : w.Closed) {d k s : Fin 6}
    (hk : 0 < w k) (hMax : ∀ j, w j ≤ w k) (hs : w s = 0) :
    ∃ l ∈ w.markedSides d k, w l = w k ∧ Adjoins l s := by
  classical
  have hStart : Adjoins k s → ∃ l ∈ w.markedSides d k, w l = w k ∧ Adjoins l s :=
    fun h ↦ ⟨k, start_mem_markedSides w d k, rfl, h⟩
  have hOther {l : Fin 6} (hm : w.sweepMate d k = some l)
      (hl : w l = w k) (h : Adjoins l s) :
      ∃ l ∈ w.markedSides d k, w l = w k ∧ Adjoins l s :=
    ⟨l, by simp [markedSides, hm], hl, h⟩
  by_cases ht : w.HasAlternatingMissing
  · obtain ⟨hl, h⟩ := alternating_mates hw ht hk (triangleMate_offset d k)
    exact (h s hs).elim hStart (hOther (by simp [sweepMate, ht]) hl)
  · by_cases hp : w.HasOppositeMissing
    · have hl := opposite_values hw hp k
      have hsk : s ≠ k := fun he ↦ (Nat.ne_of_gt hk) (he ▸ hs)
      have hsl : s ≠ k + 3 := fun he ↦ (Nat.ne_of_gt (hl.symm ▸ hk)) (he ▸ hs)
      exact (opposite_pair_covers k s hsk hsl).elim hStart
        (hOther (by simp [sweepMate, ht, hp]) hl)
    · exact hStart (longest_adjoins_every_missing w hw ht hp s k hs hMax)

end QtSelection.LR.Hive.Saturation.SideLengths
