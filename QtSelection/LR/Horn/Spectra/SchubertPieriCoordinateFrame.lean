import QtSelection.LR.Horn.Spectra.SchubertPieriPencil
import QtSelection.LR.Horn.Spectra.SchubertCoordinateSubspace

/-!
# Reading the restricted coordinate tail flag

The chosen coordinates of a coordinate subspace inherit their increasing
order. The cut in that restricted flag is the number of chosen coordinates
before the ambient cut.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n : ℕ}

/-- The number of surviving coordinates below an ambient cut. -/
def pieriCoordinateCut (S : Finset (Fin n)) (a : ℕ) : ℕ :=
  (S.filter fun i ↦ i.val < a).card

/-- Read the coordinates of the basis of a supported subspace in their
increasing order. -/
def pieriCoordinateFrame (S : Finset (Fin n)) :
    flagCoordinateSubspace S ≃ₗ[ℂ] (Fin S.card → ℂ) :=
  (flagCoordinateSubspaceEquiv S).trans
    (LinearEquiv.piCongrLeft' ℂ (fun _ : S ↦ ℂ) (S.orderIsoOfFin rfl).toEquiv.symm)

theorem pieriCoordinateFrame_apply (S : Finset (Fin n))
    (v : flagCoordinateSubspace S) (i : Fin S.card) :
    pieriCoordinateFrame S v i = v.val (position S i) := rfl

private theorem val_lt_pieriCoordinateCut_iff (S : Finset (Fin n)) (a : ℕ) (i : Fin S.card) :
    i.val < pieriCoordinateCut S a ↔ (position S i).val < a := by
  constructor
  · intro h
    by_contra! hPos
    have hSub : S.filter (fun j ↦ j.val < a) ⊆ S.filter (fun j ↦ j < position S i) := by
      intro j hj
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hj₁, hj₂.trans_le hPos⟩
    have hLe := Finset.card_le_card hSub
    rw [card_filter_lt_position] at hLe
    exact h.not_ge hLe
  · intro h
    have hSub : insert (position S i) (S.filter (fun j ↦ j < position S i)) ⊆
        S.filter (fun j ↦ j.val < a) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with he | hm
      · subst j
        exact Finset.mem_filter.mpr ⟨position_mem S i, h⟩
      · obtain ⟨hj₁, hj₂⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨hj₁, (show j.val < (position S i).val from hj₂).trans h⟩
    have hRank := Finset.card_le_card hSub
    rw [Finset.card_insert_of_notMem (by simp), card_filter_lt_position] at hRank
    exact hRank

/-- The ambient coordinate tail pulled back to a supported subspace is
exactly the tail at its inherited cut. -/
theorem comap_pieriTail_eq_restricted_coordinate_cut (S : Finset (Fin n)) (a : ℕ) :
    (pieriTail ℂ n a).comap (flagCoordinateSubspace S).subtype =
      (pieriTail ℂ S.card (pieriCoordinateCut S a)).comap (pieriCoordinateFrame S).toLinearMap := by
  ext v
  change v.val ∈ pieriTail ℂ n a ↔ pieriCoordinateFrame S v ∈ pieriTail ℂ S.card (pieriCoordinateCut S a)
  rw [mem_pieriTail, mem_pieriTail]
  constructor
  · intro h i hi
    rw [pieriCoordinateFrame_apply]
    exact h _ ((val_lt_pieriCoordinateCut_iff S a i).mp hi)
  · intro h j hj
    by_cases hS : j ∈ S
    · let i := (S.orderIsoOfFin rfl).symm ⟨j, hS⟩
      have he : position S i = j :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨j, hS⟩)
      have hi : i.val < pieriCoordinateCut S a :=
        (val_lt_pieriCoordinateCut_iff S a i).mpr (he.symm ▸ hj)
      have hz := h i hi
      rwa [pieriCoordinateFrame_apply, he] at hz
    · exact (mem_flagCoordinateSubspace S v.val).mp v.property j hS

/-- At a surviving coordinate the restricted cut increases by one. -/
theorem pieriCoordinateCut_succ_of_mem (S : Finset (Fin n)) {i : Fin n} (hi : i ∈ S) :
    pieriCoordinateCut S (i.val+1) = pieriCoordinateCut S i.val + 1 := by
  have hSet : S.filter (fun j ↦ j.val < i.val+1) =
      insert i (S.filter (fun j ↦ j.val < i.val)) := by
    ext j
    constructor
    · rintro h
      obtain ⟨hj, hjlt⟩ := Finset.mem_filter.mp h
      by_cases hlt : j.val < i.val
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hj, hlt⟩))
      · have he : j = i := Fin.ext (by omega)
        exact Finset.mem_insert.mpr (Or.inl he)
    · intro h
      rcases Finset.mem_insert.mp h with he | hmem
      · subst j
        exact Finset.mem_filter.mpr ⟨hi, Nat.lt_succ_self _⟩
      · obtain ⟨hj, hjlt⟩ := Finset.mem_filter.mp hmem
        exact Finset.mem_filter.mpr ⟨hj, hjlt.trans (Nat.lt_succ_self _)⟩
  rw [pieriCoordinateCut, hSet, Finset.card_insert_of_notMem (by simp)]
  rfl

end QtSelection.LR.Horn
