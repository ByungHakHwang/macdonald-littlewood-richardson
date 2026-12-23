import QtSelection.LR.Hive.Saturation

/-!
# Real fibre uniqueness and multiplicity at every dilation

A real fibre is a singleton precisely when each positive dilation of its
integral boundary has multiplicity one. One direction uses denominator
clearing and the other divides the labels of a dilated integer hive.
-/

namespace QtSelection.LR.Hive.Fulton

variable {n : ℕ}

/-- Uniqueness in the real fibre implies uniqueness at every positive
integral dilation. -/
theorem subsingleton_dilated_integerFibre {b : HiveBoundary n ℤ}
    (hReal : Subsingleton (Fibre (realBoundary b))) {d : ℕ} (hd : 0 < d) :
    Subsingleton (Fibre (d • b)) :=
  ⟨fun g h ↦ Saturation.scaledIntegerFibreToReal_injective hd
    (hReal.elim (Saturation.scaledIntegerFibreToReal hd g) (Saturation.scaledIntegerFibreToReal hd h))⟩

/-- A nonempty singleton real fibre has integer multiplicity one at every
positive dilation. -/
theorem count_dilation_eq_one_of_unique_realFibre {b : HiveBoundary n ℤ}
    (hReal : Nonempty (Fibre (realBoundary b))) (hUnique : Subsingleton (Fibre (realBoundary b)))
    {d : ℕ} (hd : 0 < d) : count (d • b) = 1 := by
  rw [count_eq_natCard, Nat.card_eq_one_iff_unique]
  refine ⟨subsingleton_dilated_integerFibre hUnique hd, ?_⟩
  exact (Saturation.nonempty_integerFibre_scaled_iff b hd).mpr
    (Saturation.nonempty_integerFibre_of_realFibre hReal)

/-- The normalized real hive with this boundary is unique exactly when
every positive integral dilation has a single integer hive. -/
theorem existsUnique_realHive_iff_count_dilations_eq_one (b : HiveBoundary n ℤ) :
    (∃! h : Hive n ℝ, boundary h = realBoundary b) ↔ ∀ d : ℕ, 0 < d → count (d • b) = 1 := by
  constructor
  · rintro ⟨h, hh, hUnique⟩ d hd
    apply count_dilation_eq_one_of_unique_realFibre ⟨⟨h, hh⟩⟩ _ hd
    exact ⟨fun g g' ↦ Subtype.ext ((hUnique g.val g.property).trans (hUnique g'.val g'.property).symm)⟩
  · intro h
    apply existsUnique_real_hive_of_integral_stretches b
    · have hBase := h 1 Nat.one_pos
      rw [one_nsmul, count_eq_natCard, Nat.card_eq_one_iff_unique] at hBase
      exact hBase.2
    · intro d hd
      have hDilated := h d hd
      rw [count_eq_natCard, Nat.card_eq_one_iff_unique] at hDilated
      exact hDilated.1

end QtSelection.LR.Hive.Fulton

namespace QtSelection.LR

end QtSelection.LR
