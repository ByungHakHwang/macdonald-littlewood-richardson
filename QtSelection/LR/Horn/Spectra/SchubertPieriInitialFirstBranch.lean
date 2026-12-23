import QtSelection.LR.Horn.Spectra.SchubertPieriInitialSupport

/-!
# The first-index branch of the initial Pieri specialization

When the omitted rows fill the interval between the first pivot and
the hard shifted bound, the relative line condition is the hard bound
itself. A shift past the ambient dimension gives an empty branch.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n r : ℕ}

/-- If all deleted coordinates lie below (c), and all rows from
the earlier cut up to (c) are deleted, the supported tail is the
unrestricted tail at (c). This also covers cuts beyond the ambient
dimension. -/
theorem pieriTail_inf_coordinateComplement_eq_tail_of_cut (D : Finset (Fin n)) {b c : ℕ} (hbc : b ≤ c)
    (hGone : ∀ i : Fin n, b ≤ i.val → i.val < c → i ∈ D)
    (hBelow : ∀ i ∈ D, i.val < c) :
    pieriTail ℂ n b ⊓ flagCoordinateSubspace Dᶜ = pieriTail ℂ n c := by
  ext x
  change (x ∈ pieriTail ℂ n b ∧ x ∈ flagCoordinateSubspace Dᶜ) ↔ x ∈ pieriTail ℂ n c
  rw [mem_pieriTail ℂ, mem_pieriTail ℂ, mem_flagCoordinateSubspace]
  constructor
  · rintro ⟨hx,hD⟩ i hi
    by_cases hib : i.val < b
    · exact hx i hib
    · exact hD i (Finset.notMem_compl.mpr (hGone i (Nat.le_of_not_gt hib) hi))
  · intro hx
    refine ⟨fun i hi ↦ hx i (hi.trans_le hbc), fun i hi ↦ hx i ?_⟩
    exact hBelow i (Finset.notMem_compl.mp hi)

/-- At the first position the one-dimensional rank bound at the hard
shift implies the old rank bound, and is the remaining line condition. -/
theorem pieri_initial_firstBranch_iff_hardShift {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (F : ℕ → Submodule K E) (hF : Antitone F) (a : Fin r → ℕ)
    (z : Fin r) (hz : z.val = 0) (c : ℕ) (hc : a z+1 ≤ c) (W M : Submodule K E)
    (hTail : F (a z+1) ⊓ M = F c) :
    ((∀ i : Fin r, i.val+1 ≤ Module.finrank K ↥(W ⊓ F (pieriIncrement a z i))) ∧
      (W ⊓ F (a z+1)) ⊓ M ≠ ⊥) ↔
        ∀ i : Fin r, i.val+1 ≤ Module.finrank K ↥(W ⊓ F (if i = z then c else a i)) := by
  rw [inf_assoc, hTail]
  have hPos : W ⊓ F c ≠ ⊥ ↔ 1 ≤ Module.finrank K ↥(W ⊓ F c) :=
    (not_congr Submodule.finrank_eq_zero).symm.trans Nat.one_le_iff_ne_zero.symm
  rw [hPos]
  constructor
  · rintro ⟨hRank,hLine⟩ i
    by_cases hi : i = z
    · subst i
      rw [ite_eq_left rfl,hz,zero_add]
      exact hLine
    · rw [ite_eq_right hi]
      have hOld := hRank i
      rw [pieriIncrement, ite_eq_right hi, Nat.add_zero] at hOld
      exact hOld
  · intro hRank
    have hLine := hRank z
    rw [ite_eq_left rfl,hz,zero_add] at hLine
    refine ⟨fun i ↦ ?_,hLine⟩
    by_cases hi : i = z
    · subst i
      rw [pieriIncrement, ite_eq_left rfl,hz,zero_add]
      exact hLine.trans (Submodule.finrank_mono (inf_le_inf_left W (hF hc)))
    · rw [pieriIncrement, ite_eq_right hi, Nat.add_zero]
      have hOld := hRank i
      rw [ite_eq_right hi] at hOld
      exact hOld

end QtSelection.LR.Horn
