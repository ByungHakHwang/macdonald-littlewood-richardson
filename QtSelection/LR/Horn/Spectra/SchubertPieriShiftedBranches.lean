import QtSelection.LR.Horn.Spectra.SchubertPieriTruncation
import QtSelection.LR.Horn.Spectra.SchubertPieriIndexChain

/-!
# The shifted flag bounds in a Pieri branch

Reading a descending flag at decreasing selected positions yields an
increasing filtration. A truncation followed by the special-incidence
decomposition changes one of those positions, with its new incidence
condition on the same original plane.
-/

namespace QtSelection.LR.Horn

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- The increasing filtration obtained by reading the descending flag
at the selected positions. -/
def pieriChosenFlag {r : ℕ} (F : ℕ → Submodule K E) (a : Fin r → ℕ) : ℕ → Submodule K E
  | 0 => ⊥
  | j+1 => if hj : j < r then F (a ⟨j, hj⟩) else ⊤

@[simp] theorem pieriChosenFlag_zero {r : ℕ} (F : ℕ → Submodule K E) (a : Fin r → ℕ) :
    pieriChosenFlag F a 0 = ⊥ := rfl

@[simp] theorem pieriChosenFlag_at {r : ℕ} (F : ℕ → Submodule K E) (a : Fin r → ℕ) (j : Fin r) :
    pieriChosenFlag F a (j.val+1) = F (a j) := dite_eq_left j.isLt

theorem pieriChosenFlag_monotone {r : ℕ} (F : ℕ → Submodule K E) (hF : Antitone F)
    (a : Fin r → ℕ) (ha : Antitone a) : Monotone (pieriChosenFlag F a) := by
  intro i j hij
  cases i with
  | zero => exact bot_le
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      by_cases hj : j < r
      · have hi : i < r := lt_of_le_of_lt (Nat.le_of_succ_le_succ hij) hj
        rw [pieriChosenFlag, dite_eq_left hi, pieriChosenFlag, dite_eq_left hj]
        exact hF (ha (Nat.le_of_succ_le_succ hij : (⟨i, hi⟩ : Fin r) ≤ ⟨j, hj⟩))
      · simp [pieriChosenFlag, hj]

private theorem pieriChosenFlag_rank_iff {r : ℕ} (F : ℕ → Submodule K E)
    (a : Fin r → ℕ) (W : Submodule K E) :
    (∀ i ≤ r, i ≤ Module.finrank K ↥(W ⊓ pieriChosenFlag F a i)) ↔
      ∀ j : Fin r, j.val+1 ≤ Module.finrank K ↥(W ⊓ F (a j)) := by
  constructor
  · intro h j
    have hDim := h (j.val+1) (Nat.succ_le_of_lt j.isLt)
    rwa [pieriChosenFlag_at F a j] at hDim
  · intro h i hi
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      let j : Fin r := ⟨i, Nat.lt_of_succ_le hi⟩
      change j.val+1 ≤ Module.finrank K ↥(W ⊓ pieriChosenFlag F a (j.val+1))
      rw [pieriChosenFlag_at]
      exact h j

variable [FiniteDimensional K E]

/-- A shifted position may replace the original bound when it contains
the previous flag step and the special incidence directions at that step. -/
theorem pieri_chosenFlag_truncation_iff_shifted_branch {r : ℕ} (hr : 0 < r)
    (F : ℕ → Submodule K E) (hF : Antitone F)
    (a b : Fin r → ℕ) (ha : Antitone a) (L W : Submodule K E)
    (hAdvance : ∀ j, a j ≤ b j) (hPrev : ∀ i j, i < j → b j ≤ a i)
    (hMeet : ∀ j, F (a j) ⊓ L ≤ F (b j)) :
    ((∀ j : Fin r, j.val+1 ≤ Module.finrank K ↥(W ⊓ F (a j))) ∧
        (W ⊓ pieriChosenFlag F a r) ⊓ L ≠ ⊥) ↔
      ∃ j : Fin r, ¬ F (a j) ⊓ L ≤ pieriChosenFlag F a j.val ∧
        (∀ i : Fin r, i ≠ j → i.val+1 ≤ Module.finrank K ↥(W ⊓ F (a i))) ∧
        j.val+1 ≤ Module.finrank K ↥(W ⊓ F (b j)) ∧ (W ⊓ F (b j)) ⊓ L ≠ ⊥ := by
  let G (j : ℕ) := if h : j < r then F (b ⟨j, h⟩) else ⊥
  have hG_at (j : Fin r) : G j.val = F (b j) := dite_eq_left j.isLt
  have hG (j : ℕ) (hj : j < r) : pieriChosenFlag F a j ≤ G j ∧
      pieriChosenFlag F a (j+1) ⊓ L ≤ G j ∧ G j ≤ pieriChosenFlag F a (j+1) := by
    let k : Fin r := ⟨j, hj⟩
    change pieriChosenFlag F a k.val ≤ G k.val ∧
      pieriChosenFlag F a (k.val+1) ⊓ L ≤ G k.val ∧ G k.val ≤ pieriChosenFlag F a (k.val+1)
    rw [hG_at, pieriChosenFlag_at]
    refine ⟨?_, hMeet k, hF (hAdvance k)⟩
    cases j with
    | zero => exact bot_le
    | succ j =>
      let i : Fin r := ⟨j, (Nat.lt_succ_self j).trans hj⟩
      change pieriChosenFlag F a (i.val+1) ≤ F (b k)
      rw [pieriChosenFlag_at]
      exact hF (hPrev i k (Nat.lt_succ_self j : i < k))
  have hStep := pieri_truncated_incidence_iff_exists_branch hr (pieriChosenFlag F a) G
    (pieriChosenFlag_monotone F hF a ha) L W (pieriChosenFlag_zero F a) hG
  rw [← pieriChosenFlag_rank_iff F a W]
  constructor
  · intro h
    obtain ⟨j, hj, hJump, hOther, hDim, hX⟩ := hStep.mp h
    let k : Fin r := ⟨j, hj⟩
    refine ⟨k, ?_, fun i hi ↦ ?_, ?_, ?_⟩
    · rw [← pieriChosenFlag_at F a k]
      exact hJump
    · have hn : i.val+1 ≠ j+1 := fun he ↦ hi (Fin.ext (Nat.succ.inj he))
      have hDim' := hOther (i.val+1) (Nat.succ_le_of_lt i.isLt) hn
      rwa [pieriChosenFlag_at F a i] at hDim'
    · rw [← hG_at]; exact hDim
    · rw [← hG_at]; exact hX
  · rintro ⟨j, hJump, hOther, hDim, hX⟩
    apply hStep.mpr
    refine ⟨j.val, j.isLt, ?_, ?_, ?_, ?_⟩
    · rwa [pieriChosenFlag_at]
    · intro i hi hne
      cases i with
      | zero => exact Nat.zero_le _
      | succ i =>
        let k : Fin r := ⟨i, Nat.lt_of_succ_le hi⟩
        have hkj : k ≠ j := fun he ↦ hne (congrArg (fun b : Fin r ↦ b.val + 1) he)
        change k.val+1 ≤ Module.finrank K ↥(W ⊓ pieriChosenFlag F a (k.val+1))
        rw [pieriChosenFlag_at]
        exact hOther k hkj
    · rwa [hG_at]
    · rwa [hG_at]

/-- At the terminal step the special condition is automatic when the
required piece of the plane is larger than the remaining codimension. -/
theorem pieri_special_incidence_of_finrank_add_gt (F L W : Submodule K E) {j : ℕ}
    (hRank : j ≤ Module.finrank K ↥(W ⊓ F))
    (hDim : Module.finrank K F < j + Module.finrank K ↥(F ⊓ L)) : (W ⊓ F) ⊓ L ≠ ⊥ := by
  have hSum := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ F) (F ⊓ L)
  have hSup := Submodule.finrank_mono (sup_le inf_le_right inf_le_left : (W ⊓ F) ⊔ (F ⊓ L) ≤ F)
  have hEq : (W ⊓ F) ⊓ (F ⊓ L) = (W ⊓ F) ⊓ L := by
    ext x
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ⟨h.1.2, h.2⟩⟩⟩
  rw [hEq] at hSum
  intro h₀
  rw [h₀, finrank_bot, add_zero] at hSum
  omega

end QtSelection.LR.Horn
