import QtSelection.LR.Horn.Spectra.SchubertPieriShiftedBranches

/-!
# Terminal specializations of the Pieri branches

At the last specialization the remaining special condition follows
from the dimension of the shifted flag intersection. The resulting
support is exactly a union of the admissible one-position increments.
-/

namespace QtSelection.LR.Horn

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

omit [FiniteDimensional K E] in
private theorem exists_prev_pieriChosenFlag {r : ℕ} (F : ℕ → Submodule K E) (a : Fin r → ℕ)
    (j : Fin r) (hj : 0 < j.val) :
    ∃ i : Fin r, i.val+1 = j.val ∧ pieriChosenFlag F a j.val = F (a i) := by
  let i : Fin r := ⟨j.val-1, (Nat.sub_le _ _).trans_lt j.isLt⟩
  have hi : i.val+1 = j.val := Nat.sub_add_cancel hj
  exact ⟨i, hi, (congrArg (pieriChosenFlag F a) hi.symm).trans (pieriChosenFlag_at F a i)⟩

/-- The terminal support of a truncated incidence is the union of the
flag incidences obtained by each admissible one-step shift. -/
theorem pieri_terminal_incidence_iff_exists_increment {r n : ℕ} (hr : 0 < r)
    (F : ℕ → Submodule K E) (hF : Antitone F)
    (hDim : ∀ k ≤ n, Module.finrank K (F k) + k = n)
    (a : Fin r → ℕ) (ha : StrictAnti a) (haN : ∀ j, a j ≤ n) (L W : Submodule K E)
    (hContain : ∀ j, F (a j) ⊓ L ≤ F (a j+1))
    (hCritical : ∀ j : Fin r, 0 < j.val →
      Module.finrank K ↥(F (a j) ⊓ L) + Module.finrank K (pieriChosenFlag F a j.val) + 1 =
        Module.finrank K ↥(pieriChosenFlag F a j.val ⊓ L) + Module.finrank K (F (a j)))
    (hTerminal : ∀ j : Fin r, Module.finrank K (F (a j+1)) <
      (j.val+1) + Module.finrank K ↥(F (a j+1) ⊓ L)) :
    ((∀ j : Fin r, j.val+1 ≤ Module.finrank K ↥(W ⊓ F (a j))) ∧
        (W ⊓ pieriChosenFlag F a r) ⊓ L ≠ ⊥) ↔
      ∃ j : Fin r, (∀ i < j, a j + 1 < a i) ∧
        ∀ i : Fin r, i.val+1 ≤ Module.finrank K ↥(W ⊓ F (pieriIncrement a j i)) := by
  let b (j : Fin r) := a j+1
  have hSelf (j : Fin r) : pieriIncrement a j j = a j+1 := by
    unfold pieriIncrement
    rw [ite_eq_left rfl]
  have hSame (j i : Fin r) (hij : i ≠ j) : pieriIncrement a j i = a i := by
    unfold pieriIncrement
    rw [ite_eq_right hij, add_zero]
  have hStep := pieri_chosenFlag_truncation_iff_shifted_branch hr F hF a b ha.antitone L W
    (fun _ ↦ Nat.le_succ _) (fun i j hij ↦ Nat.succ_le_of_lt (ha hij)) hContain
  constructor
  · intro h
    obtain ⟨j, hJump, hOther, hRank, _⟩ := hStep.mp h
    refine ⟨j, ?_, fun i ↦ ?_⟩
    · intro i hij
      have hjPos : 0 < j.val := by omega
      obtain ⟨k, hk, hPrev⟩ := exists_prev_pieriChosenFlag F a j hjPos
      have hklt : k < j := show k.val < j.val from by omega
      have hRel : F (a k) ≤ F (a j) := hF (ha.antitone hklt.le)
      have hC := hCritical j hjPos
      rw [hPrev] at hC hJump
      have hGap := finrank_succ_lt_of_pieri_branch hRel hC hJump
      have hDimK := hDim (a k) (haN k)
      have hDimJ := hDim (a j) (haN j)
      have hStrict : a j+1 < a k := by omega
      have hik : i ≤ k := show i.val ≤ k.val from by omega
      exact hStrict.trans_le (ha.antitone hik)
    · by_cases hij : i = j
      · subst i
        rw [hSelf]
        exact hRank
      · rw [hSame j i hij]
        exact hOther i hij
  · rintro ⟨j, hGap, hRank⟩
    have hNew : j.val+1 ≤ Module.finrank K ↥(W ⊓ F (a j+1)) := by
      rw [← hSelf j]
      exact hRank j
    have hMeet := pieri_special_incidence_of_finrank_add_gt (F (a j+1)) L W hNew (hTerminal j)
    apply hStep.mpr
    refine ⟨j, ?_, fun i hij ↦ ?_, hNew, hMeet⟩
    · by_cases hj : j.val = 0
      · rw [hj, pieriChosenFlag_zero]
        intro hLe
        obtain ⟨x, hx, hNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMeet
        have hxF : x ∈ F (a j) := hF (Nat.le_succ _) hx.1.2
        have hZero : x ∈ (⊥ : Submodule K E) := hLe ⟨hxF, hx.2⟩
        exact hNe ((Submodule.mem_bot (R := K)).mp hZero)
      · have hjPos : 0 < j.val := Nat.pos_of_ne_zero hj
        obtain ⟨k, hk, hPrev⟩ := exists_prev_pieriChosenFlag F a j hjPos
        have hklt : k < j := show k.val < j.val from by omega
        have hC := hCritical j hjPos
        rw [hPrev] at hC ⊢
        intro hLe
        have hL : Module.finrank K ↥(F (a j) ⊓ L) ≤ Module.finrank K ↥(F (a k) ⊓ L) :=
          Submodule.finrank_mono (le_inf hLe inf_le_right)
        have hDimK := hDim (a k) (haN k)
        have hDimJ := hDim (a j) (haN j)
        have hStrict := hGap k hklt
        omega
    · rw [← hSame j i hij]
      exact hRank i

end QtSelection.LR.Horn
