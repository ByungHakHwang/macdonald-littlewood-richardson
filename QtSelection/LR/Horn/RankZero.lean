import QtSelection.LR.Horn.Interlacing

/-!
# Rank-zero cases of the two-block inequalities

If one list is empty, the trace and the Horn inequalities characterize
the equality of the output and the other input list.
-/

namespace QtSelection.LR.Horn

theorem trace_and_twoBlock_iff_right_zero {r : ℕ} (α γ : Fin r → ℝ) (β : Fin 0 → ℝ) :
    TraceCondition α β γ ∧ TwoBlockInequalities α β γ ↔ α = γ := by
  classical
  constructor
  · rintro ⟨hTrace, hHorn⟩
    funext i
    have hi := (ressayreInterlacing_of_twoBlock α β γ hTrace hHorn).1 i
    have hAdd : i.addNat 0 = i := Fin.ext (by simp)
    have hCast : Fin.castAdd 0 i = i := Fin.ext rfl
    rw [hAdd, hCast] at hi
    exact le_antisymm hi.2 hi.1
  · intro h
    subst γ
    refine ⟨by simp [TraceCondition], ?_⟩
    intro I J K hcard hcoeff
    have hJ := Finset.eq_empty_of_isEmpty J
    have heq : pi K = pi I := by
      simpa [hJ, pi_empty, coefficient_bot_right, apply_ite (fun n : ℕ ↦ 0 < n)] using hcoeff
    have hKI := eq_of_pi_eq_of_card_eq heq (by simpa [hJ] using hcard)
    simp [hKI, hJ]

theorem trace_and_twoBlock_iff_left_zero {r : ℕ} (α : Fin 0 → ℝ) (β : Fin r → ℝ)
    (γ : Fin (0 + r) → ℝ) :
    TraceCondition α β γ ∧ TwoBlockInequalities α β γ ↔
      ∀ j : Fin r, β j = γ (Fin.natAdd 0 j) := by
  classical
  constructor
  · rintro ⟨hTrace, hHorn⟩ j
    have hj := (ressayreInterlacing_of_twoBlock α β γ hTrace hHorn).2 j
    have hCast : Fin.castLE (Nat.le_add_left r 0) j = Fin.natAdd 0 j := Fin.ext (by simp)
    rw [hCast] at hj
    exact le_antisymm hj.2 hj.1
  · intro h
    let e : Fin (0 + r) ≃o Fin r := Fin.castOrderIso (Nat.zero_add r)
    have he (j : Fin r) : e.symm j = Fin.natAdd 0 j := by
      apply Fin.ext
      simp [e]
    have hγ : γ = β ∘ e := by
      funext k
      have hk := h (e k)
      rw [← he, e.symm_apply_apply] at hk
      exact hk.symm
    refine ⟨?_, ?_⟩
    · rw [TraceCondition, Fintype.sum_empty, zero_add, hγ]
      exact (e.toEquiv.sum_comp β).symm
    · intro I J K hcard hcoeff
      have hI := Finset.eq_empty_of_isEmpty I
      have heq : pi K = pi J := by
        simpa [hI, pi_empty, coefficient_bot_left, apply_ite (fun n : ℕ ↦ 0 < n)] using hcoeff
      have hpi : pi (K.map e.toEmbedding) = pi J :=
        (pi_map_castOrderIso (Nat.zero_add r) K).trans heq
      have hKJ := eq_of_pi_eq_of_card_eq hpi (by simpa [hI] using hcard)
      simp [← hKJ, hγ, Finset.sum_map, hI]

end QtSelection.LR.Horn
