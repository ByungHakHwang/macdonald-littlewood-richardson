import QtSelection.LR.Horn.Spectra.SchubertPieriCoordinateTerminal

/-!
# Support of the first Pieri specialization

If the special subspace omits every original pivot, an incidence splits
over the one-step Pieri successors. The support argument uses the jump
in the restricted flag and also applies when some of its tails vanish.
-/

noncomputable section

namespace QtSelection.LR.Horn

section Flag

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- The initial special incidence decomposes into the one-step shifted
flag conditions with their relative line conditions. -/
theorem pieri_initial_incidence_iff_successors {r : ℕ} (hr : 0 < r)
    (F : ℕ → Submodule K E) (hF : Antitone F) (a : Fin r → ℕ) (ha : StrictAnti a)
    (L W : Submodule K E) (hW : Module.finrank K W = r)
    (hContain : ∀ j, F (a j) ⊓ L ≤ F (a j+1)) :
    ((∀ i : Fin r, i.val+1 ≤ Module.finrank K ↥(W ⊓ F (a i))) ∧ W ⊓ L ≠ ⊥) ↔
      ∃ j : Fin r, PieriInterlacing a (pieriIncrement a j) ∧
        FirstPieriChange a (pieriIncrement a j) j ∧
        (∀ i : Fin r, i.val+1 ≤ Module.finrank K ↥(W ⊓ F (pieriIncrement a j i))) ∧
        (W ⊓ F (a j+1)) ⊓ L ≠ ⊥ := by
  let G := pieriChosenFlag F a
  let jLast : Fin r := ⟨r-1, Nat.sub_lt hr Nat.one_pos⟩
  have hLast : jLast.val+1 = r := Nat.sub_add_cancel hr
  have hSelf : PieriInterlacing a a := ⟨fun _ ↦ le_rfl, fun _ _ hij ↦ ha hij⟩
  have hStep := pieri_chosenFlag_truncation_iff_shifted_branch hr F hF a (fun j ↦ a j+1)
    ha.antitone L W (fun _ ↦ Nat.le_succ _) (fun _ _ hij ↦ Nat.succ_le_of_lt (ha hij)) hContain
  constructor
  · rintro ⟨hRank,hMeet⟩
    have hLastRank : Module.finrank K W ≤ Module.finrank K ↥(W ⊓ G r) := by
      rw [hW, ← hLast, show G (jLast.val+1) = F (a jLast) from pieriChosenFlag_at F a jLast]
      exact hRank jLast
    have hEq : W ⊓ G r = W := Submodule.eq_of_le_of_finrank_le inf_le_left hLastRank
    obtain ⟨j,hJump,hOther,hRankJ,hMeetJ⟩ := hStep.mp ⟨hRank,by rwa [hEq]⟩
    have hGap (i : Fin r) (hij : i < j) : a j+1 < a i := by
      have hOld : a j+1 ≤ a i := Nat.succ_le_of_lt (ha hij)
      refine lt_of_le_of_ne hOld fun heq ↦ hJump ?_
      have hLe : F (a i) ≤ G j.val := by
        have hMono := pieriChosenFlag_monotone F hF a ha.antitone (Nat.succ_le_of_lt hij)
        rw [pieriChosenFlag_at F a i] at hMono
        exact hMono
      exact (hContain j).trans ((le_of_eq (congrArg F heq)).trans hLe)
    refine ⟨j, (pieriInterlacing_increment_iff hSelf j).mpr hGap,
      firstPieriChange_increment hSelf (fun _ _ ↦ rfl), ?_, hMeetJ⟩
    intro i
    by_cases hi : i = j
    · subst i
      rw [pieriIncrement, ite_eq_left rfl]
      exact hRankJ
    · rw [pieriIncrement, ite_eq_right hi, Nat.add_zero]
      exact hOther i hi
  · rintro ⟨j,_,_,hRank,hMeet⟩
    refine ⟨fun i ↦ (hRank i).trans (Submodule.finrank_mono (inf_le_inf_left _ (hF ?_))), ?_⟩
    · exact Nat.le_add_right _ _
    · intro hZero
      apply hMeet
      exact bot_unique ((inf_le_inf_right L inf_le_left).trans hZero.le)

end Flag

variable {n r : ℕ}

/-- The first coordinate special incidence has this support for every
set of additional omitted coordinates. -/
theorem pieri_coordinate_initial_incidence_iff_successors (hr : 0 < r)
    (a : Fin r → Fin n) (ha : StrictAnti a) (O : Finset (Fin n))
    (W : Submodule ℂ (Fin n → ℂ)) (hW : Module.finrank ℂ W = r) :
    let F := pieriTail ℂ n
    let M := flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ
    let α := fun i ↦ (a i).val
    ((∀ i : Fin r, i.val+1 ≤ Module.finrank ℂ ↥(W ⊓ F (α i))) ∧ W ⊓ M ≠ ⊥) ↔
      ∃ j : Fin r, PieriInterlacing α (pieriIncrement α j) ∧
        FirstPieriChange α (pieriIncrement α j) j ∧
        (∀ i : Fin r, i.val+1 ≤ Module.finrank ℂ ↥(W ⊓ F (pieriIncrement α j i))) ∧
        (W ⊓ F (α j+1)) ⊓ M ≠ ⊥ := by
  dsimp only
  apply pieri_initial_incidence_iff_successors hr _ (pieriTail_antitone ℂ n) _ ha _ W hW
  intro j
  have hj : a j ∈ Finset.univ.image a ∪ O :=
    Finset.mem_union_left O (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  exact (le_of_eq (pieriTail_inf_coordinateComplement_succ_of_mem _ hj)).trans inf_le_left

end QtSelection.LR.Horn
