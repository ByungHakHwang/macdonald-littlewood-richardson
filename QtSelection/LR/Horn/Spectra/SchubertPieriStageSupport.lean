import QtSelection.LR.Horn.Spectra.SchubertPieriCoordinateTerminal

/-!
# Specialization support without a uniform rank profile

Each shift occurs across a strict gap: otherwise the earlier flag step equals
the shifted step, contradicting the defining strict jump of a branch.
-/

namespace QtSelection.LR.Horn

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- A shifted branch can only move across a strict gap of the selected flag. -/
theorem pieri_incidence_iff_exists_increment_of_tailContainment {r : ℕ} (jMax : Fin r)
    (F : ℕ → Submodule K E) (hF : Antitone F)
    (a : Fin r → ℕ) (ha : StrictAnti a) (L W : Submodule K E)
    (hContain : ∀ j, F (a j) ⊓ L ≤ F (a j+1))
    (hJumpLimit : ∀ j : Fin r, ¬ F (a j) ⊓ L ≤ pieriChosenFlag F a j.val → j ≤ jMax) :
    ((∀ j : Fin r, j.val+1 ≤ Module.finrank K ↥(W ⊓ F (a j))) ∧
        (W ⊓ pieriChosenFlag F a r) ⊓ L ≠ ⊥) ↔
      ∃ j : Fin r, j ≤ jMax ∧ (∀ i < j, a j + 1 < a i) ∧
        (∀ i : Fin r, i.val+1 ≤ Module.finrank K ↥(W ⊓ F (pieriIncrement a j i))) ∧
        (W ⊓ F (a j+1)) ⊓ L ≠ ⊥ := by
  let b (j : Fin r) := a j+1
  have hSelf (j : Fin r) : pieriIncrement a j j = a j+1 := by simp [pieriIncrement]
  have hSame (j i : Fin r) (hij : i ≠ j) : pieriIncrement a j i = a i := by simp [pieriIncrement, hij]
  have hStep := pieri_chosenFlag_truncation_iff_shifted_branch (Nat.zero_lt_of_lt jMax.isLt) F hF a b ha.antitone L W
    (fun _ ↦ Nat.le_succ _) (fun _ _ hij ↦ Nat.succ_le_of_lt (ha hij)) hContain
  have hPrev (j : Fin r) (hj : 0 < j.val) : ∃ k : Fin r, k.val+1 = j.val ∧ pieriChosenFlag F a j.val = F (a k) := by
    let k : Fin r := ⟨j.val-1, (Nat.sub_le _ _).trans_lt j.isLt⟩
    have hk : k.val+1 = j.val := Nat.sub_add_cancel hj
    exact ⟨k, hk, (congrArg (pieriChosenFlag F a) hk.symm).trans (pieriChosenFlag_at F a k)⟩
  constructor
  · intro h
    obtain ⟨j, hJump, hOther, hRank, hMeet⟩ := hStep.mp h
    have hjMax := hJumpLimit j hJump
    refine ⟨j, hjMax, ?_, fun i ↦ ?_, hMeet⟩
    · intro i hij
      have hjPos : 0 < j.val := by omega
      obtain ⟨k, hk, hEq⟩ := hPrev j hjPos
      have hklt : k < j := show k.val < j.val from by omega
      have hStrict : a j+1 < a k := by
        have hLe : a j+1 ≤ a k := Nat.succ_le_of_lt (ha hklt)
        refine lt_of_le_of_ne hLe (fun h ↦ hJump ?_)
        rw [hEq, ← h]
        exact hContain j
      have hik : i ≤ k := show i.val ≤ k.val from by omega
      exact hStrict.trans_le (ha.antitone hik)
    · by_cases hij : i = j
      · subst i
        rw [hSelf]
        exact hRank
      · rw [hSame j i hij]
        exact hOther i hij
  · rintro ⟨j, _, _, hRank, hMeet⟩
    refine ⟨fun i ↦ (hRank i).trans (Submodule.finrank_mono (inf_le_inf_left _ (hF ?_))), ?_⟩
    · exact Nat.le_add_right _ _
    · have hLeLast : F (a j+1) ≤ pieriChosenFlag F a r := by
        have hChosen := pieriChosenFlag_monotone F hF a ha.antitone (Nat.succ_le_of_lt j.isLt)
        rw [pieriChosenFlag_at] at hChosen
        exact (hF (Nat.le_succ _)).trans hChosen
      exact fun h ↦ hMeet (bot_unique ((inf_le_inf_right L (inf_le_inf_left W hLeLast)).trans h.le))

/-- Full-word support at the special parameter follows from containment
in the next tail at the unchanged positions of the original word. -/
theorem pieri_stage_specialization_iff_successors_of_tailContainment {r : ℕ}
    (F : ℕ → Submodule K E) (hF : Antitone F)
    (a b : Fin r → ℕ) (hInter : PieriInterlacing a b)
    (j : Fin r) (hj : FirstPieriChange a b j) (M W : Submodule K E)
    (hContain : ∀ i < j, F (b i) ⊓ M ≤ F (b i+1)) :
    ((∀ i : Fin r, i.val+1 ≤ Module.finrank K ↥(W ⊓ F (b i))) ∧ W ⊓ (F (b j+1) ⊓ M) ≠ ⊥) ↔
      ∃ k : Fin r, k ≤ j ∧ PieriInterlacing a (pieriIncrement b k) ∧
        FirstPieriChange a (pieriIncrement b k) k ∧
        (∀ i : Fin r, i.val+1 ≤ Module.finrank K ↥(W ⊓ F (pieriIncrement b k i))) ∧
        (W ⊓ F (pieriIncrement b k k)) ⊓ M ≠ ⊥ := by
  let L := F (b j+1) ⊓ M
  let G := pieriChosenFlag F b
  have hb := hInter.strictAnti
  have hG := pieriChosenFlag_monotone F hF b hb.antitone
  have hLast : L ≤ G r := (inf_le_left.trans (hF (Nat.le_succ _))).trans
    ((le_of_eq (pieriChosenFlag_at F b j).symm).trans (hG (Nat.succ_le_of_lt j.isLt)))
  have hInf : W ⊓ L = (W ⊓ G r) ⊓ L := by rw [inf_assoc, inf_eq_right.mpr hLast]
  have hContain' (i : Fin r) : F (b i) ⊓ L ≤ F (b i+1) := by
    by_cases hi : i < j
    · exact (inf_le_inf_left _ inf_le_right).trans (hContain i hi)
    · exact inf_le_right.trans (inf_le_left.trans (hF (Nat.add_le_add_right (hb.antitone (le_of_not_gt hi)) 1)))
  have hLimit (i : Fin r) (hJump : ¬ F (b i) ⊓ L ≤ G i.val) : i ≤ j := by
    by_contra! hi
    apply hJump
    have hJ : j.val+1 ≤ i.val := Nat.succ_le_of_lt hi
    have hPrev := hG hJ
    change G (j.val+1) ≤ G i.val at hPrev
    rw [show G (j.val+1) = F (b j) from pieriChosenFlag_at F b j] at hPrev
    exact inf_le_right.trans ((inf_le_left.trans (hF (Nat.le_succ _))).trans hPrev)
  change _ ∧ W ⊓ L ≠ ⊥ ↔ _
  rw [hInf, pieri_incidence_iff_exists_increment_of_tailContainment j F hF b hb L W hContain' hLimit]
  have hMeet (k : Fin r) (hk : k ≤ j) : (W ⊓ F (b k+1)) ⊓ L = (W ⊓ F (pieriIncrement b k k)) ⊓ M := by
    have hLe : F (b k+1) ≤ F (b j+1) := hF (Nat.add_le_add_right (hb.antitone hk) 1)
    rw [show pieriIncrement b k k = b k+1 by simp [pieriIncrement], show L = F (b j+1) ⊓ M from rfl,
      ← inf_assoc (W ⊓ F (b k+1)), inf_eq_left.mpr (inf_le_right.trans hLe)]
  constructor
  · rintro ⟨k,hk,hGap,hRank,hL⟩
    obtain ⟨hStrip,hFirst⟩ := pieriInterlacing_increment_of_gap_before_first hInter hj hk hGap
    exact ⟨k,hk,hStrip,hFirst,hRank,(hMeet k hk) ▸ hL⟩
  · rintro ⟨k,hk,hStrip,_,hRank,hM⟩
    refine ⟨k,hk,fun i hi ↦ ?_,hRank,(hMeet k hk).symm ▸ hM⟩
    have hGap := (pieriInterlacing_increment_iff hInter k).mp hStrip i hi
    exact hGap.trans_le (hInter.1 i)

/-- For coordinate support, every unchanged original pivot is omitted. This
supplies the containment of the special pencil even at saturation. -/
theorem pieri_coordinate_stage_specialization_iff_successors {n p : ℕ}
    (a b : Fin p → Fin n) (hInter : PieriInterlacing (Fin.val ∘ a) (Fin.val ∘ b))
    (j : Fin p) (hFirst : FirstPieriChange (Fin.val ∘ a) (Fin.val ∘ b) j)
    (O : Finset (Fin n)) (W : Submodule ℂ (Fin n → ℂ)) :
    let M := flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ
    ((∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ ↥(W ⊓ pieriTail ℂ n (b i).val)) ∧
      W ⊓ (pieriTail ℂ n ((b j).val+1) ⊓ M) ≠ ⊥) ↔
      ∃ k : Fin p, k ≤ j ∧ PieriInterlacing (Fin.val ∘ a) (pieriIncrement (Fin.val ∘ b) k) ∧
        FirstPieriChange (Fin.val ∘ a) (pieriIncrement (Fin.val ∘ b) k) k ∧
        (∀ i : Fin p, i.val+1 ≤ Module.finrank ℂ ↥(W ⊓ pieriTail ℂ n (pieriIncrement (Fin.val ∘ b) k i))) ∧
        (W ⊓ pieriTail ℂ n (pieriIncrement (Fin.val ∘ b) k k)) ⊓ M ≠ ⊥ := by
  dsimp only
  apply pieri_stage_specialization_iff_successors_of_tailContainment (pieriTail ℂ n)
    (pieriTail_antitone ℂ n) (Fin.val ∘ a) (Fin.val ∘ b) hInter j hFirst _ W
  intro i hi
  have he : b i = a i := Fin.ext (hFirst.2 i hi).symm
  have hO : b i ∈ (Finset.univ.image a) ∪ O :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he.symm⟩)
  change pieriTail ℂ n (b i).val ⊓ flagCoordinateSubspace ((Finset.univ.image a) ∪ O)ᶜ ≤
    pieriTail ℂ n ((b i).val+1)
  rw [pieriTail_inf_coordinateComplement_succ_of_mem _ hO]
  exact inf_le_left

end QtSelection.LR.Horn
