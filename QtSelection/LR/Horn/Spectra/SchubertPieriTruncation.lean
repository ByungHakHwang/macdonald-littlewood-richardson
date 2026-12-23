import QtSelection.LR.Horn.Spectra.SchubertPieriBranches

/-!
# Truncating and projecting the branches of a Pieri incidence

One can choose an adapted subplane in a partial flag while retaining a
given incident vector. This realizes a branch as the projection of its
truncated incidence, and transfers the branch decomposition of the latter
back to the original plane.
-/

namespace QtSelection.LR.Horn

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- A partial flag with sufficient ranks admits an adapted subplane of
the last prescribed dimension containing a fixed vector. -/
theorem exists_adapted_subplane_containing_vector (S : ℕ → Submodule K E) (hS : Monotone S)
    {r : ℕ} (hDim : ∀ i ≤ r, i ≤ Module.finrank K (S i))
    (x : E) (hx : x ∈ S r) (hx₀ : r = 0 → x = 0) :
    ∃ U : Submodule K E, Module.finrank K U = r ∧ U ≤ S r ∧ x ∈ U ∧
      ∀ i ≤ r, i ≤ Module.finrank K ↥(U ⊓ S i) := by
  induction r generalizing x with
  | zero =>
    refine ⟨⊥, finrank_bot K E, bot_le, ?_, fun i hi ↦ ?_⟩
    · rw [hx₀ rfl]; exact Submodule.zero_mem _
    · exact (Nat.eq_zero_of_le_zero hi) ▸ Nat.zero_le _
  | succ r ih =>
    obtain ⟨U, hUr, hUS, _, hU⟩ := ih (fun i hi ↦ hDim i (hi.trans (Nat.le_succ r)))
      0 (Submodule.zero_mem _) (fun _ ↦ rfl)
    have hUS' := hUS.trans (hS (Nat.le_succ r))
    have hNZ : ∃ y ∈ S (r+1), y ∉ U ∧ x ∈ U ⊔ K ∙ y := by
      by_cases hX : x ∈ U
      · have hn : ¬ S (r+1) ≤ U := by
          intro h
          have hd := (hDim (r+1) le_rfl).trans (Submodule.finrank_mono h)
          omega
        change ¬ ∀ y ∈ S (r+1), y ∈ U at hn
        push Not at hn
        obtain ⟨y, hy, hy'⟩ := hn
        exact ⟨y, hy, hy', (show U ≤ U ⊔ K ∙ y from le_sup_left) hX⟩
      · exact ⟨x, hx, hX, (show K ∙ x ≤ U ⊔ K ∙ x from le_sup_right)
          (Submodule.mem_span_singleton_self x)⟩
    obtain ⟨y, hy, hyU, hxU⟩ := hNZ
    let V := U ⊔ K ∙ y
    have hVr : Module.finrank K V = r+1 := (Submodule.finrank_sup_span_singleton hyU).trans
      (congrArg (· + 1) hUr)
    have hVS : V ≤ S (r+1) := sup_le hUS' ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
    refine ⟨V, hVr, hVS, hxU, fun i hi ↦ ?_⟩
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact (hU i (Nat.lt_succ_iff.mp hlt)).trans
        (Submodule.finrank_mono (inf_le_inf_right (S i) le_sup_left))
    · rw [inf_eq_left.mpr hVS, hVr]

/-- A truncated incidence in the original plane is equivalent to a
choice of a subplane of the truncated rank with the same incidence. -/
theorem pieri_truncated_incidence_iff_exists_adapted_plane {r : ℕ} (hr : 0 < r)
    (F : ℕ → Submodule K E) (hF : Monotone F) (L W : Submodule K E) :
    ((∀ i ≤ r, i ≤ Module.finrank K ↥(W ⊓ F i)) ∧ (W ⊓ F r) ⊓ L ≠ ⊥) ↔
      ∃ U : Submodule K E, U ≤ W ⊓ F r ∧ Module.finrank K U = r ∧
        (∀ i ≤ r, i ≤ Module.finrank K ↥(U ⊓ F i)) ∧ U ⊓ L ≠ ⊥ := by
  constructor
  · rintro ⟨hRank, hMeet⟩
    obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMeet
    obtain ⟨U, hU, hUW, hxU, hInc⟩ := exists_adapted_subplane_containing_vector
      (fun i ↦ W ⊓ F i) (fun _ _ hij ↦ inf_le_inf_left W (hF hij))
      hRank x hx.1 (fun he ↦ (hr.ne' he).elim)
    refine ⟨U, hUW, hU, fun i hi ↦ (hInc i hi).trans ?_, ?_⟩
    · exact Submodule.finrank_mono (inf_le_inf_left U inf_le_right)
    · exact (Submodule.ne_bot_iff _).mpr ⟨x, ⟨hxU, hx.2⟩, hx₀⟩
  · rintro ⟨U, hUW, _, hInc, hMeet⟩
    refine ⟨fun i hi ↦ (hInc i hi).trans
      (Submodule.finrank_mono (inf_le_inf_right (F i) (hUW.trans inf_le_left))), ?_⟩
    obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMeet
    exact (Submodule.ne_bot_iff _).mpr ⟨x, ⟨hUW hx.1, hx.2⟩, hx₀⟩

/-- After projection from the truncated plane the incidence decomposes
into exactly the corresponding shifted bounds on the original plane. -/
theorem pieri_truncated_incidence_iff_exists_branch {r : ℕ} (hr : 0 < r)
    (F G : ℕ → Submodule K E) (hF : Monotone F) (L W : Submodule K E) (hF₀ : F 0 = ⊥)
    (hG : ∀ j < r, F j ≤ G j ∧ F (j+1) ⊓ L ≤ G j ∧ G j ≤ F (j+1)) :
    ((∀ i ≤ r, i ≤ Module.finrank K ↥(W ⊓ F i)) ∧ (W ⊓ F r) ⊓ L ≠ ⊥) ↔
      ∃ j < r, ¬ F (j+1) ⊓ L ≤ F j ∧ (∀ i ≤ r, i ≠ j+1 → i ≤ Module.finrank K ↥(W ⊓ F i)) ∧
        j+1 ≤ Module.finrank K ↥(W ⊓ G j) ∧ (W ⊓ G j) ⊓ L ≠ ⊥ := by
  constructor
  · intro h
    obtain ⟨U, hUW, hU, hInc, hMeet⟩ := (pieri_truncated_incidence_iff_exists_adapted_plane hr
      F hF L W).mp h
    obtain ⟨j, hj, hJump, hOther, hRank, hBranch⟩ :=
      (pieri_incidence_iff_exists_branch F G L U hF₀ hU hG).mp ⟨hInc, hMeet⟩
    have hLe := hUW.trans inf_le_left
    refine ⟨j, hj, hJump,
      fun i hi hne ↦ (hOther i hi hne).trans (Submodule.finrank_mono (inf_le_inf_right _ hLe)),
      hRank.trans (Submodule.finrank_mono (inf_le_inf_right _ hLe)), ?_⟩
    obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBranch
    exact (Submodule.ne_bot_iff _).mpr ⟨x, ⟨⟨hLe hx.1.1, hx.1.2⟩, hx.2⟩, hx₀⟩
  · rintro ⟨j, hj, _, hOther, hRank, hMeet⟩
    have hGF := (hG j hj).2.2
    refine ⟨?_, ?_⟩
    · intro i hi
      by_cases hij : i = j+1
      · subst i
        exact hRank.trans (Submodule.finrank_mono (inf_le_inf_left _ hGF))
      · exact hOther i hi hij
    · obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMeet
      exact (Submodule.ne_bot_iff _).mpr ⟨x, ⟨⟨hx.1.1, hF (Nat.succ_le_of_lt hj) (hGF hx.1.2)⟩,
        hx.2⟩, hx₀⟩

end QtSelection.LR.Horn
