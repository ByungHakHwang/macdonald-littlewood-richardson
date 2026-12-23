import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Set-theoretic branches of a special Schubert incidence

An incident vector has a first occupied step of the chosen filtration.
At that step it can be added to the plane's intersection with the previous
step. This gives the branch decomposition in the linear algebra part of
Sottile's Pieri argument.
-/

namespace QtSelection.LR.Horn

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- Replace one flag bound by a bound on an intermediate subspace and
require the incident vector to lie in that intermediate subspace. The
union over the admissible steps is exactly the original incidence. -/
theorem pieri_incidence_iff_exists_branch {r : ℕ} (F G : ℕ → Submodule K E)
    (L W : Submodule K E) (hF₀ : F 0 = ⊥) (hW : Module.finrank K W = r)
    (hG : ∀ j < r, F j ≤ G j ∧ F (j+1) ⊓ L ≤ G j ∧ G j ≤ F (j+1)) :
    ((∀ i ≤ r, i ≤ Module.finrank K ↥(W ⊓ F i)) ∧ W ⊓ L ≠ ⊥) ↔
      ∃ j < r, ¬ F (j+1) ⊓ L ≤ F j ∧ (∀ i ≤ r, i ≠ j+1 → i ≤ Module.finrank K ↥(W ⊓ F i)) ∧
        j+1 ≤ Module.finrank K ↥(W ⊓ G j) ∧ (W ⊓ G j) ⊓ L ≠ ⊥ := by
  classical
  constructor
  · rintro ⟨hFlag, hMeet⟩
    obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMeet
    have hWF : W ≤ F r := by
      have hEq : W ⊓ F r = W := Submodule.eq_of_le_of_finrank_le inf_le_left (hW ▸ hFlag r le_rfl)
      exact inf_eq_left.mp hEq
    have hSome : ∃ i, x ∈ F i := ⟨r, hWF hx.1⟩
    let d := Nat.find hSome
    have hd : x ∈ F d := Nat.find_spec hSome
    have hdr : d ≤ r := Nat.find_min' hSome (hWF hx.1)
    have hd0 : d ≠ 0 := by
      intro he
      exact hne (by simpa only [he, hF₀, Submodule.mem_bot] using hd)
    let j := d-1
    have hjd : j+1 = d := by dsimp [j]; omega
    have hjlt : j < d := by omega
    have hjr : j < r := hjlt.trans_le hdr
    have hPrev : x ∉ F j := Nat.find_min hSome hjlt
    have hxG : x ∈ G j := (hG j hjr).2.1 ⟨hjd ▸ hd, hx.2⟩
    refine ⟨j, hjr, fun hle ↦ hPrev (hle ⟨hjd ▸ hd, hx.2⟩), fun i hi _ ↦ hFlag i hi, ?_, ?_⟩
    · have hxOutside : x ∉ W ⊓ F j := fun h ↦ hPrev h.2
      have hSub : (W ⊓ F j) ⊔ K ∙ x ≤ W ⊓ G j :=
        sup_le (inf_le_inf_left W (hG j hjr).1)
          ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨hx.1, hxG⟩)
      have hRank := Submodule.finrank_mono hSub
      rw [Submodule.finrank_sup_span_singleton hxOutside] at hRank
      exact (Nat.add_le_add_right (hFlag j hjr.le) 1).trans hRank
    · exact (Submodule.ne_bot_iff _).mpr ⟨x, ⟨⟨hx.1, hxG⟩, hx.2⟩, hne⟩
  · rintro ⟨j, hj, _, hOther, hStep, hMeet⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      by_cases h : i = j+1
      · subst i
        exact hStep.trans (Submodule.finrank_mono (inf_le_inf_left W (hG j hj).2.2))
      · exact hOther i hi h
    · obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMeet
      exact (Submodule.ne_bot_iff _).mpr ⟨x, ⟨hx.1.1, hx.2⟩, hne⟩

/-- A branch can occur only when the special subspace contributes a
direction between the two consecutive chosen flag steps. -/
theorem inf_le_of_adjacent_critical_dimensions {F₀ F₁ L : Submodule K E}
    (hF : F₀ ≤ F₁) (hDim : Module.finrank K ↥(F₁ ⊓ L) ≤ Module.finrank K ↥(F₀ ⊓ L)) :
    F₁ ⊓ L ≤ F₀ := by
  have hEq := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right L hF) hDim
  rw [← hEq]
  exact inf_le_left

/-- A critical branch needs a gap between the chosen steps. -/
theorem finrank_succ_lt_of_pieri_branch {F₀ F₁ L : Submodule K E} (hF : F₀ ≤ F₁)
    (hCritical : Module.finrank K ↥(F₁ ⊓ L) + Module.finrank K F₀ + 1 =
      Module.finrank K ↥(F₀ ⊓ L) + Module.finrank K F₁)
    (hBranch : ¬ F₁ ⊓ L ≤ F₀) : Module.finrank K F₀ + 1 < Module.finrank K F₁ := by
  have hLt : Module.finrank K ↥(F₀ ⊓ L) < Module.finrank K ↥(F₁ ⊓ L) := by
    by_contra! hn
    exact hBranch (inf_le_of_adjacent_critical_dimensions hF hn)
  omega

end QtSelection.LR.Horn
