import Mathlib.Algebra.Order.Rearrangement
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.LinearAlgebra.Alternating.DomCoprod

/-!
# Strict decrease under a nonidentity shuffle

At a row violation between two adjacent tableau columns, every entry
in the shuffled tail of the left column exceeds every entry in the
shuffled head of the right column. Exchanging any of these entries
strictly decreases the sum in the left column, and the combined sum
of the two columns is preserved.
-/

namespace QtSelection.LR.Horn

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A nonidentity shuffle moves at least one index across the division
in each direction. -/
theorem exists_crossings_of_nonidentity_shuffle (σ : Equiv.Perm (ι ⊕ κ))
    (hσ : (Quotient.mk'' σ : Equiv.Perm.ModSumCongr ι κ) ≠ Quotient.mk'' 1) :
    (∃ i : ι, ∃ j : κ, σ (.inl i) = .inr j) ∧ (∃ j : κ, ∃ i : ι, σ (.inr j) = .inl i) := by
  have hL : ¬ Set.MapsTo σ (Set.range Sum.inl) (Set.range Sum.inl) := by
    intro h
    apply hσ
    symm
    apply Quotient.sound'
    apply QuotientGroup.leftRel_apply.mpr
    simpa using Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl h
  have hR : ¬ Set.MapsTo σ (Set.range Sum.inr) (Set.range Sum.inr) :=
    fun h ↦ hL ((Equiv.Perm.perm_mapsTo_inl_iff_mapsTo_inr σ).mpr h)
  constructor
  · by_contra! h
    apply hL
    rintro _ ⟨i, rfl⟩
    cases hg : σ (Sum.inl i) with
    | inl j => exact ⟨j, rfl⟩
    | inr j => exact (h i j hg).elim
  · by_contra! h
    apply hR
    rintro _ ⟨j, rfl⟩
    cases hg : σ (Sum.inr j) with
    | inl i => exact (h j i hg).elim
    | inr i => exact ⟨i, rfl⟩

/-- When the left entries all exceed the right entries, every nonidentity
shuffle strictly reduces the sum of the left entries. -/
theorem sum_left_lt_of_nonidentity_shuffle (w : ι ⊕ κ → ℕ)
    (hsep : ∀ i j, w (.inr j) < w (.inl i)) (σ : Equiv.Perm (ι ⊕ κ))
    (hσ : (Quotient.mk'' σ : Equiv.Perm.ModSumCongr ι κ) ≠ Quotient.mk'' 1) :
    (∑ i : ι, w (σ (.inl i))) < ∑ i : ι, w (.inl i) := by
  let f : ι ⊕ κ → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have hmono : Monovary w f := by
    intro i j h
    cases i <;> cases j <;> simp [f] at h
    exact (hsep _ _).le
  have hnot : ¬ Monovary f (w ∘ σ) := by
    intro h
    obtain ⟨⟨i, j, h₁⟩, ⟨j', i', h₂⟩⟩ := exists_crossings_of_nonidentity_shuffle σ hσ
    have hle := h.symm (i := Sum.inr j') (j := Sum.inl i) (show f (.inr j') < f (.inl i) by simp [f])
    exact (hsep i' j).not_ge (by simpa only [Function.comp_apply, h₁, h₂] using hle)
  have hlt := (hmono.symm.sum_mul_comp_perm_lt_sum_mul_iff (σ := σ)).mpr hnot
  simpa [f, Fintype.sum_sum_type] using hlt

/-- The total sum of the two groups is unchanged by a shuffle. -/
theorem sum_shuffle_left_add_sum_right (w : ι ⊕ κ → ℕ) (σ : Equiv.Perm (ι ⊕ κ)) :
    (∑ i : ι, w (σ (.inl i))) + (∑ j : κ, w (σ (.inr j))) =
      (∑ i : ι, w (.inl i)) + ∑ j : κ, w (.inr j) := by
  simpa only [Fintype.sum_sum_type, Function.comp_apply] using Equiv.sum_comp σ w

end QtSelection.LR.Horn
