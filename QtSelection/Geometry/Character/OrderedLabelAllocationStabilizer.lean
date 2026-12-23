import QtSelection.Geometry.Character.OrderedLabelAllocation

/-!
# The stabilizer of an ordered label allocation

A stabilizing permutation is specified by its independent permutations of
the two allocated blocks. Its sign is the product of the signs of those
permutations.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas

universe u

variable {n m : ℕ} (s : LabelAllocation (OrderedLabel.{u} (n + m)) n)

/-- The permutations which preserve a fixed ordered label allocation. -/
abbrev OrderedLabelAllocationStabilizer :=
  {σ : Equiv.Perm (OrderedLabel.{u} (n + m)) // labelAllocationAction n σ s = s}

/-- Act by the specified permutation on each of the allocated blocks. -/
def orderedLabelAllocationBlockPerm (p : Equiv.Perm (OrderedLabel.{u} n))
    (q : Equiv.Perm (OrderedLabel.{u} m)) : Equiv.Perm (OrderedLabel.{u} (n + m)) :=
  (orderedLabelAllocationEquiv s).permCongr (Equiv.Perm.sumCongr p q)

@[simp]
theorem orderedLabelAllocationBlockPerm_inl (p : Equiv.Perm (OrderedLabel.{u} n))
    (q : Equiv.Perm (OrderedLabel.{u} m)) (i : OrderedLabel.{u} n) :
    orderedLabelAllocationBlockPerm s p q (orderedLabelAllocationEquiv s (Sum.inl i)) =
      orderedLabelAllocationEquiv s (Sum.inl (p i)) := by
  rw [orderedLabelAllocationBlockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem orderedLabelAllocationBlockPerm_inr (p : Equiv.Perm (OrderedLabel.{u} n))
    (q : Equiv.Perm (OrderedLabel.{u} m)) (j : OrderedLabel.{u} m) :
    orderedLabelAllocationBlockPerm s p q (orderedLabelAllocationEquiv s (Sum.inr j)) =
      orderedLabelAllocationEquiv s (Sum.inr (q j)) := by
  rw [orderedLabelAllocationBlockPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

/-- The blockwise permutation preserves the allocation. -/
theorem orderedLabelAllocationBlockPerm_stabilizes (p : Equiv.Perm (OrderedLabel.{u} n))
    (q : Equiv.Perm (OrderedLabel.{u} m)) :
    labelAllocationAction n (orderedLabelAllocationBlockPerm s p q) s = s := by
  apply Subtype.ext
  apply Finset.ext
  intro x
  rw [labelAllocationAction_apply_val, Finset.mem_map_equiv]
  let σ := orderedLabelAllocationBlockPerm s p q
  suffices h : ∀ y, σ y ∈ s.val ↔ y ∈ s.val by
    simpa only [Equiv.apply_symm_apply] using (h (σ.symm x)).symm
  intro y
  obtain ⟨a, rfl⟩ := (orderedLabelAllocationEquiv s).surjective y
  cases a with
  | inl i =>
    change orderedLabelAllocationBlockPerm s p q (orderedLabelAllocationEquiv s (Sum.inl i)) ∈
      s.val ↔ orderedLabelAllocationEquiv s (Sum.inl i) ∈ s.val
    rw [orderedLabelAllocationBlockPerm_inl, orderedLabelAllocationEquiv_inl,
      orderedLabelAllocationEquiv_inl]
    exact iff_of_true (orderedLabelAllocationFirstEquiv s (p i)).property
      (orderedLabelAllocationFirstEquiv s i).property
  | inr j =>
    change orderedLabelAllocationBlockPerm s p q (orderedLabelAllocationEquiv s (Sum.inr j)) ∈
      s.val ↔ orderedLabelAllocationEquiv s (Sum.inr j) ∈ s.val
    rw [orderedLabelAllocationBlockPerm_inr, orderedLabelAllocationEquiv_inr,
      orderedLabelAllocationEquiv_inr]
    exact iff_of_false (orderedLabelAllocationSecondEquiv s (q j)).property
      (orderedLabelAllocationSecondEquiv s j).property

/-- Restriction to the two blocks identifies the allocation stabilizer with
pairs of permutations of the corresponding standard label sets. -/
def orderedLabelAllocationStabilizerEquiv : OrderedLabelAllocationStabilizer s ≃
    (Equiv.Perm (OrderedLabel.{u} n) × Equiv.Perm (OrderedLabel.{u} m)) where
  toFun σ := (orderedLabelAllocationFirstPerm s σ.val σ.property,
    orderedLabelAllocationSecondPerm s σ.val σ.property)
  invFun p := ⟨orderedLabelAllocationBlockPerm s p.1 p.2,
    orderedLabelAllocationBlockPerm_stabilizes s p.1 p.2⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨a, rfl⟩ := (orderedLabelAllocationEquiv s).surjective x
    cases a with
    | inl i =>
      change orderedLabelAllocationBlockPerm s (orderedLabelAllocationFirstPerm s σ.val σ.property)
        (orderedLabelAllocationSecondPerm s σ.val σ.property) (orderedLabelAllocationEquiv s (Sum.inl i)) = _
      rw [orderedLabelAllocationBlockPerm_inl, orderedLabelAllocationEquiv_firstPerm s σ.val σ.property]
    | inr j =>
      change orderedLabelAllocationBlockPerm s (orderedLabelAllocationFirstPerm s σ.val σ.property)
        (orderedLabelAllocationSecondPerm s σ.val σ.property) (orderedLabelAllocationEquiv s (Sum.inr j)) = _
      rw [orderedLabelAllocationBlockPerm_inr, orderedLabelAllocationEquiv_secondPerm s σ.val σ.property]
  right_inv p := by
    let σ := orderedLabelAllocationBlockPerm s p.1 p.2
    have hσ : labelAllocationAction n σ s = s :=
      orderedLabelAllocationBlockPerm_stabilizes s p.1 p.2
    apply Prod.ext
    · apply Equiv.ext
      intro i
      change orderedLabelAllocationFirstPerm s σ hσ i = p.1 i
      apply Sum.inl.inj
      apply (orderedLabelAllocationEquiv s).injective
      rw [← orderedLabelAllocationEquiv_firstPerm s σ hσ]
      exact orderedLabelAllocationBlockPerm_inl s p.1 p.2 i
    · apply Equiv.ext
      intro j
      change orderedLabelAllocationSecondPerm s σ hσ j = p.2 j
      apply Sum.inr.inj
      apply (orderedLabelAllocationEquiv s).injective
      rw [← orderedLabelAllocationEquiv_secondPerm s σ hσ]
      exact orderedLabelAllocationBlockPerm_inr s p.1 p.2 j

@[simp]
theorem orderedLabelAllocationStabilizerEquiv_symm_apply_val
    (p : Equiv.Perm (OrderedLabel.{u} n) × Equiv.Perm (OrderedLabel.{u} m)) :
    ((orderedLabelAllocationStabilizerEquiv s).symm p).val =
      orderedLabelAllocationBlockPerm s p.1 p.2 := rfl

/-- The sign of a blockwise permutation is the product of the two signs. -/
@[simp]
theorem orderedLabelAllocationBlockPerm_sign (p : Equiv.Perm (OrderedLabel.{u} n))
    (q : Equiv.Perm (OrderedLabel.{u} m)) :
    Equiv.Perm.sign (orderedLabelAllocationBlockPerm s p q) =
      Equiv.Perm.sign p * Equiv.Perm.sign q := by
  rw [orderedLabelAllocationBlockPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

/-- The sign of a stabilizer can be computed from its two restrictions. -/
theorem orderedLabelAllocationStabilizer_sign (σ : OrderedLabelAllocationStabilizer s) :
    Equiv.Perm.sign σ.val = Equiv.Perm.sign ((orderedLabelAllocationStabilizerEquiv s σ).1) *
      Equiv.Perm.sign ((orderedLabelAllocationStabilizerEquiv s σ).2) := by
  change Equiv.Perm.sign σ.val = Equiv.Perm.sign (orderedLabelAllocationFirstPerm s σ.val σ.property) *
    Equiv.Perm.sign (orderedLabelAllocationSecondPerm s σ.val σ.property)
  rw [labelAllocation_stabilizer_sign σ.val s σ.property, orderedLabelAllocationFirstPerm,
    orderedLabelAllocationSecondPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_permCongr]

end QtSelection.Geometry.Character
