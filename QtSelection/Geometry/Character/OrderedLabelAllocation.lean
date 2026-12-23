import QtSelection.Geometry.Character.LabelAllocation
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient

/-!
# Enumerating the two blocks of an ordered label allocation

Every subset of the prescribed cardinality gives a bijection of the two
standard blocks with the ordered labels. The stabilizer induces a
permutation on each standard block by conjugating through those bijections.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas

universe u

variable {n m : ℕ}
variable (s : LabelAllocation (OrderedLabel.{u} (n + m)) n)

/-- Enumerate the first block of a fixed allocation by its standard labels. -/
def orderedLabelAllocationFirstEquiv : OrderedLabel.{u} n ≃ {x // x ∈ s.val} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_ulift, Fintype.card_fin, Fintype.card_coe, s.property])

/-- Enumerate the second block of a fixed allocation by its standard labels. -/
def orderedLabelAllocationSecondEquiv : OrderedLabel.{u} m ≃ {x // x ∉ s.val} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_ulift, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_ulift, Fintype.card_fin, Fintype.card_coe, s.property]
    omega)

/-- Identify the disjoint sum of the two blocks with all the ordered labels. -/
def orderedLabelAllocationEquiv :
    OrderedLabel.{u} n ⊕ OrderedLabel.{u} m ≃ OrderedLabel.{u} (n + m) :=
  ((orderedLabelAllocationFirstEquiv s).sumCongr (orderedLabelAllocationSecondEquiv s)).trans
    (Equiv.Set.sumCompl (s.val : Set (OrderedLabel.{u} (n + m))))

@[simp]
theorem orderedLabelAllocationEquiv_inl (i : OrderedLabel.{u} n) :
    orderedLabelAllocationEquiv s (Sum.inl i) = (orderedLabelAllocationFirstEquiv s i).val := rfl

@[simp]
theorem orderedLabelAllocationEquiv_inr (j : OrderedLabel.{u} m) :
    orderedLabelAllocationEquiv s (Sum.inr j) = (orderedLabelAllocationSecondEquiv s j).val := rfl

/-- The split corresponding to the canonical consecutive allocation. -/
def orderedLabelConsecutiveEquiv (n m : ℕ) :
    OrderedLabel.{u} n ⊕ OrderedLabel.{u} m ≃ OrderedLabel.{u} (n + m) :=
  (Equiv.ulift.sumCongr Equiv.ulift).trans (finSumFinEquiv.trans Equiv.ulift.symm)

@[simp]
theorem orderedLabelConsecutiveEquiv_inl (i : OrderedLabel.{u} n) :
    orderedLabelConsecutiveEquiv.{u} n m (Sum.inl i) = ⟨Fin.castAdd m i.down⟩ := rfl

@[simp]
theorem orderedLabelConsecutiveEquiv_inr (j : OrderedLabel.{u} m) :
    orderedLabelConsecutiveEquiv.{u} n m (Sum.inr j) = ⟨Fin.natAdd n j.down⟩ := rfl

/-- Relabel the canonical consecutive blocks to the specified allocation. -/
def orderedLabelConsecutiveToAllocation : Equiv.Perm (OrderedLabel.{u} (n + m)) :=
  (orderedLabelConsecutiveEquiv n m).symm.trans (orderedLabelAllocationEquiv s)

@[simp]
theorem orderedLabelConsecutiveToAllocation_apply (a : OrderedLabel.{u} n ⊕ OrderedLabel.{u} m) :
    orderedLabelConsecutiveToAllocation s (orderedLabelConsecutiveEquiv n m a) =
      orderedLabelAllocationEquiv s a := by
  simp [orderedLabelConsecutiveToAllocation]

variable (σ : Equiv.Perm (OrderedLabel.{u} (n + m))) (hσ : labelAllocationAction n σ s = s)

/-- The permutation of the standard first block induced by an allocation stabilizer. -/
def orderedLabelAllocationFirstPerm : Equiv.Perm (OrderedLabel.{u} n) :=
  (orderedLabelAllocationFirstEquiv s).symm.permCongr (labelAllocationFirstPerm σ s hσ)

/-- The permutation of the standard second block induced by an allocation stabilizer. -/
def orderedLabelAllocationSecondPerm : Equiv.Perm (OrderedLabel.{u} m) :=
  (orderedLabelAllocationSecondEquiv s).symm.permCongr (labelAllocationSecondPerm σ s hσ)

theorem orderedLabelAllocationEquiv_firstPerm (i : OrderedLabel.{u} n) :
    σ (orderedLabelAllocationEquiv s (Sum.inl i)) =
      orderedLabelAllocationEquiv s (Sum.inl (orderedLabelAllocationFirstPerm s σ hσ i)) := by
  simp [orderedLabelAllocationFirstPerm, labelAllocationFirstPerm, Equiv.permCongr, Equiv.Perm.subtypePerm]

theorem orderedLabelAllocationEquiv_secondPerm (j : OrderedLabel.{u} m) :
    σ (orderedLabelAllocationEquiv s (Sum.inr j)) =
      orderedLabelAllocationEquiv s (Sum.inr (orderedLabelAllocationSecondPerm s σ hσ j)) := by
  simp [orderedLabelAllocationSecondPerm, labelAllocationSecondPerm, Equiv.permCongr, Equiv.Perm.subtypePerm]

end QtSelection.Geometry.Character
