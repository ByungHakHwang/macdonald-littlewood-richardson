import QtSelection.Geometry.OrderedSupportDimension
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedBlocks

/-!
# Common support patterns of ordered point configurations

The support of the sum of the two effective cycles gives the centers. The
multiplicity of each center in each input recovers that input cycle. These
counts specialize the dimension budget for punctual factors of a support
stratum.
-/

namespace QtSelection.Geometry.OrderedSupport

open MonomialChart.Atlas

section Cycles

variable {α : Type*} [DecidableEq α]

/-- The distinct support centers of two effective cycles. -/
abbrev Centers (left right : Multiset α) := ↥(left + right).toFinset

/-- A center's multiplicity in the first effective cycle. -/
def leftMultiplicity (left right : Multiset α) (i : Centers left right) : ℕ :=
  left.count i.val

/-- A center's multiplicity in the second effective cycle. -/
def rightMultiplicity (left right : Multiset α) (i : Centers left right) : ℕ :=
  right.count i.val

private theorem mem_support_of_mem_left {left right : Multiset α} {x : α} (hx : x ∈ left) :
    x ∈ (left + right).toFinset := Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hx))

private theorem mem_support_of_mem_right {left right : Multiset α} {x : α} (hx : x ∈ right) :
    x ∈ (left + right).toFinset := Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr hx))

/-- Every center occurs in at least one of the two cycles. -/
theorem multiplicity_add_pos (left right : Multiset α) (i : Centers left right) :
    0 < leftMultiplicity left right i + rightMultiplicity left right i := by
  rw [leftMultiplicity, rightMultiplicity, ← Multiset.count_add]
  exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp i.property)

private theorem sum_counts_in_support (cycle : Multiset α) (support : Finset α)
    (h : ∀ x ∈ cycle, x ∈ support) : (∑ i : support, cycle.count i.val) = cycle.card := by
  rw [Finset.univ_eq_attach, Finset.sum_attach support (fun x ↦ cycle.count x)]
  exact Multiset.sum_count_eq_card h

/-- The first multiplicities sum to the length of the first cycle. -/
theorem sum_leftMultiplicity (left right : Multiset α) :
    (∑ i : Centers left right, leftMultiplicity left right i) = left.card :=
  sum_counts_in_support left (left + right).toFinset (fun _ ↦ mem_support_of_mem_left)

/-- The second multiplicities sum to the length of the second cycle. -/
theorem sum_rightMultiplicity (left right : Multiset α) :
    (∑ i : Centers left right, rightMultiplicity left right i) = right.card :=
  sum_counts_in_support right (left + right).toFinset (fun _ ↦ mem_support_of_mem_right)

private theorem sum_replicate_counts_in_support (cycle : Multiset α) (support : Finset α)
    (h : ∀ x ∈ cycle, x ∈ support) :
    (∑ i : support, Multiset.replicate (cycle.count i.val) i.val) = cycle := by
  rw [Finset.univ_eq_attach, Finset.sum_attach support (fun x ↦ Multiset.replicate (cycle.count x) x)]
  have hSub : cycle.toFinset ⊆ support := fun _ hx ↦ h _ (Multiset.mem_toFinset.mp hx)
  have hEq : (∑ x ∈ cycle.toFinset, Multiset.replicate (cycle.count x) x) =
      ∑ x ∈ support, Multiset.replicate (cycle.count x) x := by
    apply Finset.sum_subset hSub
    intro x _ hx
    rw [Multiset.count_eq_zero_of_notMem (fun hm ↦ hx (Multiset.mem_toFinset.mpr hm)),
      Multiset.replicate_zero]
  rw [← hEq]
  simpa only [Multiset.nsmul_singleton] using Multiset.toFinset_sum_count_nsmul_eq cycle

/-- Replicating each center by its first multiplicity recovers the first cycle. -/
theorem sum_replicate_leftMultiplicity (left right : Multiset α) :
    (∑ i : Centers left right, Multiset.replicate (leftMultiplicity left right i) i.val) = left :=
  sum_replicate_counts_in_support left (left + right).toFinset (fun _ ↦ mem_support_of_mem_left)

/-- Replicating each center by its second multiplicity recovers the second cycle. -/
theorem sum_replicate_rightMultiplicity (left right : Multiset α) :
    (∑ i : Centers left right, Multiset.replicate (rightMultiplicity left right i) i.val) = right :=
  sum_replicate_counts_in_support right (left + right).toFinset (fun _ ↦ mem_support_of_mem_right)

/-- The multiplicities add at each center when the two cycles are added. -/
theorem sum_replicate_addMultiplicity (left right : Multiset α) :
    (∑ i : Centers left right,
      Multiset.replicate (leftMultiplicity left right i + rightMultiplicity left right i) i.val) =
      left + right := by
  simp only [Multiset.replicate_add, Finset.sum_add_distrib, sum_replicate_leftMultiplicity,
    sum_replicate_rightMultiplicity]

/-- A support center belongs to both cycles exactly when both its counts are positive. -/
theorem exists_pos_multiplicities_iff (left right : Multiset α) :
    (∃ i : Centers left right, 0 < leftMultiplicity left right i ∧
      0 < rightMultiplicity left right i) ↔ ∃ x, x ∈ left ∧ x ∈ right := by
  constructor
  · rintro ⟨i, hl, hr⟩
    exact ⟨i.val, Multiset.count_pos.mp hl, Multiset.count_pos.mp hr⟩
  · rintro ⟨x, hl, hr⟩
    exact ⟨⟨x, mem_support_of_mem_left hl⟩, Multiset.count_pos.mpr hl, Multiset.count_pos.mpr hr⟩

end Cycles

section OrderedLists

universe u

variable {L : Type u} {n m : ℕ}

private theorem mem_orderedCycle_iff (p : OrderedLabel.{u} n → L × L) (x : L × L) :
    x ∈ orderedCycle p ↔ ∃ i, p i = x := by
  simp only [orderedCycle, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]

variable [DecidableEq L]

/-- The center indices associated to two finite ordered plane configurations. -/
abbrev OrderedCenters (p : OrderedLabel.{u} n → L × L) (q : OrderedLabel.{u} m → L × L) :=
  Centers (orderedCycle p) (orderedCycle q)

/-- The number of first-block labels at each support center. -/
abbrev orderedLeftMultiplicity (p : OrderedLabel.{u} n → L × L) (q : OrderedLabel.{u} m → L × L) :=
  leftMultiplicity (orderedCycle p) (orderedCycle q)

/-- The number of second-block labels at each support center. -/
abbrev orderedRightMultiplicity (p : OrderedLabel.{u} n → L × L) (q : OrderedLabel.{u} m → L × L) :=
  rightMultiplicity (orderedCycle p) (orderedCycle q)

variable (p : OrderedLabel.{u} n → L × L) (q : OrderedLabel.{u} m → L × L)

/-- The total of the first multiplicities is the number of first-block labels. -/
theorem sum_orderedLeftMultiplicity : (∑ i, orderedLeftMultiplicity p q i) = n :=
  (sum_leftMultiplicity _ _).trans (card_orderedCycle p)

/-- The total of the second multiplicities is the number of second-block labels. -/
theorem sum_orderedRightMultiplicity : (∑ i, orderedRightMultiplicity p q i) = m :=
  (sum_rightMultiplicity _ _).trans (card_orderedCycle q)

/-- The first ordered list has the effective cycle prescribed by the first multiplicities. -/
theorem orderedCycle_eq_sum_replicate_left : orderedCycle p =
    ∑ i : OrderedCenters p q, Multiset.replicate (orderedLeftMultiplicity p q i) i.val :=
  (sum_replicate_leftMultiplicity _ _).symm

/-- The second ordered list has the effective cycle prescribed by the second multiplicities. -/
theorem orderedCycle_eq_sum_replicate_right : orderedCycle q =
    ∑ i : OrderedCenters p q, Multiset.replicate (orderedRightMultiplicity p q i) i.val :=
  (sum_replicate_rightMultiplicity _ _).symm

/-- The ordered concatenation has the effective cycle with the sum of the
two multiplicities at every center. -/
theorem orderedCycle_orderedAppend_eq_sum_replicate : orderedCycle (orderedAppend p q) =
    ∑ i : OrderedCenters p q, Multiset.replicate
      (orderedLeftMultiplicity p q i + orderedRightMultiplicity p q i) i.val :=
  (orderedCycle_orderedAppend p q).trans (sum_replicate_addMultiplicity _ _).symm

/-- A common center has positive multiplicity in both cycles exactly when
some labels from different blocks have the same coordinates. -/
theorem exists_ordered_shared_center_iff :
    (∃ i : OrderedCenters p q, 0 < orderedLeftMultiplicity p q i ∧
      0 < orderedRightMultiplicity p q i) ↔ ∃ a b, p a = q b := by
  rw [exists_pos_multiplicities_iff]
  constructor
  · rintro ⟨c, hp, hq⟩
    obtain ⟨i, hi⟩ := (mem_orderedCycle_iff p c).mp hp
    obtain ⟨j, hj⟩ := (mem_orderedCycle_iff q c).mp hq
    exact ⟨i, j, hi.trans hj.symm⟩
  · rintro ⟨i, j, hij⟩
    exact ⟨p i, (mem_orderedCycle_iff p (p i)).mpr ⟨i, rfl⟩,
      (mem_orderedCycle_iff q (p i)).mpr ⟨j, hij.symm⟩⟩

/-- For ordered configurations the support budget and the number of shared
centers add to twice the total number of labels. -/
theorem ordered_dimensionBudget_add_sharedCount :
    dimensionBudget (orderedLeftMultiplicity p q) (orderedRightMultiplicity p q) +
      sharedCount (orderedLeftMultiplicity p q) (orderedRightMultiplicity p q) = 2 * (n + m) := by
  have h := dimensionBudget_add_sharedCount (orderedLeftMultiplicity p q)
    (orderedRightMultiplicity p q) (multiplicity_add_pos _ _)
  rw [sum_orderedLeftMultiplicity p q, sum_orderedRightMultiplicity p q] at h
  exact h

/-- Without a shared-support assumption the support budget is at most the
expected dimension of the ordered intersection. -/
theorem ordered_dimensionBudget_le :
    dimensionBudget (orderedLeftMultiplicity p q) (orderedRightMultiplicity p q) ≤ 2 * (n + m) := by
  have h := ordered_dimensionBudget_add_sharedCount p q
  omega

/-- A shared label costs at least one in the support dimension budget. -/
theorem ordered_dimensionBudget_le_of_shared (h : ∃ a b, p a = q b) :
    dimensionBudget (orderedLeftMultiplicity p q) (orderedRightMultiplicity p q) ≤
      2 * (n + m) - 1 := by
  obtain ⟨i, hi, hj⟩ := (exists_ordered_shared_center_iff p q).mpr h
  have hBoth : 0 < orderedLeftMultiplicity p q i ∧ 0 < orderedRightMultiplicity p q i := ⟨hi, hj⟩
  have hShared : 1 ≤ sharedCount (orderedLeftMultiplicity p q) (orderedRightMultiplicity p q) := by
    unfold sharedCount
    have hle := Finset.single_le_sum
      (f := fun j ↦ if 0 < orderedLeftMultiplicity p q j ∧ 0 < orderedRightMultiplicity p q j
        then (1 : ℕ) else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    simpa only [ite_eq_left hBoth] using hle
  have hBudget := ordered_dimensionBudget_add_sharedCount p q
  omega

end OrderedLists

end QtSelection.Geometry.OrderedSupport
