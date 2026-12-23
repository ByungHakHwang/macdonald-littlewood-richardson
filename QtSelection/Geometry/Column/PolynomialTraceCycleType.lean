module

public import QtSelection.Geometry.Column.PolynomialTraceSeries
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The polynomial trace in terms of cycle type

Mathlib's cycle type records the nonsingleton cycles. Fixed labels supply
the remaining factors in the polynomial trace denominator.
-/

@[expose] public section

noncomputable section

namespace QtSelection.Geometry.Column

variable {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)

private def representative (c : σ.cycleFactorsFinset) : α :=
  Classical.choose (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support

private theorem representative_mem (c : σ.cycleFactorsFinset) :
    representative σ c ∈ (c : Equiv.Perm α).support :=
  Classical.choose_spec (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support

private theorem factor_eq_cycleOf (c : σ.cycleFactorsFinset) :
    (c : Equiv.Perm α) = σ.cycleOf (representative σ c) :=
  (σ.eq_cycleOf_of_mem_cycleFactorsFinset_iff c c.property _).2 (representative_mem σ c)

private theorem representative_not_fixed (c : σ.cycleFactorsFinset) :
    σ (representative σ c) ≠ representative σ c :=
  Equiv.Perm.mem_support.mp
    (Equiv.Perm.mem_cycleFactorsFinset_support_le c.property (representative_mem σ c))

private def cycleFromFactorOrFixed :
    σ.cycleFactorsFinset ⊕ Function.fixedPoints σ → PermutationCycle σ
  | .inl c => permutationCycleOf σ (representative σ c)
  | .inr i => permutationCycleOf σ i.val

private theorem cycleFromFactorOrFixed_bijective :
    Function.Bijective (cycleFromFactorOrFixed σ) := by
  constructor
  · intro x y h
    cases x with
    | inl c =>
      cases y with
      | inl e =>
        have hc := (permutationCycleOf_eq_iff σ).mp h
        exact congrArg Sum.inl (Subtype.ext
          ((factor_eq_cycleOf σ c).trans (hc.cycleOf_eq.trans (factor_eq_cycleOf σ e).symm)))
      | inr j =>
        exact False.elim (representative_not_fixed σ c
          ((permutationCycleOf_eq_iff σ).mp h |>.apply_eq_self_iff.mpr j.property))
    | inr i =>
      cases y with
      | inl e =>
        exact False.elim (representative_not_fixed σ e
          ((permutationCycleOf_eq_iff σ).mp h |>.apply_eq_self_iff.mp i.property))
      | inr j =>
        exact congrArg Sum.inr (Subtype.ext
          ((permutationCycleOf_eq_iff σ).mp h |>.eq_of_left i.property))
  · intro c
    obtain ⟨i, rfl⟩ := permutationCycleOf_surjective σ c
    by_cases hi : σ i = i
    · exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩
    · let e : σ.cycleFactorsFinset :=
        ⟨σ.cycleOf i, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hi)⟩
      have hmem : representative σ e ∈ (σ.cycleOf i).support := representative_mem σ e
      exact ⟨Sum.inl e, (permutationCycleOf_eq_iff σ).2
        ((Equiv.Perm.mem_support_cycleOf_iff' hi).mp hmem).symm⟩

private theorem cycleLength_of_not_fixed {i : α} (hi : σ i ≠ i) :
    permutationCycleLength σ (permutationCycleOf σ i) = (σ.cycleOf i).support.card := by
  unfold permutationCycleLength
  let e : {j // permutationCycleOf σ j = permutationCycleOf σ i} ≃ (σ.cycleOf i).support :=
    Equiv.subtypeEquivRight (fun _ ↦
      (permutationCycleOf_eq_iff σ).trans
        (Equiv.Perm.sameCycle_comm.trans (Equiv.Perm.mem_support_cycleOf_iff' hi).symm))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

omit [Fintype α] [DecidableEq α] in
private theorem cycleLength_of_fixed {i : α} (hi : σ i = i) :
    permutationCycleLength σ (permutationCycleOf σ i) = 1 := by
  unfold permutationCycleLength
  let e : {j // permutationCycleOf σ j = permutationCycleOf σ i} ≃ {j // j = i} :=
    Equiv.subtypeEquivRight (fun j ↦
      ⟨fun h ↦ ((permutationCycleOf_eq_iff σ).mp h).eq_of_right hi, fun h ↦ congrArg _ h⟩)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

/-- Products over all cycles can be expressed by Mathlib's cycle type and the fixed labels. -/
theorem prod_permutationCycleLength {M : Type*} [CommMonoid M] (g : ℕ → M) :
    (∏ c : PermutationCycle σ, g (permutationCycleLength σ c)) =
      (σ.cycleType.map g).prod * g 1 ^ (Fintype.card α - σ.cycleType.sum) := by
  classical
  let e := Equiv.ofBijective (cycleFromFactorOrFixed σ) (cycleFromFactorOrFixed_bijective σ)
  rw [← Fintype.prod_equiv e (fun x ↦ g (permutationCycleLength σ (cycleFromFactorOrFixed σ x)))
    (fun c ↦ g (permutationCycleLength σ c)) (fun _ ↦ rfl), Fintype.prod_sum_type]
  congr 1
  · calc
      _ = ∏ c : σ.cycleFactorsFinset, g ((c : Equiv.Perm α).support.card) := by
        refine Fintype.prod_congr _ _ fun c ↦ ?_
        change g (permutationCycleLength σ (permutationCycleOf σ (representative σ c))) =
          g ((c : Equiv.Perm α).support.card)
        rw [cycleLength_of_not_fixed σ (representative_not_fixed σ c), ← factor_eq_cycleOf σ c]
      _ = _ := by
        rw [Equiv.Perm.cycleType_def, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
        exact Finset.prod_coe_sort σ.cycleFactorsFinset (g ∘ Finset.card ∘ Equiv.Perm.support)
  · simp only [cycleFromFactorOrFixed, cycleLength_of_fixed σ (Function.mem_fixedPoints_iff.mp
      (Subtype.property _)), Finset.prod_const, Finset.card_univ, Equiv.Perm.card_fixedPoints]

/-- The permutation partition includes every singleton cycle in its parts. -/
theorem prod_permutationCycleLength_eq_partition {M : Type*} [CommMonoid M] (g : ℕ → M) :
    (∏ c : PermutationCycle σ, g (permutationCycleLength σ c)) =
      (σ.partition.parts.map g).prod := by
  rw [prod_permutationCycleLength, Equiv.Perm.parts_partition, Multiset.map_add,
    Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate, Equiv.Perm.sum_cycleType]

variable (K : Type*) [CommRing K]

end QtSelection.Geometry.Column
