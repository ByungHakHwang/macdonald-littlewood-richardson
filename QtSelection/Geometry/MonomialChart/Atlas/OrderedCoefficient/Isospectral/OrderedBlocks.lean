import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient

/-!
# Concatenation of ordered point configurations

The characteristic form of the concatenation is the product of the forms
of the two blocks, with all multiplicities retained.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u v

variable {n m : ℕ} {V : Type v}

/-- List the labels of the first block, followed by the labels of the second. -/
def orderedAppend (p : OrderedLabel.{u} n → V) (q : OrderedLabel.{u} m → V) :
    OrderedLabel.{u} (n + m) → V :=
  fun k ↦ Fin.append (fun i ↦ p ⟨i⟩) (fun j ↦ q ⟨j⟩) k.down

@[simp]
theorem orderedAppend_castAdd (p : OrderedLabel.{u} n → V) (q : OrderedLabel.{u} m → V)
    (i : OrderedLabel.{u} n) : orderedAppend p q ⟨Fin.castAdd m i.down⟩ = p i := by
  simp [orderedAppend]

@[simp]
theorem orderedAppend_natAdd (p : OrderedLabel.{u} n → V) (q : OrderedLabel.{u} m → V)
    (j : OrderedLabel.{u} m) : orderedAppend p q ⟨Fin.natAdd n j.down⟩ = q j := by
  simp [orderedAppend]

variable {R : Type u}

private theorem orderedCycle_eq_sum_singleton (p : OrderedLabel.{u} n → R × R) :
    orderedCycle p = ∑ i : Fin n, ({p ⟨i⟩} : Multiset (R × R)) := by
  calc
    orderedCycle p = ∑ i : OrderedLabel.{u} n, ({p i} : Multiset (R × R)) := by
      rw [← Multiset.sum_map_singleton (orderedCycle p), orderedCycle, Multiset.map_map]
      rfl
    _ = ∑ i : Fin n, ({p ⟨i⟩} : Multiset (R × R)) :=
      Fintype.sum_equiv Equiv.ulift _ _ (fun _ ↦ rfl)

/-- Forgetting labels sends concatenation to addition of effective cycles. -/
theorem orderedCycle_orderedAppend (p : OrderedLabel.{u} n → R × R)
    (q : OrderedLabel.{u} m → R × R) :
    orderedCycle (orderedAppend p q) = orderedCycle p + orderedCycle q := by
  rw [orderedCycle_eq_sum_singleton, orderedCycle_eq_sum_singleton, orderedCycle_eq_sum_singleton,
    Fin.sum_univ_add]
  simp [orderedAppend]

/-- Multiplication of characteristic forms realizes the concatenation of labels. -/
theorem orderedPointForm_orderedAppend [CommRing R] (p : OrderedLabel.{u} n → R × R)
    (q : OrderedLabel.{u} m → R × R) :
    orderedPointForm (orderedAppend p q) = orderedPointForm p * orderedPointForm q := by
  simp only [orderedPointForm, orderedCycle_orderedAppend, CycleForm.cyclePolynomial,
    Multiset.map_add, Multiset.prod_add]

end QtSelection.Geometry.MonomialChart.Atlas
