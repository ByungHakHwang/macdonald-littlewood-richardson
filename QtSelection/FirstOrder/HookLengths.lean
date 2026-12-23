import QtSelection.FirstOrder.Weights
import QtSelection.Hook

/-!
# Extracting hook-length exponents from a diagonal derivative

The diagonal derivative of each signed hook is indexed by its total hook length.
A finite exponent table therefore gives a weighted sum indexed by hook length.
The rational independence of the weights recovers the sum of exponents in each
length fibre.
-/

namespace QtSelection.FirstOrder

/-- Add the signed hook exponents in every fibre of the hook-length map. -/
noncomputable def hookLengthExponents (β : Hook →₀ ℤ) : ℕ →₀ ℤ :=
  β.mapDomain hookDegree

/-- The hook-length exponent is the sum over the hooks of that length. -/
theorem hookLengthExponents_apply (β : Hook →₀ ℤ) (r : ℕ) :
    hookLengthExponents β r = ∑ h ∈ β.support with hookDegree h = r, β h := by
  simp only [hookLengthExponents, Finsupp.mapDomain_apply, Finsupp.sum,
    Finsupp.single_apply, Finset.sum_filter]

@[simp]
theorem hookLengthExponents_zero (β : Hook →₀ ℤ) : hookLengthExponents β 0 = 0 := by
  rw [hookLengthExponents_apply, Finset.sum_filter]
  apply Finset.sum_eq_zero
  intro h _
  exact ite_eq_right (by simp [hookDegree])

/-- The rational function represented by finite integer weight coefficients. -/
noncomputable def weightSum (φ : ℕ →₀ ℤ) : RatFunc ℚ :=
  φ.sum fun r n => (n : RatFunc ℚ) * weight r

/-- The weighted sum may be grouped according to the hook lengths. -/
theorem weightSum_hookLengthExponents (β : Hook →₀ ℤ) :
    weightSum (hookLengthExponents β) =
      β.sum (fun h n => (n : RatFunc ℚ) * weight (hookDegree h)) := by
  unfold weightSum hookLengthExponents
  apply Finsupp.sum_mapDomain_index
  · intro r
    simp
  · intro r n m
    simp [add_mul]

/-- Equality of weighted sums yields equality of every positive-index coefficient. -/
theorem coeff_eq_of_weightSum_eq {φ ψ : ℕ →₀ ℤ}
    (heq : weightSum φ = weightSum ψ) (r : ℕ) (hr : 0 < r) : φ r = ψ r := by
  let indices := insert r (φ.support ∪ ψ.support)
  have hφ : φ.support ⊆ indices :=
    Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert ..)
  have hψ : ψ.support ⊆ indices :=
    Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert ..)
  have hw (f : ℕ →₀ ℤ) (hf : f.support ⊆ indices) :
      weightSum f = ∑ i ∈ indices, ((f i : ℚ) : RatFunc ℚ) * weight i := by
    unfold weightSum
    simpa only [Rat.cast_intCast] using
      Finsupp.sum_of_support_subset f hf (fun i (n : ℤ) => (n : RatFunc ℚ) * weight i)
        (fun _ _ => by simp)
  rw [hw φ hφ, hw ψ hψ] at heq
  have h : (φ r : ℚ) = (ψ r : ℚ) := eq_of_sum_weight_eq heq r (Finset.mem_insert_self ..) hr
  exact Rat.intCast_injective h

end QtSelection.FirstOrder
