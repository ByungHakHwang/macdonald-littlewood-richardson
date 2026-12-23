import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient

/-!
# Polarized power sums of ordered plane points

Each summand uses the two coordinates of a single label.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

/-- The polarized power sum of bidegree `(a, b)` on ordered plane points. -/
def polarizedPowerSum (S : Type u) [CommRing S] (n a b : ℕ) : OrderedCoordinateRing S n :=
  ∑ i : OrderedLabel.{u} n,
    MvPolynomial.X (i, false) ^ a * MvPolynomial.X (i, true) ^ b

/-- An algebra over a rational coefficient ring can cancel a positive integer factor. -/
theorem mem_subalgebra_of_natCast_mul_mem {S A : Type*} [CommRing S] [Algebra ℚ S]
    [Ring A] [Algebra S A] (K : Subalgebra S A) {c : ℕ} (hc : c ≠ 0) {x : A}
    (hx : (c : A) * x ∈ K) : x ∈ K := by
  let r : S := algebraMap ℚ S (c : ℚ)⁻¹
  have hcancel : algebraMap S A r * (c : A) = 1 := by
    calc
      algebraMap S A r * (c : A) =
          algebraMap S A (algebraMap ℚ S ((c : ℚ)⁻¹ * (c : ℚ))) := by simp [r]
      _ = 1 := by rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hc), map_one, map_one]
  have h := mul_mem (K.algebraMap_mem r) hx
  rwa [← mul_assoc, hcancel, one_mul] at h

end QtSelection.Geometry.MonomialChart.Atlas
