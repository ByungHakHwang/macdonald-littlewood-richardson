import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.PowerSum

/-!
# Polarized coefficients of powers of linear cycle factors

The coefficient of a mixed monomial is the corresponding binomial
coefficient times the polarized power of the two coordinates.
-/

noncomputable section

namespace QtSelection.Geometry.CycleForm

open MvPolynomial

variable {R : Type*} [CommRing R]

private theorem linearForm_binomialTerm (x y : R) (i j m : ℕ) :
    (X false * C x) ^ i * (X true * C y) ^ j * (m : MvPolynomial Bool R) =
      monomial (Finsupp.single false i + Finsupp.single true j) (m * (x ^ i * y ^ j)) := by
  calc
    _ = C ((m : R) * (x ^ i * y ^ j)) * (X false ^ i * X true ^ j) := by
      simp only [mul_pow, map_mul, map_pow, map_natCast]
      ac_rfl
    _ = _ := by
      simp only [X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial, mul_one]

/-- The mixed coefficient of a power of the linear cycle form. -/
theorem coeff_linearForm_pow (x y : R) (a b : ℕ) :
    (linearForm (x, y) ^ (a + b)).coeff (Finsupp.single false a + Finsupp.single true b) =
      ((a + b).choose a : R) * (x ^ a * y ^ b) := by
  change ((X false * C x + X true * C y) ^ (a + b)).coeff _ = _
  rw [add_pow, coeff_sum]
  simp only [linearForm_binomialTerm]
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    have hne : Finsupp.single false i + Finsupp.single true (a + b - i) ≠
        Finsupp.single false a + Finsupp.single true b := by
      intro h
      exact hi (by simpa using congrArg (fun e : Bool →₀ ℕ ↦ e false) h)
    rw [coeff_monomial, ite_eq_right hne]
  · intro ha
    exact False.elim (ha (Finset.mem_range.mpr (by omega)))

end QtSelection.Geometry.CycleForm

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

/-- Polarization of the power sum of the universal linear cycle factors. -/
theorem coeff_sum_universalLinearForm_pow (S : Type u) [CommRing S] (n a b : ℕ) :
    (∑ i : OrderedLabel.{u} n, CycleForm.linearForm (universalOrderedPoint S i) ^ (a + b)).coeff
        (Finsupp.single false a + Finsupp.single true b) =
      ((a + b).choose a : OrderedCoordinateRing S n) * polarizedPowerSum S n a b := by
  rw [MvPolynomial.coeff_sum, polarizedPowerSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact CycleForm.coeff_linearForm_pow _ _ _ _

end QtSelection.Geometry.MonomialChart.Atlas
