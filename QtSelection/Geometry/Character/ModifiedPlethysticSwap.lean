import QtSelection.Geometry.Character.ModifiedUniqueness

/-!
# Plethystic comparison of the two modified Macdonald support tests

The ordinary power-sum sign converts each upper support test to the
appropriate lower dominance condition. On the horizontal twist it gives
the generic Macdonald involution of the ordinary coordinates. On the
inverse vertical twist it gives the ordinary coordinates times a scalar.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open QtSelection.Macdonald

variable {N d : ℕ}

private abbrev V (N d : ℕ) := TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField d

/-- The sign of the cycle lengths of a partition. -/
def plethysticCycleSign (p : d.Partition) : QTField :=
  (p.parts.map fun r ↦ (-1 : QTField) ^ (r - 1)).prod

/-- The ordinary symmetric-function involution on stable power sums. -/
def classicalOmega (h : d ≤ N) : V N d →ₗ[QTField] V N d :=
  (genericPowerSumBasis N d h).constr QTField
    (fun i ↦ plethysticCycleSign i • genericPowerSumBasis N d h i)

@[simp]
theorem classicalOmega_basis (h : d ≤ N) (i : d.Partition) :
    classicalOmega h (genericPowerSumBasis N d h i) =
      plethysticCycleSign i • genericPowerSumBasis N d h i :=
  Module.Basis.constr_basis _ _ _ i

private theorem repr_of_basisScale {ι A : Type*} [DecidableEq ι]
    [AddCommMonoid A] [Module QTField A] (b : Module.Basis ι QTField A)
    (D : A →ₗ[QTField] A) (s : ι → QTField) (hD : ∀ i, D (b i) = s i • b i) (x : A) (i : ι) :
    b.repr (D x) i = s i * b.repr x i := by
  let f := (b.coord i).comp D
  have he : f = s i • b.coord i := by
    apply b.ext
    intro j
    change b.repr (D (b j)) i = s i • b.repr (b j) i
    rw [hD, map_smul, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      Module.Basis.repr_self_apply]
    by_cases h : i = j
    · subst j
      rfl
    · simp [Ne.symm h]
  exact DFunLike.congr_fun he x

@[simp]
theorem repr_classicalOmega (h : d ≤ N) (x : V N d) (p : d.Partition) :
    (genericPowerSumBasis N d h).repr (classicalOmega h x) p =
      plethysticCycleSign p * (genericPowerSumBasis N d h).repr x p :=
  repr_of_basisScale _ _ _ (classicalOmega_basis h) x p

private theorem repr_genericOmega (h : d ≤ N) (x : V N d) (p : d.Partition) :
    (genericPowerSumBasis N d h).repr (genericOmega h x) p =
      omegaPartsScale qParameter tParameter p.parts * (genericPowerSumBasis N d h).repr x p :=
  by
    apply repr_of_basisScale
    intro r
    rw [genericPowerSumBasis_apply]
    exact omegaHomogeneous_powerSumVector N d h qParameter tParameter
      one_sub_qParameter_pow_ne_zero one_sub_tParameter_pow_ne_zero
      MvPolynomial.isUnit_det_macdonaldGFamily_fractionRing r

private theorem partsScale_mul_plethysticWeight_t (p : d.Partition) :
    omegaPartsScale qParameter tParameter p.parts * plethysticMultiplyWeight tParameter p =
      plethysticCycleSign p * plethysticMultiplyWeight qParameter p := by
  unfold omegaPartsScale plethysticMultiplyWeight plethysticCycleSign
  rw [← Multiset.prod_map_mul, ← Multiset.prod_map_mul]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro r hr
  have ht : 1 - tParameter ^ r ≠ 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (p.parts_pos hr).ne'
    exact one_sub_tParameter_pow_ne_zero k
  unfold omegaPowerScale powerSumWeight
  rw [mul_assoc, div_mul_cancel₀ _ ht]

/-- Applying the ordinary involution after the horizontal twist is equivalent
to applying the Macdonald involution after removing the vertical denominator. -/
theorem genericOmega_plethysticMultiplyVector_t (h : d ≤ N) (a : d.Partition → QTField) :
    genericOmega h (plethysticMultiplyVector N tParameter a) =
      classicalOmega h (plethysticMultiplyVector N qParameter a) := by
  apply (genericPowerSumBasis N d h).repr.injective
  ext p
  rw [repr_genericOmega, repr_classicalOmega, repr_plethysticMultiplyVector,
    repr_plethysticMultiplyVector, ← mul_assoc, partsScale_mul_plethysticWeight_t, mul_assoc]

private theorem sign_mul_one_sub_inv_t_pow (r : ℕ) (hr : 0 < r) :
    (-1 : QTField) ^ (r - 1) * (1 - (tParameter⁻¹) ^ r) =
      (-tParameter⁻¹) ^ r * (1 - tParameter ^ r) := by
  have hInv : (tParameter⁻¹) ^ r * tParameter ^ r = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ tParameter_ne_zero, one_pow]
  have hs : (-1 : QTField) ^ (r - 1) * (-1) = (-1 : QTField) ^ r := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  rw [← neg_one_mul (tParameter⁻¹), mul_pow, ← hs]
  calc
    _ = (-1 : QTField) ^ (r - 1) * ((tParameter⁻¹) ^ r * tParameter ^ r - (tParameter⁻¹) ^ r) := by
      rw [hInv]
    _ = _ := by ring

private theorem sign_mul_plethysticWeight_inv_t (p : d.Partition) :
    plethysticCycleSign p * plethysticMultiplyWeight tParameter⁻¹ p =
      (-tParameter⁻¹) ^ d * plethysticMultiplyWeight tParameter p := by
  unfold plethysticCycleSign plethysticMultiplyWeight
  have hp : (p.parts.map fun r ↦ (-tParameter⁻¹) ^ r).prod = (-tParameter⁻¹) ^ d := by
    rw [multiset_prod_powers, p.parts_sum]
  rw [← hp, ← Multiset.prod_map_mul, ← Multiset.prod_map_mul]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro r hr
  exact sign_mul_one_sub_inv_t_pow r (p.parts_pos hr)

/-- Applying the ordinary involution after the inverse vertical twist
produces the ordinary vector up to the indicated nonzero scalar. -/
theorem classicalOmega_plethysticMultiplyVector_t_inv (h : d ≤ N) (a : d.Partition → QTField) :
    classicalOmega h (plethysticMultiplyVector N tParameter⁻¹ a) =
      (-tParameter⁻¹) ^ d • plethysticMultiplyVector N tParameter a := by
  apply (genericPowerSumBasis N d h).repr.injective
  ext p
  rw [repr_classicalOmega, repr_plethysticMultiplyVector, map_smul, Finsupp.smul_apply, smul_eq_mul,
    repr_plethysticMultiplyVector, ← mul_assoc, sign_mul_plethysticWeight_inv_t, mul_assoc]

end QtSelection.Geometry.Character
