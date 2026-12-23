module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import QtSelection.Jack.Deformation
public import QtSelection.Macdonald.PowerSumPairing.Orthogonality

/-!
# The local power-sum pairing for the Jack limit

After the common deformation factor has been canceled in each power-sum
weight, the finite degree Macdonald pairing takes values in the localization
at polynomials with nonzero constant term. Its residue is the Jack pairing.
-/

@[expose] public section

noncomputable section

namespace QtSelection.Jack

open scoped Polynomial
open Polynomial (C X)
open MvPolynomial (macdonaldGFamily macdonaldPairing)
open QtSelection.Macdonald

variable {K : Type*} [Field K]

/-- A regular denominator for specialization at the origin of the deformation. -/
def regularDenominators (K : Type*) [Field K] : Submonoid K[X] :=
  (nonZeroDivisors K).comap (Polynomial.evalRingHom 0)

/-- Rational functions that are regular at the origin of the deformation. -/
abbrev LocalRing (K : Type*) [Field K] := Localization (regularDenominators K)

@[simp]
theorem mem_regularDenominators (p : K[X]) :
    p ∈ regularDenominators K ↔ p.coeff 0 ≠ 0 := by
  change p.eval 0 ∈ nonZeroDivisors K ↔ _
  rw [Polynomial.coeff_zero_eq_eval_zero, mem_nonZeroDivisors_iff_ne_zero]

theorem eval_isUnit (s : regularDenominators K) :
    IsUnit (Polynomial.evalRingHom 0 s.1) :=
  isUnit_iff_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp s.2)

/-- Evaluation at the origin of the deformation. -/
def residue : LocalRing K →+* K :=
  IsLocalization.lift eval_isUnit

@[simp]
theorem residue_algebraMap (p : K[X]) :
    residue (algebraMap K[X] (LocalRing K) p) = p.coeff 0 := by
  rw [residue, IsLocalization.lift_eq, Polynomial.coeff_zero_eq_eval_zero]
  rfl

theorem residue_fraction (p : K[X]) (s : regularDenominators K) :
    residue (IsLocalization.mk' (LocalRing K) p s) = p.coeff 0 / s.1.coeff 0 := by
  refine (IsLocalization.lift_mk'_spec (S := LocalRing K) eval_isUnit _ _ _).mpr ?_
  change p.eval 0 = s.1.eval 0 * (p.coeff 0 / s.1.coeff 0)
  rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero]
  field_simp [(mem_regularDenominators _).mp s.2]

theorem isUnit_of_residue_ne_zero (v : LocalRing K) (hv : residue v ≠ 0) : IsUnit v := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (regularDenominators K) v
  have hne : a.coeff 0 ≠ 0 := by
    intro ha
    have h := congrArg residue hab
    simp only [map_mul, residue_algebraMap, ha] at h
    exact mul_ne_zero hv ((mem_regularDenominators _).mp b.2) h
  have hu := IsLocalization.map_units (LocalRing K)
    (⟨a, (mem_regularDenominators _).mpr hne⟩ : regularDenominators K)
  have hm : IsUnit (v * algebraMap K[X] (LocalRing K) b.1) := hab ▸ hu
  exact isUnit_of_mul_isUnit_left hm

theorem ratFunc_isUnit (s : regularDenominators K) :
    IsUnit (algebraMap K[X] (RatFunc K) s.1) := by
  apply isUnit_iff_ne_zero.mpr
  apply RatFunc.algebraMap_ne_zero
  intro h
  exact (mem_regularDenominators _).mp s.2 (by simp [h])

/-- Embed regular functions into the full rational function field. -/
def toRatFunc : LocalRing K →+* RatFunc K :=
  IsLocalization.lift ratFunc_isUnit

theorem toRatFunc_injective : Function.Injective (toRatFunc (K := K)) := by
  apply (IsLocalization.lift_injective_iff ratFunc_isUnit).mpr
  intro x y
  have h := IsLocalization.injective (S := LocalRing K)
    (show regularDenominators K ≤ nonZeroDivisors K[X] from fun p hp ↦
      mem_nonZeroDivisors_iff_ne_zero.mpr fun h ↦
        (mem_regularDenominators p).mp hp (by simp [h]))
  rw [h.eq_iff, (RatFunc.algebraMap_injective K).eq_iff]

@[simp]
theorem toRatFunc_algebraMap (p : K[X]) :
    toRatFunc (algebraMap K[X] (LocalRing K) p) = algebraMap K[X] (RatFunc K) p :=
  IsLocalization.lift_eq ratFunc_isUnit p

theorem toRatFunc_fraction (p : K[X]) (s : regularDenominators K) :
    toRatFunc (IsLocalization.mk' (LocalRing K) p s) =
      algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) s.1 := by
  apply (IsLocalization.lift_mk'_spec (S := LocalRing K) ratFunc_isUnit _ _ _).mpr
  field_simp [(ratFunc_isUnit s).ne_zero]

/-- The rational function obtained by substituting (q=1+αu). -/
def deformedQ (alpha : K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (1 + C alpha * X)

/-- The rational function obtained by substituting (t=1+u). -/
def deformedT (K : Type*) [Field K] : RatFunc K :=
  algebraMap K[X] (RatFunc K) (1 + X)

variable [CharZero K]

theorem normalizedDenominator_mem (alpha : K) {r : ℕ} (hr : 0 < r) :
    normalizedFactor alpha 0 r ∈ regularDenominators K := by
  rw [mem_regularDenominators, normalizedFactor_coeff_zero, Nat.cast_zero, mul_zero, zero_add]
  exact Nat.cast_ne_zero.mpr hr.ne'

/-- The power-sum ratio after cancellation of the common linear factor. -/
def deformedPowerSumWeight (alpha : K) (r : ℕ) : LocalRing K :=
  if hr : 0 < r then
    IsLocalization.mk' (LocalRing K) (normalizedFactor alpha r 0)
      ⟨normalizedFactor alpha 0 r, normalizedDenominator_mem alpha hr⟩
  else 0

@[simp]
theorem residue_deformedPowerSumWeight (alpha : K) {r : ℕ} (hr : 0 < r) :
    residue (deformedPowerSumWeight alpha r) = alpha := by
  rw [deformedPowerSumWeight, dite_eq_left hr, residue_fraction]
  exact powerSum_weight_specialization alpha hr

theorem toRatFunc_deformedPowerSumWeight (alpha : K) (r : ℕ) :
    toRatFunc (deformedPowerSumWeight alpha r) =
      (1 - deformedQ alpha ^ r) / (1 - deformedT K ^ r) := by
  by_cases hr : 0 < r
  · rw [deformedPowerSumWeight, dite_eq_left hr, toRatFunc_fraction]
    dsimp only
    let f := algebraMap K[X] (RatFunc K)
    have hq : 1 - deformedQ alpha ^ r = -f X * f (normalizedFactor alpha r 0) := by
      rw [neg_mul, ← map_mul, X_mul_normalizedFactor, deformedQ]
      simp [f, neg_sub]
    have ht : 1 - deformedT K ^ r = -f X * f (normalizedFactor alpha 0 r) := by
      rw [neg_mul, ← map_mul, X_mul_normalizedFactor, deformedT]
      simp [f, neg_sub]
    rw [hq, ht]
    exact (mul_div_mul_left _ _
      (neg_ne_zero.mpr (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero))).symm
  · have hr' : r = 0 := by omega
    subst r
    simp [deformedPowerSumWeight]

/-- The norm of a power-sum partition along the Jack deformation. -/
def deformedPartNorm (alpha : K) {d : ℕ} (rho : d.Partition) : LocalRing K :=
  (partitionMultiplicityFactor rho : LocalRing K) *
    (rho.parts.map (deformedPowerSumWeight alpha)).prod

/-- The norm of a power-sum partition for the Jack pairing. -/
def jackPartNorm (alpha : K) {d : ℕ} (rho : d.Partition) : K :=
  (partitionMultiplicityFactor rho : K) * alpha ^ rho.parts.card

@[simp]
theorem residue_deformedPartNorm (alpha : K) {d : ℕ} (rho : d.Partition) :
    residue (deformedPartNorm alpha rho) = jackPartNorm alpha rho := by
  simp only [deformedPartNorm, jackPartNorm, map_mul, map_natCast, map_multiset_prod,
    Multiset.map_map]
  congr 1
  have h : rho.parts.map (residue ∘ deformedPowerSumWeight alpha) =
      rho.parts.map (fun _ ↦ alpha) := by
    apply Multiset.map_congr rfl
    intro r hr
    exact residue_deformedPowerSumWeight alpha (rho.parts_pos hr)
  rw [h, Multiset.map_const', Multiset.prod_replicate]

@[simp]
theorem toRatFunc_deformedPartNorm (alpha : K) {d : ℕ} (rho : d.Partition) :
    toRatFunc (deformedPartNorm alpha rho) =
      powerSumPartNorm (deformedQ alpha) (deformedT K) rho := by
  simp [deformedPartNorm, powerSumPartNorm_eq_multiplicityFactor_mul, map_multiset_prod,
    toRatFunc_deformedPowerSumWeight]

/-- A diagonal bilinear form on the coordinates indexed by partitions. -/
def weightedPairing {R : Type*} [CommRing R] {d : ℕ} (w : d.Partition → R) :
    LinearMap.BilinForm R (d.Partition → R) :=
  LinearMap.mk₂ R
    (fun x y ↦ ∑ rho, w rho * x rho * y rho)
    (by intro x y z; simp [mul_add, add_mul, Finset.sum_add_distrib])
    (by intro c x y; simp [Finset.mul_sum, smul_eq_mul, mul_left_comm, ← mul_assoc])
    (by intro x y z; simp [mul_add, Finset.sum_add_distrib])
    (by intro c x y; simp [Finset.mul_sum, smul_eq_mul, mul_left_comm, mul_assoc])

@[simp]
theorem weightedPairing_apply {R : Type*} [CommRing R] {d : ℕ} (w : d.Partition → R)
    (x y : d.Partition → R) :
    weightedPairing w x y = ∑ rho, w rho * x rho * y rho := rfl

theorem map_weightedPairing {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (w x y : d.Partition → R) :
    f (weightedPairing w x y) = weightedPairing (f ∘ w) (f ∘ x) (f ∘ y) := by
  simp [map_sum]

/-- The Macdonald pairing along the linear deformation, with coordinates in the local ring. -/
def deformedPairing (alpha : K) (d : ℕ) :
    LinearMap.BilinForm (LocalRing K) (d.Partition → LocalRing K) :=
  weightedPairing (deformedPartNorm alpha)

/-- The Jack pairing on partition-indexed power-sum coordinates. -/
def jackPairing (alpha : K) (d : ℕ) : LinearMap.BilinForm K (d.Partition → K) :=
  weightedPairing (jackPartNorm alpha)

theorem residue_deformedPairing (alpha : K) {d : ℕ} (x y : d.Partition → LocalRing K) :
    residue (deformedPairing alpha d x y) =
      jackPairing alpha d (residue ∘ x) (residue ∘ y) := by
  rw [deformedPairing, map_weightedPairing]
  simp [jackPairing]

theorem toRatFunc_deformedPairing (alpha : K) {d : ℕ} (x y : d.Partition → LocalRing K) :
    toRatFunc (deformedPairing alpha d x y) =
      weightedPairing (powerSumPartNorm (deformedQ alpha) (deformedT K))
        (toRatFunc ∘ x) (toRatFunc ∘ y) := by
  rw [deformedPairing, map_weightedPairing]
  simp

/-- The finite Macdonald pairing, expressed in its power-sum coordinates. -/
theorem macdonaldPairing_eq_weightedPairing_repr (N d : ℕ) (hd : d ≤ N) (q t : K)
    (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0) (ht : ∀ r : ℕ, 1 - t ^ (r + 1) ≠ 0)
    (hdet : IsUnit ((TauCeti.msymmBasis (Fin N) K d).det (macdonaldGFamily (Fin N) q t d)))
    (x y : TauCeti.symmetricHomogeneousSubmodule (Fin N) K d) :
    macdonaldPairing hdet x y = weightedPairing (powerSumPartNorm q t)
      ((powerSumBasis N d hd q t hq ht hdet).equivFun x)
      ((powerSumBasis N d hd q t hq ht hdet).equivFun y) := by
  classical
  let b := powerSumBasis N d hd q t hq ht hdet
  have h : macdonaldPairing hdet =
      LinearMap.BilinForm.congr b.equivFun.symm (weightedPairing (powerSumPartNorm q t)) := by
    apply LinearMap.BilinForm.ext_basis b
    intro rho tau
    simp only [b, powerSumBasis_apply] at ⊢
    rw [macdonaldPairing_powerSumVector_eq N d hd q t hq hdet,
      LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm]
    simp only [weightedPairing_apply, ← powerSumBasis_apply N d hd q t hq ht hdet,
      Module.Basis.equivFun_self]
    rw [Finset.sum_eq_single rho]
    · by_cases hr : rho = tau <;> simp [hr, eq_comm]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [h, LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm]

end QtSelection.Jack
