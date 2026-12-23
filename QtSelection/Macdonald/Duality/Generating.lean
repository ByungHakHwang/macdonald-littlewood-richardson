module

public import QtSelection.Macdonald.Duality.ElementaryExpansion
public import QtSelection.Macdonald.PowerSumPairing.Generating
public import QtSelection.Macdonald.PowerSumPairing.Multiplicative

/-!
# The involution on the finite power-sum basis

In a stable degree range the power sums give a finite basis. The scaled
action on that basis is an isometry between the exchanged Macdonald
pairings and sends each generating polynomial (g_d) to (e_d).
-/

@[expose] public section

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial

variable {K : Type*} [Field K]

private theorem parameter_pow_sub_ne_zero (a : K) (ha : ∀ r : ℕ, 1 - a ^ (r + 1) ≠ 0)
    (r : ℕ) (hr : 0 < r) : 1 - a ^ r ≠ 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  exact ha s

private theorem pow_multiset_sum (x : K) (parts : Multiset ℕ) :
    x ^ parts.sum = (parts.map fun r ↦ x ^ r).prod := by
  induction parts using Multiset.induction_on with
  | empty => simp
  | cons a parts ih => simp [pow_add, ih]

private theorem power_coeff_inv_parameter (q t : K) (r : ℕ) (hr : 0 < r)
    (h₀ : q ≠ 0) (hq : 1 - q ^ r ≠ 0) (ht : 1 - t ^ r ≠ 0) :
    (-q⁻¹) ^ r * omegaPowerScale q t r * (((1 - t ^ r) / (1 - q ^ r)) / (r : K)) =
      ((1 - q⁻¹ ^ r) / (1 - q ^ r)) / (r : K) := by
  have hsign : (-1 : K) ^ r = -((-1 : K) ^ (r - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
    simp
  have hneg : (-q⁻¹) ^ r = -((-1 : K) ^ (r - 1)) * (q⁻¹) ^ r := by
    rw [← neg_one_mul q⁻¹, mul_pow, hsign]
  have hsub : powerSumWeight q⁻¹ q r = -((q⁻¹) ^ r) :=
    powerSumWeight_invParam q h₀ r hq
  have hsquare : ((-1 : K) ^ (r - 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simp
  have hcancel : powerSumWeight q t r * powerSumWeight t q r = 1 := by
    unfold powerSumWeight
    field_simp
  change (-q⁻¹) ^ r * omegaPowerScale q t r * (powerSumWeight t q r / (r : K)) =
    powerSumWeight q⁻¹ q r / (r : K)
  rw [hneg, omegaPowerScale, hsub]
  calc
    _ = -((q⁻¹) ^ r) * (((-1 : K) ^ (r - 1)) ^ 2) *
        (powerSumWeight q t r * powerSumWeight t q r) / (r : K) := by ring
    _ = _ := by rw [hsquare, hcancel, mul_one, mul_one]

variable [CharZero K]

private theorem cauchyPartCoeff_omega (q t : K) (h₀ : q ≠ 0)
    (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0) (ht : ∀ r : ℕ, 1 - t ^ (r + 1) ≠ 0)
    {d : ℕ} (rho : d.Partition) :
    (-q⁻¹) ^ d * (cauchyPartCoeff q t rho * omegaPartsScale q t rho.parts) =
      cauchyPartCoeff q q⁻¹ rho := by
  have hp : (-q⁻¹) ^ d =
      ∏ r ∈ Finset.Icc 1 d, ((-q⁻¹) ^ r) ^ rho.parts.count r := by
    rw [← prod_parts_by_multiplicity, ← pow_multiset_sum, rho.parts_sum]
  rw [hp, omegaPartsScale, prod_parts_by_multiplicity]
  unfold cauchyPartCoeff
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r hr
  have hpos := (Finset.mem_Icc.mp hr).1
  have hq' := parameter_pow_sub_ne_zero q hq r hpos
  have ht' := parameter_pow_sub_ne_zero t ht r hpos
  simp only [generatingExponent, PowerSeries.coeff_mk]
  calc
    _ = ((-q⁻¹) ^ r * omegaPowerScale q t r *
          (((1 - t ^ r) / (1 - q ^ r)) / (r : K))) ^ rho.parts.count r *
        algebraMap ℚ K (1 / ((rho.parts.count r).factorial : ℚ)) := by
      simp only [mul_pow]
      ring
    _ = _ := by rw [power_coeff_inv_parameter q t r hpos h₀ hq' ht']

/-- The degreewise Macdonald involution in the stable range d ≤ N. -/
def omegaHomogeneous (N d : ℕ) (hd : d ≤ N) (q t : K)
    (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0) (ht : ∀ r : ℕ, 1 - t ^ (r + 1) ≠ 0)
    (hdet : IsUnit ((TauCeti.msymmBasis (Fin N) K d).det (macdonaldGFamily (Fin N) q t d))) :
    TauCeti.symmetricHomogeneousSubmodule (Fin N) K d →ₗ[K]
      TauCeti.symmetricHomogeneousSubmodule (Fin N) K d :=
  diagonalBasisMap (powerSumBasis N d hd q t hq ht hdet)
    (fun rho ↦ omegaPartsScale q t rho.parts)

@[simp] theorem omegaHomogeneous_powerSumVector
    (N d : ℕ) (hd : d ≤ N) (q t : K)
    (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0) (ht : ∀ r : ℕ, 1 - t ^ (r + 1) ≠ 0)
    (hdet : IsUnit ((TauCeti.msymmBasis (Fin N) K d).det (macdonaldGFamily (Fin N) q t d)))
    (rho : d.Partition) :
    omegaHomogeneous N d hd q t hq ht hdet (powerSumVector N rho) =
      omegaPartsScale q t rho.parts • powerSumVector N rho := by
  unfold omegaHomogeneous
  exact (powerSumBasis_apply N d hd q t hq ht hdet rho) ▸ diagonalBasisMap_apply_basis _ _ rho

/-- The generating vector g_d in the finite homogeneous space. -/
def generatingVector (N d : ℕ) (q t : K) : TauCeti.symmetricHomogeneousSubmodule (Fin N) K d :=
  ⟨macdonaldG (Fin N) q t d, TauCeti.mem_symmetricHomogeneousSubmodule.mpr
    ⟨macdonaldG_isSymmetric q t d, isHomogeneous_macdonaldG q t d⟩⟩

omit [CharZero K] in
@[simp] theorem coe_generatingVector (N d : ℕ) (q t : K) :
    (generatingVector N d q t : MvPolynomial (Fin N) K) = macdonaldG (Fin N) q t d := rfl

/-- The Macdonald involution sends g_d to e_d on the finite symmetric space
in the stable range. -/
theorem omegaHomogeneous_generatingVector_eq_esymm
    (N d : ℕ) (hd : d ≤ N) (q t : K) (h₀ : q ≠ 0)
    (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0) (ht : ∀ r : ℕ, 1 - t ^ (r + 1) ≠ 0)
    (hdet : IsUnit ((TauCeti.msymmBasis (Fin N) K d).det (macdonaldGFamily (Fin N) q t d))) :
    (omegaHomogeneous N d hd q t hq ht hdet (generatingVector N d q t) : MvPolynomial (Fin N) K) =
      esymm (Fin N) K d := by
  let W := TauCeti.symmetricHomogeneousSubmodule (Fin N) K d
  let A := omegaHomogeneous N d hd q t hq ht hdet
  have hsum : generatingVector N d q t =
      ∑ rho : d.Partition, cauchyPartCoeff q t rho • powerSumVector N rho := by
    apply Subtype.ext
    simpa only [coe_generatingVector, Submodule.coe_sum, Submodule.coe_smul, powerSumVector]
      using macdonaldG_eq_sum_powerSumPart N d q t hq
  have hscalar : (-q⁻¹) ^ d ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero h₀))
  have hq1 : 1 - q ≠ 0 := by simpa using hq 0
  change ((A (generatingVector N d q t) : W) : MvPolynomial (Fin N) K) = _
  have hnz : (C ((-q⁻¹) ^ d) : MvPolynomial (Fin N) K) ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.C_injective (Fin N) K)).2 hscalar
  apply mul_left_cancel₀ hnz
  rw [← smul_eq_C_mul, ← smul_eq_C_mul,
    ← macdonaldG_invParam_eq_smul_esymm q h₀ hq1,
    macdonaldG_eq_sum_powerSumPart N d q q⁻¹ hq, hsum, map_sum]
  simp only [A, map_smul, omegaHomogeneous_powerSumVector, Submodule.coe_sum, Submodule.coe_smul,
    Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro rho _
  rw [cauchyPartCoeff_omega q t h₀ hq ht rho]
  rfl

/-- In the stable range the degreewise involution is an isometry from the
Macdonald pairing to its parameter exchange. -/
theorem omegaHomogeneous_preserves_pairing
    (N d : ℕ) (hd : d ≤ N) (q t : K)
    (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0) (ht : ∀ r : ℕ, 1 - t ^ (r + 1) ≠ 0)
    (hdet : IsUnit ((TauCeti.msymmBasis (Fin N) K d).det (macdonaldGFamily (Fin N) q t d)))
    (hswap : IsUnit ((TauCeti.msymmBasis (Fin N) K d).det (macdonaldGFamily (Fin N) t q d)))
    (x y : TauCeti.symmetricHomogeneousSubmodule (Fin N) K d) :
    macdonaldPairing hswap (omegaHomogeneous N d hd q t hq ht hdet x)
      (omegaHomogeneous N d hd q t hq ht hdet y) = macdonaldPairing hdet x y := by
  classical
  unfold omegaHomogeneous
  apply diagonalBasisMap_isometry _ _ (powerSumPartNorm q t) (powerSumPartNorm t q)
  · intro rho tau
    simpa only [powerSumBasis_apply] using
      macdonaldPairing_powerSumVector_eq N d hd q t hq hdet rho tau
  · intro rho tau
    simpa only [powerSumBasis_apply] using
      macdonaldPairing_powerSumVector_eq N d hd t q ht hswap rho tau
  · intro rho
    have hscale := omegaPartsScale_sq_mul_swap_weight q t rho.parts
      (fun r hr ↦ parameter_pow_sub_ne_zero q hq r (rho.parts_pos hr))
      (fun r hr ↦ parameter_pow_sub_ne_zero t ht r (rho.parts_pos hr))
    rw [powerSumPartNorm_eq_multiplicityFactor_mul, powerSumPartNorm_eq_multiplicityFactor_mul]
    change omegaPartsScale q t rho.parts ^ 2 *
        ((partitionMultiplicityFactor rho : K) * powerSumPartsWeight t q rho.parts) =
      (partitionMultiplicityFactor rho : K) * powerSumPartsWeight q t rho.parts
    rw [← hscale]
    ring

theorem omegaHomogeneous_mul (N d e : ℕ) (hsize : d + e ≤ N) (q t : K)
    (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0) (ht : ∀ r : ℕ, 1 - t ^ (r + 1) ≠ 0)
    (hdet : ∀ m, m ≤ N →
      IsUnit ((TauCeti.msymmBasis (Fin N) K m).det (macdonaldGFamily (Fin N) q t m)))
    (x : TauCeti.symmetricHomogeneousSubmodule (Fin N) K d)
    (y : TauCeti.symmetricHomogeneousSubmodule (Fin N) K e) :
    omegaHomogeneous N (d + e) hsize q t hq ht (hdet _ hsize) (multiplyHomogeneous N d e x y) =
      multiplyHomogeneous N d e
        (omegaHomogeneous N d (by omega) q t hq ht (hdet d (by omega)) x)
        (omegaHomogeneous N e (by omega) q t hq ht (hdet e (by omega)) y) := by
  apply diagonalBasisMap_mul_of_powerSumBasis
  all_goals
    intro rho
    exact powerSumBasis_apply _ _ _ _ _ _ _ _ _

omit [CharZero K] in
private theorem generatingProduct_homogeneous (N : ℕ) (q t : K) (parts : Multiset ℕ) :
    ((parts.map (macdonaldG (Fin N) q t)).prod).IsHomogeneous parts.sum := by
  induction parts using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero] using
      (isHomogeneous_one (Fin N) K)
  | cons r rest ih =>
    simpa using (isHomogeneous_macdonaldG (σ := Fin N) q t r).mul ih

omit [CharZero K] in
private theorem generatingProduct_symmetric (N : ℕ) (q t : K) (parts : Multiset ℕ) :
    ((parts.map (macdonaldG (Fin N) q t)).prod).IsSymmetric := by
  induction parts using Multiset.induction_on with
  | empty => exact IsSymmetric.one
  | cons r rest ih =>
    simpa using (macdonaldG_isSymmetric (σ := Fin N) q t r).mul ih

private def generatingProductVector (N d : ℕ) (q t : K)
    (parts : Multiset ℕ) (hdegree : parts.sum = d) :
    TauCeti.symmetricHomogeneousSubmodule (Fin N) K d :=
  ⟨(parts.map (macdonaldG (Fin N) q t)).prod, TauCeti.mem_symmetricHomogeneousSubmodule.mpr
    ⟨generatingProduct_symmetric N q t parts, hdegree ▸ generatingProduct_homogeneous N q t parts⟩⟩

private theorem omegaHomogeneous_generatingProductVector (N : ℕ) (q t : K) (h₀ : q ≠ 0)
    (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0) (ht : ∀ r : ℕ, 1 - t ^ (r + 1) ≠ 0)
    (hdet : ∀ d, d ≤ N →
      IsUnit ((TauCeti.msymmBasis (Fin N) K d).det (macdonaldGFamily (Fin N) q t d)))
    (parts : Multiset ℕ) (d : ℕ) (hdegree : parts.sum = d) (hsize : d ≤ N) :
    (omegaHomogeneous N d hsize q t hq ht (hdet d hsize)
      (generatingProductVector N d q t parts hdegree) : MvPolynomial (Fin N) K) =
      (parts.map (esymm (Fin N) K)).prod := by
  induction parts using Multiset.induction_on generalizing d with
  | empty =>
    change 0 = d at hdegree
    subst d
    have heq : generatingProductVector N 0 q t 0 rfl = generatingVector N 0 q t := by
      apply Subtype.ext
      simp [generatingProductVector]
    rw [heq, omegaHomogeneous_generatingVector_eq_esymm N 0 _ q t h₀ hq ht, esymm_zero]
    simp
  | cons r rest ih =>
    have hd : r + rest.sum = d := (Multiset.sum_cons r rest).symm.trans hdegree
    cases hd
    let x := generatingVector N r q t
    let y := generatingProductVector N rest.sum q t rest rfl
    have heq : generatingProductVector N (r + rest.sum) q t (r ::ₘ rest) (by simp) =
        multiplyHomogeneous N r rest.sum x y := by
      apply Subtype.ext
      simp only [generatingProductVector, Multiset.map_cons, Multiset.prod_cons, x, y]
      rfl
    rw [heq, omegaHomogeneous_mul N r rest.sum hsize q t hq ht hdet]
    change ((omegaHomogeneous N r _ q t hq ht _ x : MvPolynomial (Fin N) K) *
        (omegaHomogeneous N rest.sum _ q t hq ht _ y : MvPolynomial (Fin N) K)) = _
    rw [omegaHomogeneous_generatingVector_eq_esymm N r _ q t h₀ hq ht,
      ih rest.sum rfl (by omega)]
    simp

/-- The full generating basis indexed by partitions is sent to products of
elementary symmetric functions. -/
theorem omegaHomogeneous_macdonaldGFamily_eq_esymmPart
    (N d : ℕ) (hsize : d ≤ N) (q t : K) (h₀ : q ≠ 0)
    (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0) (ht : ∀ r : ℕ, 1 - t ^ (r + 1) ≠ 0)
    (hdet : ∀ m, m ≤ N →
      IsUnit ((TauCeti.msymmBasis (Fin N) K m).det (macdonaldGFamily (Fin N) q t m)))
    (rho : {rho : d.Partition // rho.parts.card ≤ Fintype.card (Fin N)}) :
    (omegaHomogeneous N d hsize q t hq ht (hdet d hsize)
      (macdonaldGFamily (Fin N) q t d rho) : MvPolynomial (Fin N) K) =
      esymmPart (Fin N) K rho.val :=
  omegaHomogeneous_generatingProductVector N q t h₀ hq ht hdet rho.val.parts d
    rho.val.parts_sum hsize

end QtSelection.Macdonald
