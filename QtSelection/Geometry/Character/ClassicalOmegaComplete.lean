import QtSelection.Macdonald.Duality.Generating
import QtSelection.Macdonald.Norm.UniversalEvaluation

/-!
# Classical omega on complete symmetric products

The generating polynomials specialize to complete symmetric functions when
the two parameters coincide. In the stable range the Macdonald involution at
those parameters has the classical power-sum signs.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open MvPolynomial QtSelection.Macdonald

variable {N d : ℕ}

private abbrev V (N d : ℕ) :=
  TauCeti.symmetricHomogeneousSubmodule (Fin N) QTField d

/-- With equal parameters and nonzero deformation factors, the Macdonald
generating family is the complete symmetric family. -/
theorem macdonaldGFamily_eq_zero_zero_of_same (σ : Type*) [Fintype σ] [DecidableEq σ]
    {K : Type*} [Field K] (q : K) (hq : ∀ r : ℕ, 1 - q ^ (r + 1) ≠ 0) (d : ℕ) :
    macdonaldGFamily σ q q d = macdonaldGFamily σ (0 : K) 0 d := by
  have hCoeff (k : ℕ) : macdonaldGCoeff q q k = macdonaldGCoeff (0 : K) 0 k := by
    rw [macdonaldGCoeff_eq_prod_div, macdonaldGCoeff_zero_zero]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    rw [← pow_succ', div_self (hq r)]
  have hG (k : ℕ) : macdonaldG σ q q k = macdonaldG σ (0 : K) 0 k := by
    ext a
    simp only [coeff_macdonaldG, hCoeff]
  funext p
  apply Subtype.ext
  simp only [coe_macdonaldGFamily, macdonaldGPart, hG]

private theorem qDiagonal_det_isUnit (N d : ℕ) :
    IsUnit ((TauCeti.msymmBasis (Fin N) QTField d).det
      (macdonaldGFamily (Fin N) qParameter qParameter d)) := by
  rw [macdonaldGFamily_eq_zero_zero_of_same (Fin N) qParameter one_sub_qParameter_pow_ne_zero d]
  exact isUnit_det_macdonaldGFamily_zero_zero

private theorem omegaPartsScale_qDiagonal (p : d.Partition) :
    omegaPartsScale qParameter qParameter p.parts =
      (p.parts.map fun r ↦ (-1 : QTField) ^ (r - 1)).prod := by
  unfold omegaPartsScale
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro r hr
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (p.parts_pos hr).ne'
  rw [omegaPowerScale, powerSumWeight, div_self (one_sub_qParameter_pow_ne_zero j), mul_one]

/-- The complete symmetric product as a vector in the stable homogeneous
space. -/
def completeVector (h : d ≤ N) (p : d.Partition) : V N d :=
  macdonaldGFamily (Fin N) (0 : QTField) 0 d ((unrestrictedPartitions N d h).symm p)

@[simp]
theorem coe_completeVector (h : d ≤ N) (p : d.Partition) :
    (completeVector h p : MvPolynomial (Fin N) QTField) = hsymmPart (Fin N) QTField p :=
  macdonaldGPart_zero_zero (σ := Fin N) p

/-- A linear map with the classical signs on the power-sum basis sends every
complete symmetric product to the corresponding elementary product. -/
theorem coe_signedPowerSumMap_completeVector (h : d ≤ N)
    (ω : V N d →ₗ[QTField] V N d)
    (hω : ∀ p : d.Partition,
      ω (genericPowerSumBasis N d h p) =
        (p.parts.map fun r ↦ (-1 : QTField) ^ (r - 1)).prod • genericPowerSumBasis N d h p)
    (p : d.Partition) :
    (ω (completeVector h p) : MvPolynomial (Fin N) QTField) = esymmPart (Fin N) QTField p := by
  let w := omegaHomogeneous N d h qParameter qParameter one_sub_qParameter_pow_ne_zero
    one_sub_qParameter_pow_ne_zero (qDiagonal_det_isUnit N d)
  have hw : w = ω := by
    apply (genericPowerSumBasis N d h).ext
    intro r
    rw [hω, genericPowerSumBasis_apply]
    change omegaHomogeneous N d h qParameter qParameter one_sub_qParameter_pow_ne_zero
      one_sub_qParameter_pow_ne_zero (qDiagonal_det_isUnit N d) (powerSumVector N r) = _
    rw [omegaHomogeneous_powerSumVector, omegaPartsScale_qDiagonal]
  rw [← hw, completeVector,
    ← macdonaldGFamily_eq_zero_zero_of_same (Fin N) qParameter one_sub_qParameter_pow_ne_zero d]
  exact omegaHomogeneous_macdonaldGFamily_eq_esymmPart N d h qParameter qParameter
    qParameter_ne_zero one_sub_qParameter_pow_ne_zero one_sub_qParameter_pow_ne_zero
    (fun m _ ↦ qDiagonal_det_isUnit N m)
    ((unrestrictedPartitions N d h).symm p)

end QtSelection.Geometry.Character
