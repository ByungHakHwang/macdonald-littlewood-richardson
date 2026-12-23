module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Power-sum Macdonald involution

The power-sum action uses the scalar
`(-1)^(r-1) (1-q^r)/(1-t^r)` in degree `r`. Its product with the scalar
for the reversed parameters is one. The square of this scalar changes the
reversed power-sum pairing to the original pairing.
-/

@[expose] public section

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial

variable {K : Type*} [Field K]

/-- The weight on the power sum of degree `r` in the Macdonald pairing. -/
def powerSumWeight (q t : K) (r : ℕ) : K :=
  (1 - q ^ r) / (1 - t ^ r)

/-- The scalar by which the Macdonald involution acts on the power sum `p_r`. -/
def omegaPowerScale (q t : K) (r : ℕ) : K :=
  (-1) ^ (r - 1) * powerSumWeight q t r

private theorem sign_sq (r : ℕ) : ((-1 : K) ^ (r - 1)) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]
  simp

theorem omegaPowerScale_sq_mul_swap_weight (q t : K) (r : ℕ)
    (hq : 1 - q ^ r ≠ 0) (ht : 1 - t ^ r ≠ 0) :
    omegaPowerScale q t r ^ 2 * powerSumWeight t q r = powerSumWeight q t r := by
  unfold omegaPowerScale
  rw [mul_pow, sign_sq, one_mul]
  unfold powerSumWeight
  field_simp

/-- The diagonal `ω` scalar on a product of power sums. -/
def omegaPartsScale (q t : K) (parts : Multiset ℕ) : K :=
  (parts.map (omegaPowerScale q t)).prod

/-- The multiplicative part of the Macdonald weight for a power-sum product. -/
def powerSumPartsWeight (q t : K) (parts : Multiset ℕ) : K :=
  (parts.map (powerSumWeight q t)).prod

theorem omegaPartsScale_sq_mul_swap_weight (q t : K) (parts : Multiset ℕ)
    (hq : ∀ r ∈ parts, 1 - q ^ r ≠ 0) (ht : ∀ r ∈ parts, 1 - t ^ r ≠ 0) :
    omegaPartsScale q t parts ^ 2 * powerSumPartsWeight t q parts = powerSumPartsWeight q t parts := by
  induction parts using Multiset.induction_on with
  | empty => simp [omegaPartsScale, powerSumPartsWeight]
  | cons r rest ih =>
    rw [omegaPartsScale, powerSumPartsWeight, powerSumPartsWeight]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hr := omegaPowerScale_sq_mul_swap_weight q t r
      (hq r (Multiset.mem_cons_self ..)) (ht r (Multiset.mem_cons_self ..))
    have hrest := ih
      (fun s hs ↦ hq s (Multiset.mem_cons_of_mem hs))
      (fun s hs ↦ ht s (Multiset.mem_cons_of_mem hs))
    change _ = _ at hrest
    rw [omegaPartsScale, powerSumPartsWeight, powerSumPartsWeight] at hrest
    calc
      _ = (omegaPowerScale q t r ^ 2 * powerSumWeight t q r) *
          ((rest.map (omegaPowerScale q t)).prod ^ 2 *
            (rest.map (powerSumWeight t q)).prod) := by ring
      _ = _ := by rw [hr, hrest]

/-- The multiplicative action on the polynomial algebra with a generator
indexed by `j` for each power sum `p_(j+1)`. -/
def omegaOnPowerSumAlgebra (q t : K) : MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K :=
  aeval fun j ↦ C (omegaPowerScale q t (j + 1)) * X j

@[simp] theorem omegaOnPowerSumAlgebra_X (q t : K) (j : ℕ) :
    omegaOnPowerSumAlgebra q t (X j) = C (omegaPowerScale q t (j + 1)) * X j := by
  simp [omegaOnPowerSumAlgebra]

section Basis

variable {ι V : Type*} [AddCommGroup V] [Module K V]

/-- Rescale each vector of a basis independently. Applying this to the
power-sum basis installs the `ω` action on its homogeneous component. -/
def diagonalBasisMap (basis : Module.Basis ι K V) (scale : ι → K) : V →ₗ[K] V :=
  basis.constr K fun i ↦ scale i • basis i

@[simp] theorem diagonalBasisMap_apply_basis (basis : Module.Basis ι K V)
    (scale : ι → K) (i : ι) :
    diagonalBasisMap basis scale (basis i) = scale i • basis i :=
  basis.constr_basis K _ _

/-- An isometry test for two diagonal forms and the rescaling between
them. The normalizing factor common to both diagonal entries may be
included in the weights. -/
theorem diagonalBasisMap_isometry [DecidableEq ι]
    (basis : Module.Basis ι K V) (scale w₁ w₂ : ι → K)
    (B₁ B₂ : LinearMap.BilinForm K V)
    (h₁ : ∀ i j, B₁ (basis i) (basis j) = if i = j then w₁ i else 0)
    (h₂ : ∀ i j, B₂ (basis i) (basis j) = if i = j then w₂ i else 0)
    (hs : ∀ i, scale i ^ 2 * w₂ i = w₁ i) (x y : V) :
    B₂ (diagonalBasisMap basis scale x) (diagonalBasisMap basis scale y) = B₁ x y := by
  let D := diagonalBasisMap basis scale
  have heq : B₂.compl₁₂ D D = B₁ := by
    apply LinearMap.ext_basis basis basis
    intro i j
    change B₂ (diagonalBasisMap basis scale (basis i))
      (diagonalBasisMap basis scale (basis j)) = _
    rw [diagonalBasisMap_apply_basis, diagonalBasisMap_apply_basis]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h₁, h₂]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, ← mul_assoc, ← pow_two, hs]
    · simp [hij]
  exact congrArg (fun B : LinearMap.BilinForm K V ↦ B x y) heq

end Basis

end QtSelection.Macdonald
