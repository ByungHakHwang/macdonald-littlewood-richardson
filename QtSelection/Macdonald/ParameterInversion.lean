module

public import PartitionDivision.Macdonald.Basic
public import PartitionDivision.Macdonald.Pairing
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Parameter inversion in the Macdonald generating basis

Each factor in the coefficient of the one-variable generating series gains
the scalar (q/t) under simultaneous inversion of (q) and (t).
-/

@[expose] public section

noncomputable section

namespace QtSelection.Macdonald

open MvPolynomial Finset

variable {K : Type*} [Field K] {q t : K}

/-- The coefficient of degree `n` in the Macdonald generating series scales by
`(q/t)^n` after simultaneously inverting the parameters. -/
theorem macdonaldGCoeff_inv_inv (hq : q ≠ 0) (ht : t ≠ 0)
    (hqpow : ∀ i : ℕ, 1 - q ^ (i + 1) ≠ 0) (n : ℕ) :
    macdonaldGCoeff q⁻¹ t⁻¹ n = (q / t) ^ n * macdonaldGCoeff q t n := by
  rw [macdonaldGCoeff_eq_prod_div, macdonaldGCoeff_eq_prod_div,
    Finset.pow_eq_prod_const (q / t) n, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [inv_pow, inv_pow]
  have hnum : 1 - t⁻¹ * (q ^ i)⁻¹ = (t * q ^ i - 1) / (t * q ^ i) := by
    rw [← mul_inv]
    field_simp [hq, ht]
  have hden : 1 - (q ^ (i + 1))⁻¹ = (q ^ (i + 1) - 1) / q ^ (i + 1) := by
    field_simp [hq]
  rw [hnum, hden]
  have hne : q ^ (i + 1) - 1 ≠ 0 := by
    rw [← neg_sub]
    exact neg_ne_zero.mpr (hqpow i)
  field_simp [hq, ht, hqpow i, hne]
  rw [pow_succ]
  ring

/-- The degree-`n` generating polynomial scales by `(q/t)^n` after parameter inversion. -/
theorem macdonaldG_inv_inv {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hq : q ≠ 0) (ht : t ≠ 0) (hqpow : ∀ i : ℕ, 1 - q ^ (i + 1) ≠ 0) (n : ℕ) :
    macdonaldG σ q⁻¹ t⁻¹ n = (q / t) ^ n • macdonaldG σ q t n := by
  ext d
  rw [coeff_smul, coeff_macdonaldG, coeff_macdonaldG]
  split_ifs with hd
  · simp only [macdonaldGCoeff_inv_inv hq ht hqpow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      smul_eq_mul, ← Finsupp.degree_eq_sum, hd]
  · simp

private theorem prod_weighted_macdonaldG {σ : Type*} [Fintype σ] [DecidableEq σ]
    (c : K) (q t : K) (xs : Multiset ℕ) :
    (xs.map (fun n ↦ c ^ n • macdonaldG σ q t n)).prod =
      c ^ xs.sum • (xs.map (macdonaldG σ q t)).prod := by
  induction xs using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
      simp [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, pow_add,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm (c ^ xs.sum)]

/-- The generating symmetric function indexed by a size-`n` partition scales by
`(q/t)^n` after parameter inversion. -/
theorem macdonaldGPart_inv_inv {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hq : q ≠ 0) (ht : t ≠ 0) (hqpow : ∀ i : ℕ, 1 - q ^ (i + 1) ≠ 0)
    {n : ℕ} (mu : n.Partition) :
    macdonaldGPart σ q⁻¹ t⁻¹ mu = (q / t) ^ n • macdonaldGPart σ q t mu := by
  simp only [macdonaldGPart, macdonaldG_inv_inv hq ht hqpow, prod_weighted_macdonaldG,
    mu.parts_sum]


local notation "𝕂" => FractionRing (MvPolynomial (Fin 2) ℚ)

/-- Coefficient substitution on the homogeneous symmetric submodule. -/
def mapFiniteCoefficients (N n : ℕ) (σ : 𝕂 →+* 𝕂) :
    TauCeti.symmetricHomogeneousSubmodule (Fin N) 𝕂 n →ₛₗ[σ]
      TauCeti.symmetricHomogeneousSubmodule (Fin N) 𝕂 n where
  toFun f := ⟨MvPolynomial.map σ f.1, by
    have h := TauCeti.mem_symmetricHomogeneousSubmodule.mp f.2
    exact TauCeti.mem_symmetricHomogeneousSubmodule.mpr ⟨h.1.map σ, h.2.map σ⟩⟩
  map_add' x y := Subtype.ext (map_add (MvPolynomial.map σ) x.1 y.1)
  map_smul' c f := Subtype.ext (by simp [smul_eq_C_mul, map_mul, map_C])

private theorem qtQ_pow_ne_one (i : ℕ) : 1 - macdonaldParamQ ^ (i + 1) ≠ 0 := by
  rw [← map_pow, ← map_one (algebraMap (MvPolynomial (Fin 2) ℚ) 𝕂), ← map_sub]
  apply (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
  intro h
  have hc := congrArg constantCoeff h
  simp at hc

private theorem qtParam_ne_zero (i : Fin 2) :
    algebraMap (MvPolynomial (Fin 2) ℚ) 𝕂 (X i) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero i)

private theorem repr_semilinear_of_scalar {ι : Type*} [Fintype ι] {V : Type*} [AddCommMonoid V] [Module 𝕂 V]
    (b : Module.Basis ι 𝕂 V) {σ : 𝕂 →+* 𝕂} (E : V →ₛₗ[σ] V)
    (c : 𝕂) (h : ∀ i, E (b i) = c • b i) (x : V) (i : ι) :
    b.repr (E x) i = σ (b.repr x i) * c := by
  classical
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smulₛₗ, h, Module.Basis.repr_self,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- The finite Macdonald pairing scales by `(q/t)^n` under coefficient inversion. -/
theorem macdonaldPairing_mapFiniteCoefficients_inv (N n : ℕ) (σ : 𝕂 →+* 𝕂)
    (hq : σ macdonaldParamQ = macdonaldParamQ⁻¹)
    (ht : σ macdonaldParamT = macdonaldParamT⁻¹)
    (x y : TauCeti.symmetricHomogeneousSubmodule (Fin N) 𝕂 n) :
    macdonaldPairing (isUnit_det_macdonaldGFamily_fractionRing (σ := Fin N) (n := n))
        (mapFiniteCoefficients N n σ x) (mapFiniteCoefficients N n σ y) =
      (macdonaldParamQ / macdonaldParamT) ^ n *
        σ (macdonaldPairing (isUnit_det_macdonaldGFamily_fractionRing (σ := Fin N) (n := n)) x y) := by
  classical
  let E := mapFiniteCoefficients N n σ
  let c := (macdonaldParamQ / macdonaldParamT) ^ n
  let hdet := isUnit_det_macdonaldGFamily_fractionRing (σ := Fin N) (n := n)
  let b := macdonaldGBasisOfIsUnit hdet
  let m := TauCeti.msymmBasis (Fin N) 𝕂 n
  have hb (i : {mu : n.Partition // mu.parts.card ≤ Fintype.card (Fin N)}) :
      E (b i) = c • b i := by
    apply Subtype.ext
    change map σ (b i).1 = (↑(c • b i) : MvPolynomial (Fin N) 𝕂)
    simp only [b, coe_macdonaldGBasisOfIsUnit, coe_macdonaldGFamily, Submodule.coe_smul]
    rw [map_macdonaldGPart σ (fun i ↦ isUnit_iff_ne_zero.mpr (qtQ_pow_ne_one i)),
      hq, ht, macdonaldGPart_inv_inv (qtParam_ne_zero 0) (qtParam_ne_zero 1) qtQ_pow_ne_one]
  have hm (i : {mu : n.Partition // mu.parts.card ≤ Fintype.card (Fin N)}) :
      m.repr (E y) i = σ (m.repr y i) := by
    simp only [m, TauCeti.msymmBasis_repr_apply]
    exact coeff_map σ y.1 (TauCeti.partWeight (Fin N) i.1)
  change macdonaldPairing hdet (E x) (E y) = c * σ (macdonaldPairing hdet x y)
  rw [macdonaldPairing_apply, macdonaldPairing_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change b.repr (E x) i * m.repr (E y) i = c * σ (b.repr x i * m.repr y i)
  rw [repr_semilinear_of_scalar b E c hb, hm, map_mul]
  ring

end QtSelection.Macdonald
