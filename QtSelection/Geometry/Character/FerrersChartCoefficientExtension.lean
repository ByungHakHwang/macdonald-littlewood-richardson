import QtSelection.Geometry.MonomialChart.Representable
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Scalar extension of a monomial-basis chart

The matrix commutation and cyclic-vector equations retain their form
under coefficient substitution. The affine chart ring consequently
commutes with base change.
-/

noncomputable section

open MvPolynomial
open scoped Matrix TensorProduct

namespace QtSelection.Geometry.MonomialChart.Representable

variable (k K : Type*) [CommRing k] [CommRing K] [Algebra k K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℕ × ℕ)

local notation "P" => Polynomials k ι
local notation "P'" => Polynomials K ι
local notation "f" => MvPolynomial.map (algebraMap k K)
local notation "β" => MvPolynomial.algebraTensorAlgEquiv k (σ := Variable ι) K
local notation "C" => CoordinateRing k w
local notation "C'" => CoordinateRing K w

omit [Fintype ι] [DecidableEq ι] in
private theorem map_genericX : (genericX k ι).map (f : P →+* P') = genericX K ι := by
  ext i j : 1
  exact MvPolynomial.map_X _ _

omit [Fintype ι] [DecidableEq ι] in
private theorem map_genericY : (genericY k ι).map (f : P →+* P') = genericY K ι := by
  ext i j : 1
  exact MvPolynomial.map_X _ _

omit [Fintype ι] [DecidableEq ι] in
private theorem map_genericVector : (f : P →+* P') ∘ genericVector k ι = genericVector K ι := by
  funext i
  exact MvPolynomial.map_X _ _

omit [DecidableEq ι] in
private theorem map_commutationEquation (i j : ι) :
    f (commutationEquation k i j) = commutationEquation K i j := by
  simp only [commutationEquation, map_sub, RingHom.map_matrix_mul, map_genericX, map_genericY]

private theorem map_basisEquation (i j : ι) :
    f (basisEquation k w i j) = basisEquation K w i j := by
  rw [basisEquation, basisEquation, map_sub, RingHom.map_mulVec]
  have hPow : (f : P →+* P').mapMatrix ((genericX k ι) ^ (w j).1 * (genericY k ι) ^ (w j).2) =
      (genericX K ι) ^ (w j).1 * (genericY K ι) ^ (w j).2 := by
    rw [map_mul, map_pow, map_pow]
    congr 2
    · exact map_genericX k K
    · exact map_genericY k K
  change ((f : P →+* P').mapMatrix ((genericX k ι) ^ (w j).1 * (genericY k ι) ^ (w j).2) *ᵥ
    ((f : P →+* P') ∘ genericVector k ι)) i - f ((Pi.single j 1 : ι → P) i) = _
  rw [hPow, map_genericVector k K]
  by_cases h : i = j
  · subst i
    simp
  · simp [Pi.single_eq_of_ne h]

private theorem equationIdeal_map : (equationIdeal k w).map (f : P →+* P') = equationIdeal K w := by
  rw [equationIdeal, Ideal.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp, equationIdeal]
  simp only [Function.comp_def, map_commutationEquation, map_basisEquation]

private theorem equationIdeal_coefficient_map :
    ((equationIdeal k w).map
      (Algebra.TensorProduct.includeRight : P →ₐ[k] K ⊗[k] P).toRingHom).map (β).toRingHom =
        equationIdeal K w := by
  rw [Ideal.map_map]
  exact (show (β).toRingHom.comp
      (Algebra.TensorProduct.includeRight : P →ₐ[k] K ⊗[k] P).toRingHom = f from by
      apply RingHom.ext
      intro p
      change β ((1 : K) ⊗ₜ[k] p) = f p
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]) ▸ equationIdeal_map k K w

/-- The chart of commuting multiplication matrices in a fixed basis
commutes with arbitrary change of coefficients. -/
def chartCoefficientEquiv : K ⊗[k] C ≃ₐ[K] C' :=
  (Algebra.TensorProduct.tensorQuotientEquiv K P K (equationIdeal k w)).trans
    (Ideal.quotientEquivAlg _ _ β (equationIdeal_coefficient_map k K w).symm)

set_option backward.isDefEq.respectTransparency false in
theorem chartCoefficientEquiv_tmul_mk (a : K) (p : P) :
    chartCoefficientEquiv k K w (a ⊗ₜ[k] Ideal.Quotient.mk (equationIdeal k w) p) =
      a • Ideal.Quotient.mk (equationIdeal K w) (f p) := by
  rw [chartCoefficientEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul,
    Ideal.quotientEquivAlg_mk, MvPolynomial.algebraTensorAlgEquiv_tmul]
  exact map_smul (Ideal.Quotient.mkₐ K (equationIdeal K w)) _ _

end QtSelection.Geometry.MonomialChart.Representable
