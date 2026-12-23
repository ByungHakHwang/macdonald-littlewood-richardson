import QtSelection.Geometry.Canonical.ProjectiveTopCech
import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
# Laurent trace duality for projective twists

Reflecting an all-negative exponent vector in the vector with every
entry equal to `-1` identifies it with a polynomial monomial of complementary
degree. The resulting coefficient pairing is perfect over the base ring.
-/

noncomputable section

open Finset Finsupp Module

namespace QtSelection.Geometry.Canonical.ProjectiveCech

variable (R : Type*) [CommRing R] (m : ℕ) (d : ℤ)

/-- Homogeneous monomials with nonnegative exponents. -/
abbrev PolynomialExponent := {a : LaurentExponent m d // ∀ i, 0 ≤ a.val i}

private theorem polynomialExponent_le_degree (a : PolynomialExponent m d) (i : Fin m) :
    a.val.val i ≤ d := by
  exact (Finset.single_le_sum (fun j _ ↦ a.property j) (Finset.mem_univ i)).trans_eq
    a.val.property

instance : Finite (PolynomialExponent m d) := by
  let f (a : PolynomialExponent m d) (i : Fin m) : Fin (d.toNat + 1) :=
    ⟨(a.val.val i).toNat, Nat.lt_succ_of_le (Int.toNat_le_toNat (polynomialExponent_le_degree m d a i))⟩
  apply Finite.of_injective f
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have h := congrArg (fun z ↦ (((z i : Fin (d.toNat + 1)).val : ℕ) : ℤ)) hab
  change ((a.val.val i).toNat : ℤ) = ((b.val.val i).toNat : ℤ) at h
  rw [Int.toNat_of_nonneg (a.property i), Int.toNat_of_nonneg (b.property i)] at h
  exact h

private theorem sum_reflection (a : LaurentExponent m d) :
    (∑ i : Fin m, ((-1 : ℤ) - a.val i)) = -(m : ℤ) - d := by
  rw [Finset.sum_sub_distrib, a.property]
  simp

/-- A Laurent exponent and its complementary polynomial exponent add
coordinatewise to `-1`. -/
def reflectNegativeExponent : NegativeExponent m d ≃ PolynomialExponent m (-(m : ℤ) - d) where
  toFun a := ⟨⟨fun i ↦ -1 - a.val.val i, sum_reflection m d a.val⟩,
    fun i ↦ by have h := a.property i; dsimp; omega⟩
  invFun a := ⟨⟨fun i ↦ -1 - a.val.val i, by
    exact (sum_reflection m (-(m : ℤ) - d) a.val).trans (by omega)⟩,
    fun i ↦ by have h := a.property i; dsimp; omega⟩
  left_inv a := Subtype.ext (Subtype.ext (funext fun i ↦ by dsimp; omega))
  right_inv a := Subtype.ext (Subtype.ext (funext fun i ↦ by dsimp; omega))

@[simp]
theorem reflectNegativeExponent_symm_apply (a : PolynomialExponent m (-(m : ℤ) - d))
    (i : Fin m) :
    ((reflectNegativeExponent m d).symm a).val.val i = -1 - a.val.val i := rfl

/-- Perfect pairing of the top Čech quotient of a twist with the
homogeneous polynomials of complementary degree. -/
def topQuotientDualEquiv : TopQuotient R m d ≃ₗ[R]
    Module.Dual R (PolynomialExponent m (-(m : ℤ) - d) →₀ R) :=
  (topQuotientEquivNegative R m d).trans
    ((Finsupp.domLCongr (M := R) (R := R) (reflectNegativeExponent m d)).trans
      ((Finsupp.linearEquivFunOnFinite R R _).trans
        ((Finsupp.basisSingleOne (R := R)).constr R)))

/-- On a polynomial basis monomial, the dual functional returns the
coefficient at its reflected Laurent monomial. -/
theorem topQuotientDualEquiv_mk_single (f : LaurentTerm R m d)
    (a : PolynomialExponent m (-(m : ℤ) - d)) (r : R) :
    topQuotientDualEquiv R m d (Submodule.Quotient.mk f) (Finsupp.single a r) =
      r * f ((reflectNegativeExponent m d).symm a).val := by
  classical
  have hr : Finsupp.single a r = r • Finsupp.single a 1 := (Finsupp.smul_single_one a r).symm
  rw [hr, map_smul, smul_eq_mul]
  congr 1
  let b : Basis (PolynomialExponent m (-(m : ℤ) - d)) R
      (PolynomialExponent m (-(m : ℤ) - d) →₀ R) := Finsupp.basisSingleOne
  let e := reflectNegativeExponent m d
  let v := topQuotientEquivNegative R m d (Submodule.Quotient.mk f)
  change b.constr R ((Finsupp.linearEquivFunOnFinite R R _) (Finsupp.domLCongr (M := R) (R := R)
    e v)) (b a) = _
  rw [Basis.constr_basis]
  change v (e.symm a) = f (e.symm a).val
  exact topQuotientEquivNegative_mk R m d f (e.symm a)

end QtSelection.Geometry.Canonical.ProjectiveCech
