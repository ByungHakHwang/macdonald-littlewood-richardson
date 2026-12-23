module

public import QtSelection.Hook
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Data.Rat.Cast.CharZero

/-!
# Algebraic Jack specialization of hook factors

Use the linear path `q = 1 + αu`, `t = 1 + u`. Every hook factor and
every power-sum pairing numerator or denominator has the common factor
`-u`. After its removal, evaluation at `u = 0` gives the Jack factors
and the power-sum weight `α`.
-/

@[expose] public section

namespace QtSelection.Jack

open scoped Polynomial
open Polynomial (C X)

variable {K : Type*} [Field K]

section

variable [CharZero K]

/-- Polynomial substitution along the linear Jack deformation. -/
noncomputable def deformation (alpha : K) : QTPolynomial →+* K[X] :=
  MvPolynomial.eval₂Hom (C.comp (Rat.castHom K)) fun i ↦
    if i = 0 then 1 + C alpha * X else 1 + X

@[simp] theorem deformation_q (alpha : K) :
    deformation alpha qPolynomial = 1 + C alpha * X := by
  simp [deformation, qPolynomial, MvPolynomial.eval₂Hom_X']

@[simp] theorem deformation_t (alpha : K) :
    deformation alpha tPolynomial = 1 + X := by
  simp [deformation, tPolynomial, MvPolynomial.eval₂Hom_X']

end

/-- The normalized factor `(q^a t^l - 1) / u`. -/
noncomputable def normalizedFactor (alpha : K) (a l : ℕ) : K[X] :=
  (((1 + C alpha * X) ^ a * (1 + X) ^ l) - 1).divX

private theorem coeff_zero_linear_pow (alpha : K) (n : ℕ) :
    ((1 + C alpha * X : K[X]) ^ n).coeff 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

private theorem coeff_one_linear_pow (alpha : K) (n : ℕ) :
    ((1 + C alpha * X : K[X]) ^ n).coeff 1 = (n : K) * alpha := by
  induction n with
  | zero => simp [Polynomial.coeff_one]
  | succ n ih =>
    simp [pow_succ, Polynomial.mul_coeff_one, coeff_zero_linear_pow, ih, Nat.cast_succ,
      Polynomial.coeff_one]
    ring

theorem X_mul_normalizedFactor (alpha : K) (a l : ℕ) :
    X * normalizedFactor alpha a l = (1 + C alpha * X) ^ a * (1 + X) ^ l - 1 := by
  let p : K[X] := (1 + C alpha * X) ^ a * (1 + X) ^ l - 1
  have hzero : p.coeff 0 = 0 := by
    have h := coeff_zero_linear_pow (1 : K) l
    simp at h
    simp [p, coeff_zero_linear_pow, h]
  change X * p.divX = p
  simpa [hzero] using Polynomial.X_mul_divX_add p

@[simp] theorem normalizedFactor_coeff_zero (alpha : K) (a l : ℕ) :
    (normalizedFactor alpha a l).coeff 0 = alpha * a + l := by
  have h0 := coeff_zero_linear_pow (1 : K) l
  have h1 := coeff_one_linear_pow (1 : K) l
  simp at h0 h1
  rw [normalizedFactor, Polynomial.coeff_divX]
  simp only [zero_add, Polynomial.coeff_sub, Polynomial.coeff_one, Nat.one_ne_zero, ite_false,
    sub_zero, Polynomial.mul_coeff_one, h0, h1, coeff_zero_linear_pow, coeff_one_linear_pow,
    one_mul, mul_one]
  ring

/-- Lower hook after canceling the common first-order parameter. -/
noncomputable def lowerDeformation (alpha : K) (hook : Hook) : K[X] :=
  normalizedFactor alpha hook.1 (hook.2 + 1)

/-- Upper hook after canceling the common first-order parameter. -/
noncomputable def upperDeformation (alpha : K) (hook : Hook) : K[X] :=
  normalizedFactor alpha (hook.1 + 1) hook.2

@[simp] theorem lowerDeformation_coeff_zero (alpha : K) (hook : Hook) :
    (lowerDeformation alpha hook).coeff 0 = alpha * hook.1 + hook.2 + 1 := by
  simp [lowerDeformation, Nat.cast_add, add_assoc]

@[simp] theorem upperDeformation_coeff_zero (alpha : K) (hook : Hook) :
    (upperDeformation alpha hook).coeff 0 = alpha * ((hook.1 : K) + 1) + hook.2 := by
  simp [upperDeformation]

section

variable [CharZero K]

theorem deformation_lower (alpha : K) (hook : Hook) :
    deformation alpha (lowerPolynomial hook) = -(X * lowerDeformation alpha hook) := by
  simp [lowerPolynomial, lowerDeformation, X_mul_normalizedFactor, neg_sub]

theorem deformation_upper (alpha : K) (hook : Hook) :
    deformation alpha (upperPolynomial hook) = -(X * upperDeformation alpha hook) := by
  simp [upperPolynomial, upperDeformation, X_mul_normalizedFactor, neg_sub]

theorem powerSum_weight_specialization (alpha : K) {r : ℕ} (hr : 0 < r) :
    (normalizedFactor alpha r 0).coeff 0 / (normalizedFactor alpha 0 r).coeff 0 = alpha := by
  have hrK : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp [hrK]

end

end QtSelection.Jack
