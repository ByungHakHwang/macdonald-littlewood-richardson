import QtSelection.Geometry.MonomialTangent.Basis

/-!
# The horizontal power map on the affine plane

The map sends the horizontal variable to its N-th power and fixes the
vertical variable. On monomials it multiplies only the horizontal exponent.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MvPolynomial MonomialTangent

/-- The polynomial algebra of the affine plane. -/
abbrev Plane (k : Type*) [CommRing k] := MvPolynomial (Fin 2) k

variable (k : Type*) [CommRing k]

/-- The pullback of the horizontal power map on the plane. -/
def horizontalMap (N : ℕ) : Plane k →ₐ[k] Plane k :=
  aeval fun i => if i = 0 then X (0 : Fin 2) ^ N else X 1

@[simp] theorem horizontalMap_X_zero (N : ℕ) :
    horizontalMap k N (X 0) = X (0 : Fin 2) ^ N := by
  simp [horizontalMap]

@[simp] theorem horizontalMap_X_one (N : ℕ) :
    horizontalMap k N (X 1) = X (1 : Fin 2) := by
  simp [horizontalMap]

@[simp] theorem horizontalMap_C (N : ℕ) (b : k) :
    horizontalMap k N (C b) = C b := by
  simp [horizontalMap]

private theorem monomial_cellExponent_eq (r c : ℕ) (b : k) :
    monomial (cellExponent (r, c)) b =
      C b * ((X (0 : Fin 2) : Plane k) ^ c * X 1 ^ r) := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  change _ = C b * monomial (cellExponent (r, c)) 1
  rw [C_mul_monomial, mul_one]

theorem horizontalMap_monomial (N : ℕ) (e : Exponent) (b : k) :
    horizontalMap k N (monomial e b) = monomial (cellExponent (e 1, N * e 0)) b := by
  have h := monomial_cellExponent_eq k (e 1) (e 0) b
  rw [cellExponent_roundTrip] at h
  rw [h, monomial_cellExponent_eq, map_mul, map_mul, map_pow, map_pow, horizontalMap_C,
    horizontalMap_X_zero, horizontalMap_X_one, ← pow_mul]

end QtSelection.Geometry.Replication
