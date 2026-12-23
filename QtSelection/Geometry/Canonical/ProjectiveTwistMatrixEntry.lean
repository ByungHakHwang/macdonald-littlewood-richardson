module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous polynomial matrices between projective twists
-/

public section

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

variable (R : Type u) [CommRing R] (m : ℕ)

/-- A homogeneous matrix entry from `O(-a)` to `O(-b)`. A zero entry is
available in every degree. A polynomial entry has degree `a-b`. -/
inductive ProjectiveTwistMatrixEntry (a b : ℕ) where
  | zero
  | polynomial (e : ℕ) (h : a = b + e) (p : MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) R e)

end QtSelection.Geometry.Canonical.ProjectiveSpace
