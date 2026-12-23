import QtSelection.Upstream.NYLL.SchemeTheory.ProjectiveSpace.Basic

/-!
# Names for projective space and its structure map

The scheme `Proj` of the polynomial ring has instance proofs among its
arguments. Lean replaces such proofs by auxiliary theorems in the value of a
definition, but not in its type. The kernel then compares two forms of
projective space and unfolds `Proj`. A name has no proof arguments.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Canonical

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Projective space with the homogeneous coordinates `X₀, …, Xₙ` over `R`. -/
abbrev projectiveSpace (R : Type u) [CommRing R] (n : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)

/-- The structure map of projective space. -/
abbrev projectiveSpaceToSpec (R : Type u) [CommRing R] (n : ℕ) :
    projectiveSpace R n ⟶ Spec (CommRingCat.of R) :=
  ProjSpace.π R n

end QtSelection.Geometry.Canonical
