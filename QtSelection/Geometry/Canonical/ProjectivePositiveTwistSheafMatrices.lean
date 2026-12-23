import QtSelection.Geometry.Canonical.ProjectivePositiveMultiplication
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistSheafMatrices

/-!
# Homogeneous matrices between complementary positive twists

A homogeneous matrix entry between sufficiently negative twists induces
an entry in reverse direction between their complementary positive twists.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory

universe u i j

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

variable (R : Type u) [CommRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "K" => (m + 1 + 1)
local notation "Pos" => positiveTwistingSheaf R (m + 1)

/-- The reversed entry between the complementary positive twists. -/
def projectiveTwistMatrixEntryPositiveSheaf {a b c d : ℕ} (ha : a = K + c) (hb : b = K + d)
    (p : ProjectiveTwistMatrixEntry R m a b) : Pos d ⟶ Pos c := by
  cases p with
  | zero => exact 0
  | polynomial e h p =>
    have hcd : c = d + e := Nat.add_left_cancel
      (ha.symm.trans (h.trans ((congrArg (· + e) hb).trans (Nat.add_assoc K d e))))
    exact positiveTwistMultiplication R (m + 1) d e p ≫ eqToHom (congrArg (Pos) hcd.symm)

/-- The actual sheaf sum of the positive twists complementary to a negative-twist family. -/
abbrev projectivePositiveTwistBiproduct {I : Type} [Fintype I] (e : I → ℕ) :
    (projectiveSpace R (m + 1)).Modules :=
  finiteSheafBiproduct fun i => positiveTwistingSheaf R (m + 1) (e i)

variable {I : Type i} {J : Type j} [Fintype I] [Fintype J]

/-- The complementary positive-twist matrix morphism in the reverse direction. -/
def projectivePositiveTwistSheafMatrixMap (a c : I → ℕ) (b d : J → ℕ)
    (ha : ∀ i, a i = K + c i) (hb : ∀ j, b j = K + d j)
    (p : ∀ j i, ProjectiveTwistMatrixEntry R m (a i) (b j)) :
    finiteSheafBiproduct (Pos ∘ d) ⟶ finiteSheafBiproduct (Pos ∘ c) :=
  finiteSheafMatrixMap (Pos ∘ d) (Pos ∘ c)
    (fun i j => projectiveTwistMatrixEntryPositiveSheaf R m (ha i) (hb j) (p j i))

end QtSelection.Geometry.Canonical.ProjectiveSpace
