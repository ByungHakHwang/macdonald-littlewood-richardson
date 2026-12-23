import QtSelection.Algebra.DualProjectiveBaseChange
import QtSelection.Geometry.Canonical.AffineDualPushforward
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction

/-!
# Affine pullback of tensor products and finite projective duals
-/

noncomputable section

set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory TensorProduct

namespace QtSelection.Geometry.Canonical

open QtSelection.Algebra

universe u


variable {R A : CommRingCat.{u}} (f : R ⟶ A)

end QtSelection.Geometry.Canonical
