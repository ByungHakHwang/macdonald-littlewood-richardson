import QtSelection.Geometry.Polygraph.CoordinateRing
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# The polygraph is finite over its original ordered points
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open MvPolynomial

variable (R : Type*) [CommRing R] (ι κ : Type*)

local notation "B" => OrderedRing R ι
local notation "A" => CoordinateRing R ι κ

instance algebraOverOrderedRing : Algebra B A :=
  (originalCoordinates R ι κ).toRingHom.toAlgebra

/-- An extra ordered coordinate in the polygraph. -/
def additionalCoordinate (v : κ × Bool) : A := Ideal.Quotient.mk _ (MvPolynomial.X (.inr v))

@[simp]
theorem restrict_additionalCoordinate (f : κ → ι) (j : κ) (b : Bool) :
    restrict R ι κ f (additionalCoordinate R ι κ (j, b)) = X (f j, b) := by
  rw [additionalCoordinate, restrict_mk, sectionEval_additional]

/-- The section restriction respects the algebra over the original coordinates. -/
def restrictOverOrdered (f : κ → ι) : A →ₐ[B] B where
  __ := (restrict R ι κ f).toRingHom
  commutes' z := DFunLike.congr_fun (restrict_originalCoordinates R ι κ f) z

end QtSelection.Geometry.Polygraph
