import QtSelection.Geometry.Polygraph.RankTwoCommonBasisDegrees

/-!
# The explicit generators of Haiman's rank-two arrangement ideals
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph.RankTwo

universe u

variable (K : Type u) [Field K] {l : ℕ}

local notation "A" => CoordinateRing K (Fin 2) (Fin l)
local notation "q" => Ideal.Quotient.mk (relations K (Fin 2) (Fin l))

/-- The last ideal in Haiman's equation (99). -/
def firstLabelGeneratorIdeal (k : ℕ) : Ideal A :=
  Ideal.span ({q (x K (Fin l) 0)} ∪
    (fun i : Fin l ↦ q (a K i - x K (Fin l) 1)) '' (labelPrefix l k : Set (Fin l)) ∪
    (fun i : Fin l ↦ q (b K i - y K (Fin l) 1)) '' (labelPrefix l k : Set (Fin l)))

end QtSelection.Geometry.Polygraph.RankTwo
