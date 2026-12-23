import QtSelection.Geometry.Polygraph.HorizontalSectionEvaluation
import QtSelection.Geometry.Polygraph.RankTwoSpan

/-!
# Horizontal degrees of Haiman's two-label basis
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph.RankTwo

variable {l : ℕ}

/-- The horizontal degree of a canonical basis index. -/
def basisHorizontalDegree (i : BasisIndex l) : ℕ := i.2.1 + i.2.2

variable (K : Type*) [Field K]

theorem basisFamily_horizontalComponent (i : BasisIndex l) :
    horizontalComponent K (Fin 2) (Fin l) (basisHorizontalDegree i) (basisFamily K i) =
      basisFamily K i := by
  rw [basisFamily, basisElement, coordinateRingHomogeneousComponent_mk]
  exact congrArg (Ideal.Quotient.mk (relations K (Fin 2) (Fin l)))
    (basisPolynomial_horizontalDegree K i.1 i.2.1 i.2.2).weightedHomogeneousComponent_same

end QtSelection.Geometry.Polygraph.RankTwo
