import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.MatchingContainment
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.MatchingDescent

/-!
# The ordered matching ideal of three actual chart fibres
-/

open scoped TensorProduct

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart MvPolynomial

variable {K : Type u} [Field K] {n m : ℕ}
variable {D : FerrersIndex.{u} n} {E : FerrersIndex.{u} m} {L : FerrersIndex.{u} (n + m)}
variable (p : CoordinateRing K (ferrersWords D) →ₐ[K] K)
variable (q : CoordinateRing K (ferrersWords E) →ₐ[K] K)
variable (r : CoordinateRing K (ferrersWords L) →ₐ[K] K)


variable [CharZero K] [IsAlgClosed K]

end QtSelection.Geometry.MonomialChart.Atlas
