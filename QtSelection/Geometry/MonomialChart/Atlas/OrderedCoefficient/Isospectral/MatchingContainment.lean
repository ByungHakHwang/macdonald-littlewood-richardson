import QtSelection.Geometry.AffineFamily.Containment
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.ChartPoint

/-!
# Ordered point containment and the ideals of the three Hilbert points
-/

open scoped TensorProduct

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable {D : FerrersIndex.{u} n} {E : FerrersIndex.{u} m} {L : FerrersIndex.{u} (n + m)}
variable (p : CoordinateRing K (ferrersWords D) →ₐ[K] K)
variable (q : CoordinateRing K (ferrersWords E) →ₐ[K] K)
variable (r : CoordinateRing K (ferrersWords L) →ₐ[K] K)


end QtSelection.Geometry.MonomialChart.Atlas
