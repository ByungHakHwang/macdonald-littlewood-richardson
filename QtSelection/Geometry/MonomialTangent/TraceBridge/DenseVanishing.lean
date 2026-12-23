import QtSelection.Geometry.GraphOpenClosure.DenseLocalization
import QtSelection.Geometry.MonomialTangent.TraceBridge.ExteriorLocalization
import QtSelection.Geometry.MonomialTangent.TraceBridge.RegularUnion

/-!
# Vanishing of the regular trace form from a dense principal open

The signed regular trace form of a chart triple on a standard smooth affine
base vanishes if, over a dense principal open, the multiplication ideals
form the disjoint-union triple.
-/

noncomputable section

namespace QtSelection.Geometry.TraceBridge

open MonomialChart.Representable

variable {S R T ι κ ξ : Type*} [CommRing S] [CommRing R] [CommRing T]
variable [Algebra S R] [Algebra S T] [Algebra R T] [IsScalarTower S R T]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype ξ] [DecidableEq ξ]
variable {w : ι → ℕ × ℕ} {v : κ → ℕ × ℕ} {u : ξ → ℕ × ℕ}

theorem kaehlerTwoFormPullback_pullbackRegularChartTraceForm
    (f : CoordinateRing S w →ₐ[S] R) :
    kaehlerTwoFormPullback S R T (pullbackRegularChartTraceForm f) =
      pullbackRegularChartTraceForm ((IsScalarTower.toAlgHom S R T).comp f) := by
  rw [pullbackRegularChartTraceForm_eq, pullbackRegularChartTraceForm_eq,
    kaehlerTwoFormPullback_trace, pointOfHom_comp]
  rfl

/-- The signed form of three fixed charts vanishes on a standard smooth
reduced affine base if their restrictions to a dense principal open form
an actual disjoint-union triple. -/
theorem signed_pullbackRegularChartTraceForm_eq_zero_of_dense_basicOpen
    [IsReduced R] [Algebra.IsStandardSmooth S R]
    (f : CoordinateRing S w →ₐ[S] R) (g : CoordinateRing S v →ₐ[S] R)
    (k : CoordinateRing S u →ₐ[S] R) (s : R) [IsLocalization.Away s T]
    (hs : Dense (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum R)))
    (hc : IsCoprime
      (pointOfHom ((IsScalarTower.toAlgHom S R T).comp f)).toOperators.ideal
      (pointOfHom ((IsScalarTower.toAlgHom S R T).comp g)).toOperators.ideal)
    (hk : (pointOfHom ((IsScalarTower.toAlgHom S R T).comp k)).toOperators.ideal =
      (pointOfHom ((IsScalarTower.toAlgHom S R T).comp f)).toOperators.ideal ⊓
      (pointOfHom ((IsScalarTower.toAlgHom S R T).comp g)).toOperators.ideal) :
    pullbackRegularChartTraceForm f + pullbackRegularChartTraceForm g -
      pullbackRegularChartTraceForm k = 0 := by
  apply kaehlerTwoFormPullback_injective_of_isLocalization S R T (Submonoid.powers s)
    (algebraMap_injective_of_dense_basicOpen T s hs)
  rw [map_sub, map_add, map_zero, kaehlerTwoFormPullback_pullbackRegularChartTraceForm,
    kaehlerTwoFormPullback_pullbackRegularChartTraceForm,
    kaehlerTwoFormPullback_pullbackRegularChartTraceForm]
  exact signed_pullbackRegularChartTraceForm_disjointUnion_eq_zero S _ _ _ hc hk

end QtSelection.Geometry.TraceBridge
