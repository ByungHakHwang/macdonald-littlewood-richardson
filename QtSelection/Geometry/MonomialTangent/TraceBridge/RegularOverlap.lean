import QtSelection.Geometry.MonomialChart.Representable.Transition
import QtSelection.Geometry.MonomialTangent.TraceBridge.RegularGauge

/-!
# Agreement of the regular chart forms on each overlap

The two points of the overlap present the same embedded ideal. Their universal
multiplication matrices are conjugate, which makes the relative Kähler
trace forms coincide on the overlap ring.
-/

noncomputable section

namespace QtSelection.Geometry.TraceBridge

open MonomialChart.Representable

variable {S R ι : Type*} [CommRing S] [CommRing R] [Algebra S R]
variable [Fintype ι] [DecidableEq ι] {w v : ι → ℕ × ℕ}

/-- Pull the regular trace two-form of a chart along an algebra-valued point. -/
def pullbackRegularChartTraceForm (f : CoordinateRing S w →ₐ[S] R) :
    ⋀[R]^2 (KaehlerDifferential S R) :=
  letI : Algebra (CoordinateRing S w) R := f.toRingHom.toAlgebra
  letI : IsScalarTower S (CoordinateRing S w) R :=
    IsScalarTower.of_algebraMap_eq (R := S) (S := CoordinateRing S w) (A := R)
      (fun s ↦ (f.commutes s).symm)
  kaehlerTwoFormPullback S (CoordinateRing S w) R (regularChartTraceForm (S := S) w)

/-- The pulled back two-form is computed by the multiplication matrices over
the target algebra. -/
theorem pullbackRegularChartTraceForm_eq (f : CoordinateRing S w →ₐ[S] R) :
    pullbackRegularChartTraceForm f = kaehlerTwoForm S (pointOfHom f).x (pointOfHom f).y :=
  kaehlerTwoFormPullback_regularChartTraceForm f

end QtSelection.Geometry.TraceBridge
