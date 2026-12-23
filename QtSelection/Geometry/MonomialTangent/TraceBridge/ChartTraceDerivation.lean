import QtSelection.Geometry.MonomialTangent.TraceBridge.ChartDerivation

/-!
# Trace form on chart derivations

The ideal tangent trace form transports to point derivations and evaluates
by taking the trace of the first-order matrix directions.
-/

noncomputable section

namespace QtSelection.Geometry.TraceBridge

open MonomialChart.Representable SymplecticReduction TrivSqZeroExt

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {E : ι → ℕ × ℕ} (e : CoordinateRing K E →ₐ[K] K)


/-- Transport the trace form on the ideal tangent to derivations at the
corresponding chart point. -/
def pointedChartTraceForm : LinearMap.BilinForm K (PointDerivation e) :=
  LinearMap.BilinForm.congr (chartDerivationIdealTangentEquiv e).symm
    (chartTraceFormOfLift (pointOfHom e))

theorem pointedChartTraceForm_nondegenerate : (pointedChartTraceForm e).Nondegenerate :=
  LinearMap.BilinForm.Nondegenerate.congr (chartDerivationIdealTangentEquiv e).symm
    (chartTraceFormOfLift_nondegenerate (pointOfHom e))

theorem pointedChartTraceForm_isAlt : (pointedChartTraceForm e).IsAlt := by
  intro D
  exact chartTraceFormOfLift_isAlt (pointOfHom e) (chartDerivationIdealTangentEquiv e D)

/-- Evaluate the form using the two first-order matrix directions of the
dual-number points associated to the derivations. -/
theorem pointedChartTraceForm_apply (D F : PointDerivation e) :
    pointedChartTraceForm e D F =
      traceForm (chartMatrixDirection (pointOfHom (dualPointOfDerivation e D)))
        (chartMatrixDirection (pointOfHom (dualPointOfDerivation e F))) := by
  rw [pointedChartTraceForm, LinearMap.BilinForm.congr_apply]
  change chartTraceFormOfLift (pointOfHom e)
    (commutingDeformationToIdealTangent (pointOfHom e) (chartDerivationDirection e D))
    (commutingDeformationToIdealTangent (pointOfHom e) (chartDerivationDirection e F)) = _
  exact chartTraceFormOfLift_mk (pointOfHom e) (chartDerivationDirection e D)
    (chartDerivationDirection e F)

end QtSelection.Geometry.TraceBridge
