import QtSelection.Geometry.IdealTangent.TraceIntrinsic
import QtSelection.Geometry.IdealTangent.DisjointUnionLinear
import QtSelection.Geometry.MonomialTangent.TraceBridge.Dimension

/-!
# The intrinsic affine tangent trace in a monomial chart
-/

noncomputable section

namespace QtSelection.Geometry.TraceBridge

open AffineFamily MvPolynomial MonomialChart SymplecticReduction
open QuadraticChart (Plane PlaneVar)
open MonomialChart.Representable (MatrixPoint)

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {E : ι → ℕ × ℕ} {n : ℕ} (F : AffineFamily PlaneVar K n) (hF : HasMonomialBasis E F.ideal)

local notation "A" => Plane (R := K)
local notation "zeroLift" => Equiv.symm (AffineFamily.tangentEquiv F) 0

/-- The specified monomial chart point of an affine family over a field. -/
def affineTracePoint : MatrixPoint K E :=
  constantChartPoint (liftedTangentMatrixPoint F hF zeroLift)

local notation "P" => affineTracePoint F hF

theorem affineTracePoint_ideal : (affineTracePoint F hF).toOperators.ideal = F.ideal :=
  liftedTangentMatrixPoint_reduced_ideal F hF zeroLift

theorem constant_liftedTangentMatrixPoint_eq_affineTracePoint (H : F.TangentFibre) :
    constantChartPoint (liftedTangentMatrixPoint F hF H) = P :=
  (constant_liftedTangentMatrixPoint F hF H).trans
    (constant_liftedTangentMatrixPoint F hF zeroLift).symm

/-- A deformation of an embedded family induces a commuting matrix direction
at the family's specified monomial chart point. -/
def affineChartLiftDirection (H : F.TangentFibre) : commutingDeformations (P).x (P).y :=
  let Q := liftedTangentMatrixPoint F hF H
  let d := chartMatrixDirection Q
  ⟨d, LinearMap.mem_ker.mpr ((closedPair_iff P d).mp
    (constant_liftedTangentMatrixPoint_eq_affineTracePoint F hF H ▸ chartMatrixDirection_closed Q))⟩

/-- The intrinsic trace agrees with the trace of the two canonical lifted
matrix directions. -/
theorem tangentFibreTrace_eq_chartMatrixDirections (H H' : F.TangentFibre) :
    tangentFibreTrace .x .y H H' =
      traceForm (chartMatrixDirection (liftedTangentMatrixPoint F hF H))
        (chartMatrixDirection (liftedTangentMatrixPoint F hF H')) := by
  rw [tangentFibreTrace_eq_frame .x .y H H' (monomialFrame F hF)
    (liftedMonomialFrame F hF H) (liftedMonomialFrame F hF H')
    (tangentQuotientReduction_liftedMonomialFrame F hF H)
    (tangentQuotientReduction_liftedMonomialFrame F hF H')]
  unfold tangentFrameTrace coordinateDerivatives
  rw [chartMatrixDirection_liftedMonomialFrame F hF H,
    chartMatrixDirection_liftedMonomialFrame F hF H']

theorem chartTraceFormOfLift_eq_tangentFibreTrace (H H' : F.TangentFibre) :
    chartTraceFormOfLift P (commutingDeformationToIdealTangent P (affineChartLiftDirection F hF H))
      (commutingDeformationToIdealTangent P (affineChartLiftDirection F hF H')) =
        tangentFibreTrace .x .y H H' :=
  (chartTraceFormOfLift_mk P (affineChartLiftDirection F hF H) (affineChartLiftDirection F hF H')).trans
    (tangentFibreTrace_eq_chartMatrixDirections F hF H H').symm

private theorem castIdealTangent_point_eq {P' Q : MatrixPoint K E}
    (h : P' = Q) {J : Ideal A} (hP : P'.toOperators.ideal = J) (hQ : Q.toOperators.ideal = J)
    (d : Matrix ι ι K × Matrix ι ι K) (hdP : d ∈ commutingDeformations P'.x P'.y)
    (hdQ : closedPair Q d) :
    cast (congrArg (fun L : Ideal A => L →ₗ[A] A ⧸ L) hP)
        (commutingDeformationToIdealTangent P' ⟨d, hdP⟩) =
      cast (congrArg (fun L : Ideal A => L →ₗ[A] A ⧸ L) hQ)
        (idealTangent Q d hdQ) := by
  subst Q
  rfl

/-- The matrix direction and the intrinsic Hom tangent of the affine family
agree after identifying the two ideals of the special point. -/
theorem affineChartLiftDirection_tangentEquiv (H : F.TangentFibre) :
    cast (congrArg (fun L : Ideal A => L →ₗ[A] A ⧸ L) (affineTracePoint_ideal F hF))
      (commutingDeformationToIdealTangent P (affineChartLiftDirection F hF H)) =
      F.tangentEquiv H := by
  exact (castIdealTangent_point_eq
    (constant_liftedTangentMatrixPoint_eq_affineTracePoint F hF H).symm
    (affineTracePoint_ideal F hF) (liftedTangentMatrixPoint_reduced_ideal F hF H)
    (chartMatrixDirection (liftedTangentMatrixPoint F hF H))
    (affineChartLiftDirection F hF H).property
    (chartMatrixDirection_closed (liftedTangentMatrixPoint F hF H))).trans
      (tangentEquiv_liftedTangentMatrixPoint F hF H)

private def idealTangentEquivOfEq (I J : Ideal A) (h : I = J) :
    (I →ₗ[A] A ⧸ I) ≃ₗ[K] (J →ₗ[A] A ⧸ J) := by
  subst J
  exact LinearEquiv.refl K _

private theorem idealTangentEquivOfEq_apply (I J : Ideal A) (h : I = J) (u : I →ₗ[A] A ⧸ I) :
    idealTangentEquivOfEq I J h u =
      cast (congrArg (fun L : Ideal A => L →ₗ[A] A ⧸ L) h) u := by
  subst J
  rfl

local notation "pointIdeal" => MonomialChart.Operators.ideal (MatrixPoint.toOperators P)
local notation "tangentTransport" =>
  idealTangentEquivOfEq pointIdeal (AffineFamily.ideal F) (affineTracePoint_ideal F hF)

private theorem tangentTransport_lift (H : F.TangentFibre) :
    tangentTransport (commutingDeformationToIdealTangent P (affineChartLiftDirection F hF H)) =
      F.tangentEquiv H :=
  (idealTangentEquivOfEq_apply pointIdeal F.ideal (affineTracePoint_ideal F hF) _).trans
    (affineChartLiftDirection_tangentEquiv F hF H)

/-- The nondegenerate trace form on the embedded ideal of a field point,
computed in a specified monomial frame. -/
def affineChartTraceForm : LinearMap.BilinForm K (F.ideal →ₗ[A] A ⧸ F.ideal) :=
  LinearMap.BilinForm.congr tangentTransport (chartTraceFormOfLift P)

theorem affineChartTraceForm_eq_tangentFibreTrace (H H' : F.TangentFibre) :
    affineChartTraceForm F hF (F.tangentEquiv H) (F.tangentEquiv H') = tangentFibreTrace .x .y H H' := by
  rw [← tangentTransport_lift F hF H, ← tangentTransport_lift F hF H']
  simp only [affineChartTraceForm, LinearMap.BilinForm.congr_apply, LinearEquiv.symm_apply_apply]
  exact chartTraceFormOfLift_eq_tangentFibreTrace F hF H H'

/-- The induced form on the embedded tangent is independent of the
monomial chart used at this field point. -/
theorem affineChartTraceForm_eq_of_basis {κ : Type*} [Fintype κ] [DecidableEq κ]
    {E' : κ → ℕ × ℕ} (hF' : HasMonomialBasis E' F.ideal) :
    affineChartTraceForm F hF = affineChartTraceForm F hF' := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro ψ
  obtain ⟨H, rfl⟩ := F.tangentEquiv.surjective φ
  obtain ⟨H', rfl⟩ := F.tangentEquiv.surjective ψ
  exact (affineChartTraceForm_eq_tangentFibreTrace F hF H H').trans
    (affineChartTraceForm_eq_tangentFibreTrace F hF' H H').symm

end QtSelection.Geometry.TraceBridge
