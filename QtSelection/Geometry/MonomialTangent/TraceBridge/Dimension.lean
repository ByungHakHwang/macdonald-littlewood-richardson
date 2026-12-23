import QtSelection.Geometry.MonomialTangent.TraceBridge.Family
import QtSelection.Geometry.MonomialChart.Representable.AffineFamily

/-!
# Dimension of the ideal tangent in a monomial chart

Every ideal tangent is induced by commuting multiplication matrices over
the dual numbers. Modulo infinitesimal conjugation, these directions are
therefore equivalent to the ideal tangent at any point of the chart.
-/

noncomputable section

namespace QtSelection.Geometry.TraceBridge

open MvPolynomial TrivSqZeroExt SymplecticReduction
open QuadraticChart (Plane PlaneVar)
open MonomialChart Representable

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {E : ι → ℕ × ℕ} (P : MatrixPoint K E)

local notation "A" => Plane (R := K)
local notation "M" => Matrix ι ι K
local notation "I" => P.toOperators.ideal
local notation "T" => (I →ₗ[A] A ⧸ I)

private theorem idealOfHom_idealTangent_of_eq {P' : MatrixPoint K E}
    (h : P' = P) (d : M × M) (hd : closedPair P' d) :
    idealOfHom P'.toOperators.ideal (idealTangent P' d hd) =
      idealOfHom I (idealTangent P d (h ▸ hd)) := by
  subst P'
  rfl

/-- Every tangent to the embedded chart is represented by a commuting matrix
direction, and hence by a class modulo infinitesimal conjugation. -/
theorem reducedIdealTangentMap_surjective : Function.Surjective (reducedIdealTangentMap P) := by
  intro φ
  let F := P.toOperators.toChartIdeal.toAffineFamily (n := Fintype.card ι) rfl
  let hF : HasMonomialBasis E F.ideal := P.toOperators.toChartIdeal.property
  let G := F.tangentEquiv.symm φ
  let Q := liftedTangentMatrixPoint F hF G
  have hP : constantChartPoint Q = P := by
    apply (MatrixPoint.equivOperators (R := K) (exponents := E)).injective
    apply (Operators.equivChartIdeal (Pi.basisFun K ι) E).injective
    apply Subtype.ext
    change (constantChartPoint Q).toOperators.ideal = P.toOperators.ideal
    exact liftedTangentMatrixPoint_reduced_ideal F hF G
  let d := chartMatrixDirection Q
  have hd : closedPair P d := hP ▸ chartMatrixDirection_closed Q
  let dir : commutingDeformations P.x P.y := ⟨d, (LinearMap.mem_ker).mpr
    ((closedPair_iff P d).mp hd)⟩
  refine ⟨Submodule.Quotient.mk dir, ?_⟩
  rw [reducedIdealTangentMap_mk, commutingDeformationToIdealTangent, tangentLinearMap_apply]
  change idealTangent P d hd = φ
  apply (tangentLiftEquiv I).symm.injective
  apply Subtype.ext
  change idealOfHom I (idealTangent P d hd) = idealOfHom I φ
  have hLift := idealOfHom_liftedTangentMatrixPoint F hF G
  dsimp only at hLift
  rw [show F.tangentEquiv G = φ from F.tangentEquiv.apply_symm_apply φ] at hLift
  exact (idealOfHom_idealTangent_of_eq P hP d (chartMatrixDirection_closed Q)).symm.trans hLift

/-- Commuting matrix directions modulo gauge give the ideal tangent with no
dimension assumption. -/
def reducedIdealTangentEquivOfLift : reducedSpace P.x P.y ≃ₗ[K] T :=
  LinearEquiv.ofBijective (reducedIdealTangentMap P)
    ⟨reducedIdealTangentMap_injective P, reducedIdealTangentMap_surjective P⟩

theorem finiteDimensional_chartIdealTangent : FiniteDimensional K T :=
  FiniteDimensional.of_surjective (reducedIdealTangentMap P) (reducedIdealTangentMap_surjective P)

/-- Any chart point has ideal tangent dimension twice the size of its
prescribed monomial basis. -/
theorem finrank_chartIdealTangent : Module.finrank K T = 2 * Fintype.card ι :=
  (reducedIdealTangentEquivOfLift P).finrank_eq.symm.trans
    (finrank_reducedSpace_of_wordBasis P.x P.y P.commute P.vector E P.word_eq)

/-- The trace form on the entire ideal tangent of any chart point. -/
def chartTraceFormOfLift : LinearMap.BilinForm K T :=
  let _ := finiteDimensional_chartIdealTangent P
  chartTraceForm P (finrank_chartIdealTangent P)

theorem chartTraceFormOfLift_mk (p q : commutingDeformations P.x P.y) :
    chartTraceFormOfLift P (commutingDeformationToIdealTangent P p)
      (commutingDeformationToIdealTangent P q) = traceForm p.val q.val := by
  let _ := finiteDimensional_chartIdealTangent P
  exact chartTraceForm_mk P (finrank_chartIdealTangent P) p q

theorem chartTraceFormOfLift_nondegenerate : (chartTraceFormOfLift P).Nondegenerate := by
  let _ := finiteDimensional_chartIdealTangent P
  exact chartTraceForm_nondegenerate P (finrank_chartIdealTangent P)

theorem chartTraceFormOfLift_isAlt : (chartTraceFormOfLift P).IsAlt := by
  let _ := finiteDimensional_chartIdealTangent P
  exact chartTraceForm_isAlt P (finrank_chartIdealTangent P)

end QtSelection.Geometry.TraceBridge
