import QtSelection.Geometry.MonomialTangent.TraceBridgeDiagram

/-!
# The trace form on the monomial ideal tangent

The commuting-matrix reduction transports the trace pairing to the
canonical ambient tangent of a Young diagram.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialTangent

open TraceBridge SymplecticReduction MvPolynomial
open QuadraticChart (Plane)
open MonomialChart.Representable (MatrixPoint)

-- Prove the transport formulas once for an arbitrary chart and equivalence.
section TraceTransport

set_option quotPrecheck false
set_option hygiene false
local notation "X₀" => MatrixPoint.x P
local notation "Y₀" => MatrixPoint.y P
local notation "S" => commutingDeformations X₀ Y₀
set_option hygiene true

variable {K ι W : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [AddCommMonoid W] [Module K W]
  {exponents : ι → ℕ × ℕ} (P : MatrixPoint K exponents)
  [FiniteDimensional K
    (P.toOperators.ideal →ₗ[Plane (R := K)] Plane (R := K) ⧸ P.toOperators.ideal)]
  (e : (P.toOperators.ideal →ₗ[Plane (R := K)] Plane (R := K) ⧸ P.toOperators.ideal) ≃ₗ[K] W)
  (hRank : Module.finrank K
    (P.toOperators.ideal →ₗ[Plane (R := K)] Plane (R := K) ⧸ P.toOperators.ideal) =
      2 * Fintype.card ι)

private def traceTransport : LinearMap.BilinForm K W :=
  LinearMap.BilinForm.congr e (chartTraceForm P hRank)

private theorem traceTransport_nondegenerate : (traceTransport P e hRank).Nondegenerate :=
  LinearMap.BilinForm.Nondegenerate.congr e (chartTraceForm_nondegenerate P hRank)

private def matrixTangentTransport : S →ₗ[K] W :=
  e.toLinearMap.comp (commutingDeformationToIdealTangent P)

omit [FiniteDimensional K
    (P.toOperators.ideal →ₗ[Plane (R := K)] Plane (R := K) ⧸ P.toOperators.ideal)] in
theorem closedPair_of_commutingDeformation (p : S) : closedPair P p.val :=
  (closedPair_iff P p.val).mpr (LinearMap.mem_ker.mp p.prop)

include hRank in
private theorem matrixTangentTransport_surjective :
    Function.Surjective (matrixTangentTransport P e) := by
  intro w
  obtain ⟨z, hz⟩ := ((reducedIdealTangentEquiv P hRank).trans e).surjective w
  obtain ⟨p, rfl⟩ := (gaugeInDeformations X₀ Y₀).mkQ_surjective z
  refine ⟨p, ?_⟩
  rw [LinearEquiv.trans_apply, Submodule.mkQ_apply, reducedIdealTangentEquiv,
    LinearMap.linearEquivOfInjective_apply, reducedIdealTangentMap_mk] at hz
  exact hz

private theorem traceTransport_mk (p q : S) :
    traceTransport P e hRank (matrixTangentTransport P e p) (matrixTangentTransport P e q) =
      traceForm p.val q.val := by
  simp only [traceTransport, matrixTangentTransport, LinearMap.BilinForm.congr_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, chartTraceForm_mk]

include hRank in
private theorem exactSurjective (F : S →ₗ[K] W)
    (hF : F = matrixTangentTransport P e) :
    Function.Surjective F := hF.symm ▸ matrixTangentTransport_surjective P e hRank

private theorem exactTraceOnMatrices (B : LinearMap.BilinForm K W) (F : S →ₗ[K] W)
    (hB : B = traceTransport P e hRank) (hF : F = matrixTangentTransport P e) (p q : S) :
    B (F p) (F q) = traceForm p.val q.val := by
  subst B
  subst F
  exact traceTransport_mk P e hRank p q

end TraceTransport

variable (K : Type*) [Field K] (μ : YoungDiagram)

local notation "A" => MvPolynomial (Fin 2) K
local notation "I" => diagramIdeal K μ
local notation "H" => I →ₗ[A] (A ⧸ I)
local notation "P" => diagramMatrixPoint K μ
local notation "X₀" => MatrixPoint.x (diagramMatrixPoint K μ)
local notation "Y₀" => MatrixPoint.y (diagramMatrixPoint K μ)
local notation "S" => commutingDeformations X₀ Y₀

local instance : FiniteDimensional K
    ((diagramMatrixPoint K μ).toOperators.ideal →ₗ[Plane (R := K)]
      Plane (R := K) ⧸ (diagramMatrixPoint K μ).toOperators.ideal) := by
  let _ := finiteDimensional_monomialTangent K μ
  exact (diagramMatrixTangentEquiv K μ).symm.finiteDimensional

local notation "monomialChartEquiv" => diagramMatrixTangentEquiv K μ
local notation "monomialChartRank" => finrank_diagramMatrixTangent K μ

/-- The concrete trace pairing on the ambient monomial Hilbert tangent. -/
def monomialTraceForm : LinearMap.BilinForm K H :=
  traceTransport P monomialChartEquiv monomialChartRank

theorem monomialTraceForm_nondegenerate :
    type_of% (traceTransport_nondegenerate P monomialChartEquiv monomialChartRank) :=
  traceTransport_nondegenerate P monomialChartEquiv monomialChartRank

local notation "matrixModel" => transportCommutingDeformation P I monomialChartEquiv
local notation "matrixModel_eq" => transportCommutingDeformation_eq_comp P I monomialChartEquiv

theorem monomialMatrixToTangent_surjective :
    type_of% (exactSurjective P monomialChartEquiv monomialChartRank matrixModel matrixModel_eq) :=
  exactSurjective P monomialChartEquiv monomialChartRank matrixModel matrixModel_eq

theorem monomialTraceForm_mk (p q : S) :
    type_of% (exactTraceOnMatrices P monomialChartEquiv monomialChartRank
      (monomialTraceForm K μ) matrixModel rfl matrixModel_eq p q) :=
  exactTraceOnMatrices P monomialChartEquiv monomialChartRank (monomialTraceForm K μ)
    matrixModel rfl matrixModel_eq p q

theorem monomialMatrixToTangent_apply (p : S) :
    type_of% (transportCommutingDeformation_apply P I monomialChartEquiv p) :=
  transportCommutingDeformation_apply P I monomialChartEquiv p

end QtSelection.Geometry.MonomialTangent
