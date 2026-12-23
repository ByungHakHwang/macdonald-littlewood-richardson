import QtSelection.Geometry.MonomialTangent.TracePairingDiagram
import QtSelection.Geometry.MonomialTangent.TraceBridgeWeights
import QtSelection.Geometry.MonomialTangent.TracePairingGraded

/-!
# Bidegrees of the monomial tangent trace pairing

Each homogeneous ideal tangent has a homogeneous matrix representative.
The trace form pairs the complementary lower and upper hook sectors.
-/

noncomputable section


namespace QtSelection.Geometry.MonomialTangent

open TraceBridge SymplecticReduction MvPolynomial
open MonomialChart.Representable (MatrixPoint)

variable (K : Type*) [Field K] (μ : YoungDiagram)

local notation "A" => MvPolynomial (Fin 2) K
local notation "I" => diagramIdeal K μ
local notation "H" => I →ₗ[A] (A ⧸ I)
local notation "P" => diagramMatrixPoint K μ
local notation "X₀" => MatrixPoint.x (diagramMatrixPoint K μ)
local notation "Y₀" => MatrixPoint.y (diagramMatrixPoint K μ)
local notation "S" => commutingDeformations X₀ Y₀

private theorem submodule_mem_of_eq {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (G : Submodule R V) {x y : V} (hEq : x = y) (hy : y ∈ G) : x ∈ G :=
  hEq.symm ▸ hy

local notation "modelSectorProof(" d "," p "," hp ")" =>
  submodule_mem_of_eq (homogeneousSector K μ (Prod.fst d) (Prod.snd d))
    (monomialMatrixToTangent_apply K μ p)
    (idealTangent_mem_homogeneousSector_of_hasMatrixWeight μ (Subtype.val p)
      (closedPair_of_commutingDeformation P p) hp)

theorem monomialMatrixToTangent_mem_sector (d : ℤ × ℤ) (p : S)
    (hp : HasMatrixWeight (cellMatrixDegree μ) d p.val) :
    type_of% (modelSectorProof(d, p, hp)) := modelSectorProof(d, p, hp)

local notation "chartXShift" => Iff.mp (matrixWeight_iff_hasMatrixShift μ) (weight_P_x (K := K) μ)
local notation "chartYShift" => Iff.mp (matrixWeight_iff_hasMatrixShift μ) (weight_P_y (K := K) μ)

/-- On the monomial Hilbert tangent, the actual trace form pairs bidegrees
only when they sum to `(-1,-1)`. -/
theorem monomialTraceForm_eq_zero_of_weight {d e : ℤ × ℤ} {φ ψ : H}
    (hφ : φ ∈ homogeneousSector K μ d.1 d.2) (hψ : ψ ∈ homogeneousSector K μ e.1 e.2)
    (h : d + e ≠ (-1, -1)) :
    type_of% (TracePairingDiagram.graded_traceForm_eq_zero μ (cellMatrixDegree μ)
      X₀ Y₀ chartXShift chartYShift _
      (monomialMatrixToTangent_surjective K μ) (monomialMatrixToTangent_mem_sector K μ)
      (monomialTraceForm K μ) (monomialTraceForm_mk K μ) hφ hψ h) :=
  TracePairingDiagram.graded_traceForm_eq_zero μ (cellMatrixDegree μ)
    X₀ Y₀ chartXShift chartYShift _
    (monomialMatrixToTangent_surjective K μ) (monomialMatrixToTangent_mem_sector K μ)
    (monomialTraceForm K μ) (monomialTraceForm_mk K μ) hφ hψ h

theorem monomialTraceForm_pairsComplementaryDegrees :
    tracePairsComplementaryDegrees K μ (monomialTraceForm K μ) :=
  fun {_ _ _ _} => monomialTraceForm_eq_zero_of_weight K μ

section HookSectors

variable (a l : ℕ)

local notation "L" => homogeneousSector K μ (Prod.fst (lowerWeight a l)) (Prod.snd (lowerWeight a l))
local notation "U" => homogeneousSector K μ (Prod.fst (upperWeight a l)) (Prod.snd (upperWeight a l))

/-- The actual trace form perfectly pairs the upper and lower sectors at each hook. -/
def upperHookTraceDualEquiv : U ≃ₗ[K] Module.Dual K L :=
  gradedUpperHookDualEquiv K μ a l (monomialTraceForm K μ)
    (monomialTraceForm_nondegenerate K μ) (monomialTraceForm_eq_zero_of_weight K μ)

@[simp] theorem upperHookTraceDualEquiv_apply (z : U) (w : L) :
    type_of% (gradedUpperHookDualEquiv_apply K μ a l (monomialTraceForm K μ)
      (monomialTraceForm_nondegenerate K μ) (monomialTraceForm_eq_zero_of_weight K μ) z w) :=
  gradedUpperHookDualEquiv_apply K μ a l (monomialTraceForm K μ)
    (monomialTraceForm_nondegenerate K μ) (monomialTraceForm_eq_zero_of_weight K μ) z w

end HookSectors

end QtSelection.Geometry.MonomialTangent
