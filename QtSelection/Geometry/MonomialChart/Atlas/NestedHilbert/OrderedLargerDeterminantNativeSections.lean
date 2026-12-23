import QtSelection.Geometry.Canonical.AffineDeterminantEvaluationOnSections
import QtSelection.Geometry.Canonical.SchemeModuleSectionIdentities
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedLargerDeterminantDirectImageEvaluation

/-!
# Native determinant sections and intrinsic polynomial evaluation
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character QuadraticChart Representable

universe u

set_option quotPrecheck false
set_option maxRecDepth 3500
set_option maxHeartbeats 1700000

set_option hygiene false
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "X" => Spec (CommRingCat.of R)
local notation "p" => orderedNestedTensorChartBasePoint K k D E
local notation "F" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  ((p) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "b" => Spec.algebraMap R A
local notation "j" => nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))
local notation "V" => ⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (F).ideal)
local notation "H" => ModuleCat.of R (Module.Dual R (V))
local notation "w" => exteriorPower.ιMulti R ((k + 1) + 1) (fun i ↦
  Ideal.Quotient.mk (F).ideal (MvPolynomial.map (algebraMap K R) (v i)))
local notation "L" => LinearMap.liftBaseChange A ((Algebra.linearMap R A).comp (Module.Dual.eval R (V) (w)))
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))]

variable (v : Fin ((k + 1) + 1) → Plane («R» := K))

/-- In the genuine ordered structure chart, evaluating a native affine
determinant section is the scalar extension of the polynomial functional. -/
theorem orderedCanonicalDualTargetChartCoordinates_app_native_polynomialEvaluation
    (U : (X).Opens) (z : A ⊗[R] H) :
    (orderedNestedTensorChartPushforwardUnitIso K k D E).hom.app U
      ((orderedNestedLargerDeterminantDirectImagePolynomialEvaluation K k v).app (j ''ᵁ U)
        ((orderedCanonicalDualTargetChartCoordinates K k D E).inv.app U
          (affineDeterminantPullbackGenerator R A (H) U z))) =
    tilde.toOpen («R» := CommRingCat.of A) (ModuleCat.of A A) ((b) ⁻¹ᵁ U) ((L) z) := by
  have h := orderedCanonicalDualTargetChartCoordinates_hom_polynomialEvaluation K k D E v
  have ht : orderedNestedLargerDeterminantChartPolynomialEvaluation K k D E v =
      affineDeterminantPullbackFunctional R A (H) (Module.Dual.eval R (V) (w)) := rfl
  rw [ht] at h
  have hq := schemeModule_restrict_square_inv_app (j) h U
    (affineDeterminantPullbackGenerator R A (H) U z)
  have hv := affineDeterminantPullbackFunctional_app_native R A (H) (Module.Dual.eval R (V) (w)) U z
  exact hq.trans hv

end QtSelection.Geometry.MonomialChart.Atlas
