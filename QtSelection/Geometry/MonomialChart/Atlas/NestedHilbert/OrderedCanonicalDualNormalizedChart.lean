import QtSelection.Geometry.Canonical.AffineDualPushforwardDeterminantEvaluation
import QtSelection.Geometry.Canonical.SchemeModuleDualTensorOpenChartCoordinates
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalSheafNativeSections
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualChartCoordinates
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedChartAlgebraSections

/-!
# The ordered canonical determinant comparison with native section coordinates
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option maxHeartbeats 2100000

local notation "O[" Q "]" => (SheafOfModules.unit (Q).ringCatSheaf : (Q).Modules)

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "X" => Spec (CommRingCat.of R)
local notation "Y" => Spec (CommRingCat.of A)
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "b" => Spec.algebraMap R A
local notation "P₀" => (Scheme.Modules.pushforward b).obj (O[Y])
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "M" => orderedNestedTwistedDualSheaf K k
local notation "q" => orderedNestedTensorChartBasePoint K k D E
local notation "qA" => (q) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1)
local notation "Q₁" => nestedHilbertFirstFamily K (k + 1) ((k + 1) + 1) (qA)
local notation "Q₂" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) (qA)
local notation "hq" => nestedHilbert_affinePoint_containment K (k + 1) (q)
local notation "W" => ModuleCat.of R (Module.Dual R (AffineFamily.containmentKernel (Q₁) (Q₂) (hq)))
local notation "H" => ModuleCat.of R (Module.Dual R (⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (Q₂).ideal)))
local notation "r" => orderedNestedTensorChartPushforwardUnitIso K k D E
local notation "eω" => nestedCanonicalSheafChartIsoOfSections K D E hDE ix hs hn
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

variable (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
  (hs : ∀ i : ULift.{u} (Fin (k + 1)), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

include hDE ix hs in

/-- The twisted dual on the actual affine chart, with the canonical module
read in its native residual-dual coordinates. -/
def orderedCanonicalDualNormalizedSourceChartIso :
    (M).restrict j ≅ schemeModuleTensor (schemeModuleInternalHom (P₀) (O[X])) (tilde (W)) :=
  schemeModuleDualTensorOpenChartIso j (r) (eω)

/-- The determinant comparison on a compatible Ferrers chart using the
actual affine section model of the canonical line. -/
irreducible_def orderedCanonicalDualNormalizedChartIso :
    (M).restrict j ≅ (G).restrict j := by
  let : Module.Finite R A := orderedChartFiberRing_finite K D R hn
  let : Module.Projective R A := orderedNestedTensorChart_projective K k D E
  exact orderedCanonicalDualNormalizedSourceChartIso K k D E hDE ix hs ≪≫
    affinePushforwardDualTensorIsoOfDeterminant R A (W) (H)
      (orderedNestedTensorChartDeterminantEquiv K k D E hSocle) ≪≫
    (orderedCanonicalDualTargetChartCoordinates K k D E).symm

/-- The native determinant generator is a section of the actual
determinant direct image on the chart. -/
def orderedCanonicalDualChartDeterminantGenerator (U : (X).Opens) (v : A ⊗[R] (H)) :
    Γ((G).restrict j, U) :=
  (orderedCanonicalDualTargetChartCoordinates K k D E).inv.app U
    (affineDeterminantPullbackGenerator R A (H) U v)

end QtSelection.Geometry.MonomialChart.Atlas
