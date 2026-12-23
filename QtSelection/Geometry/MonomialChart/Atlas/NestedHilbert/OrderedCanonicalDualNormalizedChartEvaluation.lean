import QtSelection.Geometry.Canonical.AffineDeterminantOpenChartEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualNormalizedChart

/-!
# Native evaluation of the normalized ordered canonical comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option maxRecDepth 3600
set_option maxHeartbeats 2100000

local notation "O[" Q "]" => (SheafOfModules.unit (Q).ringCatSheaf : (Q).Modules)

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "X" => Spec (CommRingCat.of R)
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "p" => orderedNestedFirstToNested K k
local notation "ω" => nestedHilbertCanonicalSheaf K (k + 1)
local notation "P" => (Scheme.Modules.pushforward p).obj (O[Z])
local notation "q" => orderedNestedTensorChartBasePoint K k D E
local notation "qA" => (q) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1)
local notation "Q₁" => nestedHilbertFirstFamily K (k + 1) ((k + 1) + 1) (qA)
local notation "Q₂" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) (qA)
local notation "hq" => nestedHilbert_affinePoint_containment K (k + 1) (q)
local notation "W" => ModuleCat.of R (Module.Dual R (AffineFamily.containmentKernel (Q₁) (Q₂) (hq)))
local notation "H" => ModuleCat.of R (Module.Dual R (⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (Q₂).ideal)))
local notation "F" => schemeModuleDualTensorInternalHomMap (P) (ω)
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

/-- The normalized inverse chart map, evaluated on a genuine algebra
section, is the affine coinduction value in the actual canonical module. -/
theorem orderedCanonicalDualNormalizedChartIso_inv_ambient_eval
    (U : (X).Opens) (v : A ⊗[R] (H)) (x : A) :
    let y := orderedCanonicalDualChartDeterminantGenerator K k D E U v
    let s := (orderedCanonicalDualNormalizedChartIso K k D E hDE ix hs hSocle).inv.app U y
    schemeModuleInternalHomSectionEval (P) (ω) (j ''ᵁ U) ((F).app (j ''ᵁ U) s)
      (orderedCanonicalDualChartAlgebraGenerator K k D E U x) =
    (eω).inv.app U (tilde.toOpen (W) U ((affineDualProjectionToCoinduced R A (W)
      (orderedNestedTensorChartDeterminantEquiv K k D E hSocle v)).eval x)) := by
  let : Module.Finite R A := orderedChartFiberRing_finite K D R hn
  let : Module.Projective R A := orderedNestedTensorChart_projective K k D E
  exact affineDeterminantOpenChart_inv_eval_of_eq R A (W) (H) (j) (r) (eω)
    (orderedCanonicalDualTargetChartCoordinates K k D E)
    (orderedNestedTensorChartDeterminantEquiv K k D E hSocle)
    (orderedCanonicalDualNormalizedChartIso_def K k D E hDE ix hs hSocle) U v x rfl rfl

end QtSelection.Geometry.MonomialChart.Atlas
