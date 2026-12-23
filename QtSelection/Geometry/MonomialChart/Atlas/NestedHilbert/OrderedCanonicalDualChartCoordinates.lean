import Mathlib.Tactic.IrreducibleDef
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedLargerDeterminantChartPullback

/-!
# Native affine coordinates of the actual ordered canonical comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character Representable QuadraticChart

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "X" => Spec (CommRingCat.of R)
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "b" => Spec.algebraMap R A
local notation "g" => orderedNestedFirstToLarge K k ≫ isospectralToHilbert K hm
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "q" => orderedNestedTensorChartBasePoint K k D E
local notation "qA" => (q) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1)
local notation "Q₂" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) (qA)
local notation "H" => ModuleCat.of R (Module.Dual R (⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (Q₂).ideal)))
local notation "DeterminantNative" => (Scheme.Modules.pushforward b).obj
  ((Scheme.Modules.pullback b).obj (tilde (H)))
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

variable (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
  (hs : ∀ t : ULift.{u} (Fin (k + 1)), ferrersWords E (ix (some t)) = ferrersWords D t)
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

/-- Read the direct image of the larger determinant on the same affine
chart, using the native determinant of the larger nested family. The type names the chart as
`Spec R`, as the affine lemmas do. -/
irreducible_def orderedCanonicalDualTargetChartCoordinates :
    ((G).restrict j : (X).Modules) ≅ DeterminantNative :=
  let L := hilbertTautologicalDeterminantDualSheaf K ((k + 1) + 1)
  let G₀ := (Scheme.Modules.pullback g).obj L
  orderedNestedTensorChartPushforwardRestrictIso K k D E G₀ ≪≫
    (Scheme.Modules.pushforward b).mapIso (orderedNestedLargerDeterminantChartPullbackIso K k D E)

end QtSelection.Geometry.MonomialChart.Atlas
