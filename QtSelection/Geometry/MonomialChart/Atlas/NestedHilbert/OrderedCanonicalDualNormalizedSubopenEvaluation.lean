import QtSelection.Geometry.Canonical.OpenChartInternalHomEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualNormalizedChartEvaluation

/-!
# Native determinant evaluation on ambient subopens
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
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "X" => Spec (CommRingCat.of R)
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "p" => orderedNestedFirstToNested K k
local notation "ω" => nestedHilbertCanonicalSheaf K (k + 1)
local notation "P" => (Scheme.Modules.pushforward p).obj (O[Z])
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "M" => orderedNestedTwistedDualSheaf K k
local notation "q" => orderedNestedTensorChartBasePoint K k D E
local notation "qA" => (q) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1)
local notation "Q₁" => nestedHilbertFirstFamily K (k + 1) ((k + 1) + 1) (qA)
local notation "Q₂" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) (qA)
local notation "hq" => nestedHilbert_affinePoint_containment K (k + 1) (q)
local notation "W" => ModuleCat.of R (Module.Dual R (AffineFamily.containmentKernel (Q₁) (Q₂) (hq)))
local notation "H" => ModuleCat.of R (Module.Dual R (⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (Q₂).ideal)))
local notation "F" => schemeModuleDualTensorInternalHomMap (P) (ω)
local notation "eω" => nestedCanonicalSheafChartIsoOfSections K D E hDE ix hs hn
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

variable (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
  (hs : ∀ i : ULift.{u} (Fin (k + 1)), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

/-- The normalized inverse comparison on any ambient subopen evaluates in
native affine coordinates, with the canonical result carried to that subopen. -/
theorem orderedCanonicalDualNormalizedChartIso_inv_subopen_eval
    (U : (X).Opens) (V : (N).Opens) (hUV : j ''ᵁ U = V) (hle : V ≤ (j).opensRange)
    (v : A ⊗[R] (H)) (x : A) :
    let t := orderedCanonicalDualNormalizedChartIso K k D E hDE ix hs hSocle
    let z := orderedCanonicalDualChartDeterminantGenerator K k D E U v
    let y := orderedCanonicalDualChartAlgebraGenerator K k D E U x
    let x₀ := (P).presheaf.map (eqToHom hUV.symm).op y
    let z₀ := (G).presheaf.map (eqToHom hUV.symm).op z
    let s := moduleMorphismOnOpen (j).opensRange (moduleIsoOnChartImage j t).inv hle z₀
    schemeModuleInternalHomSectionEval (P) (ω) V ((F).app V s) x₀ =
      (ω).presheaf.map (eqToHom hUV.symm).op ((eω).inv.app U (tilde.toOpen (W) U
        ((affineDualProjectionToCoinduced R A (W)
          (orderedNestedTensorChartDeterminantEquiv K k D E hSocle v)).eval x))) := by
  intro t z y x₀ z₀ s
  refine (moduleIsoOnChartImage_inv_apply_sectionEval_subopen («M» := M) j (F) t U V
    hUV hle z y).trans ?_
  exact congrArg ((ω).presheaf.map (eqToHom hUV.symm).op)
    (orderedCanonicalDualNormalizedChartIso_inv_ambient_eval K k D E hDE ix hs hSocle U v x)

end QtSelection.Geometry.MonomialChart.Atlas
