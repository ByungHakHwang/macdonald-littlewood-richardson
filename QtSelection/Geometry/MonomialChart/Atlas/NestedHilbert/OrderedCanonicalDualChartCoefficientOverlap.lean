import QtSelection.Geometry.Character.OrderedChartCoinducedDeterminantClassifiedReverseOverlap
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualChartCoefficient

/-!
# The coinduced determinant transition in the native chart coordinates
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Character QuadraticChart Representable

universe u

set_option maxRecDepth 3500

set_option quotPrecheck false
set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "B" => CoordinateRing K (ferrersWords D)
local notation "B'" => CoordinateRing K (ferrersWords D')
local notation "A'" => orderedChartFiberRing K D' T
local notation "β" => orderedChartFiberOverlapEquiv K D D' hn T h
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D D' : FerrersIndex.{u} (k + 1)) (T : Type u) [CommRing T]
  [Algebra K T] [Algebra (CoordinateRing K (ferrersWords D)) T]
  [Algebra (CoordinateRing K (ferrersWords D')) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords D')) T]
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]
  [Module.Projective (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Finite (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Projective (CoordinateRing K (ferrersWords D')) (reducedOrderedChartRing K D')]
  [Module.Finite (CoordinateRing K (ferrersWords D')) (reducedOrderedChartRing K D')]
  [Module.Finite T (orderedChartFiberRing K D T)] [Module.Projective T (orderedChartFiberRing K D T)]
  [Module.Finite T (orderedChartFiberRing K D' T)] [Module.Projective T (orderedChartFiberRing K D' T)]

variable (h : Spec.algebraMap (CoordinateRing K (ferrersWords D)) T ≫
    ferrersChartInclusion K (Nat.succ_pos k) D =
  Spec.algebraMap (CoordinateRing K (ferrersWords D')) T ≫ ferrersChartInclusion K (Nat.succ_pos k) D')
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

/-- The native refined chart coefficient equivalences give equal coinduction
values on corresponding ordered algebra elements and residual vectors. -/
theorem orderedCanonicalDualChartCoefficient_overlap_eval_reverse
    (F F' : AffineFamily PlaneVar T (k + 1)) (G G' : AffineFamily PlaneVar T ((k + 1) + 1))
    (hF : F = F') (hG : G = G')
    (hD : (orderedCanonicalDualOriginalSmallerFamily K k D).baseChange (algebraMap B T) = F)
    (hD' : (orderedCanonicalDualOriginalSmallerFamily K k D').baseChange (algebraMap B' T) = F')
    (cD : G.ideal ≤ F.ideal) (cD' : G'.ideal ≤ F'.ideal)
    (a b : A') (ℓ : Dual T (⋀[T]^((k + 1) + 1) (MvPolynomial PlaneVar T ⧸ G'.ideal)))
    (v : containmentKernel F G cD) :
    ((orderedCanonicalDualChartCoefficientEquiv K k D' hSocle T F' G' hD' cD'
      (a ⊗ₜ[T] ℓ)).eval b) (containmentKernelCongr cD cD' hF hG v) =
    ((orderedCanonicalDualChartCoefficientEquiv K k D hSocle T F G hD cD
      ((β) a ⊗ₜ[T] familyDeterminantDualCongr G' G hG.symm ℓ)).eval ((β) b)) v :=
  orderedChartCoinducedDeterminant_overlap_eval_reverse_of_classification
    K D D' hn T h hSocle F F' G G' hF hG hD hD' cD cD' a b ℓ v

end QtSelection.Geometry.MonomialChart.Atlas
