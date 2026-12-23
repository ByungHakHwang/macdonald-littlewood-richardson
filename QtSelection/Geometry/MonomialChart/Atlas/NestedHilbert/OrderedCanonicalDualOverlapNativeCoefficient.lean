import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualChartCoefficientOverlap
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualSmallerOverlap

/-!
# Coinduction evaluated over the actual common coefficient ring
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Character QuadraticChart Representable

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "B" => CoordinateRing K (ferrersWords D)
local notation "B₂" => orderedChartFiberRing K D' T
local notation "hS" => orderedNestedOverlapSmaller_classifying_eq K k D D' E E'
local notation "β" => orderedChartFiberOverlapEquiv K D D' hn T (hS)
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapFirstSmallerAlgebra
  orderedNestedOverlapSecondSmallerAlgebra

variable [Module.Finite (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Projective (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Finite (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D (nestedChartOverlapRing K D E D' E'))]
  [Module.Projective (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D (nestedChartOverlapRing K D E D' E'))]
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

variable [Module.Finite (CoordinateRing K (ferrersWords D')) (reducedOrderedChartRing K D')]
  [Module.Projective (CoordinateRing K (ferrersWords D')) (reducedOrderedChartRing K D')]
  [Module.Finite (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D' (nestedChartOverlapRing K D E D' E'))]
  [Module.Projective (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D' (nestedChartOverlapRing K D E D' E'))]

/-- The two native coefficient pairings agree over the actual overlap ring
for corresponding ordered algebra elements and residual vectors. -/
theorem orderedCanonicalDualOverlapNativeCoefficient_eq
    (firstFamily secondFamily : AffineFamily PlaneVar T (k + 1)) (firstLarger secondLarger : AffineFamily PlaneVar T ((k + 1) + 1))
    (hfirstFamily₂ : firstFamily = secondFamily) (hfirstLarger₂ : firstLarger = secondLarger)
    (hD₁ : (orderedCanonicalDualOriginalSmallerFamily K k D).baseChange (algebraMap B T) = firstFamily)
    (hD₂ : (orderedCanonicalDualOriginalSmallerFamily K k D').baseChange
      (algebraMap (CoordinateRing K (ferrersWords D')) T) = secondFamily)
    (c₁ : firstLarger.ideal ≤ firstFamily.ideal) (c₂' : secondLarger.ideal ≤ secondFamily.ideal)
    (a b : B₂) (l : Dual T (⋀[T]^((k + 1) + 1) (MvPolynomial PlaneVar T ⧸ secondLarger.ideal)))
    (v : containmentKernel firstFamily firstLarger c₁) :
    ((orderedCanonicalDualChartCoefficientEquiv K k D' hSocle T secondFamily secondLarger hD₂ c₂'
      (a ⊗ₜ[T] l)).eval b) (containmentKernelCongr c₁ c₂' hfirstFamily₂ hfirstLarger₂ v) =
    ((orderedCanonicalDualChartCoefficientEquiv K k D hSocle T firstFamily firstLarger hD₁ c₁
      ((β) a ⊗ₜ[T] familyDeterminantDualCongr secondLarger firstLarger hfirstLarger₂.symm l)).eval ((β) b)) v := by
  let _ : @IsScalarTower K B T
      ((by infer_instance) : Algebra K B).toSMul
      (orderedNestedOverlapFirstSmallerAlgebra K k D D' E E').toSMul
      (nestedChartOverlapAlgebra K D E D' E').toSMul :=
    IsScalarTower.of_algHom (orderedNestedOverlapFirstSmallerCoeff K k D D' E E')
  let _ : @IsScalarTower K (CoordinateRing K (ferrersWords D')) T
      ((by infer_instance) : Algebra K (CoordinateRing K (ferrersWords D'))).toSMul
      (orderedNestedOverlapSecondSmallerAlgebra K k D D' E E').toSMul
      (nestedChartOverlapAlgebra K D E D' E').toSMul :=
    IsScalarTower.of_algHom (orderedNestedOverlapSecondSmallerCoeff K k D D' E E')
  exact orderedCanonicalDualChartCoefficient_overlap_eval_reverse
    K k D D' T (hS) hSocle firstFamily secondFamily firstLarger secondLarger hfirstFamily₂ hfirstLarger₂ hD₁ hD₂ c₁ c₂' a b l v

end QtSelection.Geometry.MonomialChart.Atlas
