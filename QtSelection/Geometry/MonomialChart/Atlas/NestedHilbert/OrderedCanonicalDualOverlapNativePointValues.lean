import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapNativeCoefficient
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedChartSmallerFamilyBaseChange

/-!
# Native coinduction values for the two presentations of the overlap
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Character QuadraticChart Representable

universe u

set_option quotPrecheck false
set_option maxHeartbeats 5600000

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "B₂" => orderedChartFiberRing K D' T
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "j₁" => nestedChartToGlobal K D E hn hm
local notation "j₂" => nestedChartToGlobal K D' E' hn hm
local notation "f₁" => nestedChartOverlapFirstCoeffHom K D E D' E'
local notation "f₂" => nestedChartOverlapSecondCoeffHom K D E D' E' hn hm
local notation "q₁" => Spec.map (CommRingCat.ofHom (f₁).toRingHom) ≫ (j₁)
local notation "q₂" => Spec.map (CommRingCat.ofHom (f₂).toRingHom) ≫ (j₂)
local notation "ι" => nestedHilbertInclusion K (k + 1) ((k + 1) + 1)
local notation "F₁" => nestedHilbertFirstFamily K (k + 1) ((k + 1) + 1) ((q₁) ≫ (ι))
local notation "F₂" => nestedHilbertFirstFamily K (k + 1) ((k + 1) + 1) ((q₂) ≫ (ι))
local notation "G₁" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) ((q₁) ≫ (ι))
local notation "G₂" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) ((q₂) ≫ (ι))
local notation "hQ" => @id ((q₁) = (q₂))
  (nestedChartOverlapClassifying_eq K (n := k + 1) hn D D' E E')
local notation "hF" => congrArg (fun t : Spec (CommRingCat.of T) ⟶ (N) ↦
  nestedHilbertFirstFamily K (k + 1) ((k + 1) + 1) (t ≫ (ι))) (hQ)
local notation "hG" => congrArg (fun t : Spec (CommRingCat.of T) ⟶ (N) ↦
  nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) (t ≫ (ι))) (hQ)
local notation "c₁" => nestedHilbert_affinePoint_containment K (k + 1) (q₁)
local notation "c₂" => nestedHilbert_affinePoint_containment K (k + 1) (q₂)
local notation "hT₁" => nestedChartRefinement_smallFamily_of_universalBaseChange K D E hn (f₁)
local notation "hT₂" => nestedChartRefinement_smallFamily_of_universalBaseChange K D' E' hn (f₂)
local notation "hS" => orderedNestedOverlapSmaller_classifying_eq K k D D' E E'
local notation "β" => orderedChartFiberOverlapEquiv K D D' hn T (hS)
local notation "d₁" => orderedCanonicalDualChartCoefficientEquiv K k D hSocle T (F₁) (G₁) (hT₁) (c₁)
local notation "d₂" => orderedCanonicalDualChartCoefficientEquiv K k D' hSocle T (F₂) (G₂) (hT₂) (c₂)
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
  [Module.Finite (CoordinateRing K (ferrersWords D')) (reducedOrderedChartRing K D')]
  [Module.Projective (CoordinateRing K (ferrersWords D')) (reducedOrderedChartRing K D')]
  [Module.Finite (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D' (nestedChartOverlapRing K D E D' E'))]
  [Module.Projective (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D' (nestedChartOverlapRing K D E D' E'))]

/-- The two affine presentations of the common Ferrers point have the same
coinduction evaluation on corresponding determinant and residual data. -/
theorem orderedCanonicalDualOverlapNativePointCoefficient_eq
    (a b : B₂) (ℓ : Dual T (⋀[T]^((k + 1) + 1) (MvPolynomial PlaneVar T ⧸ (G₂).ideal)))
    (v : containmentKernel (F₁) (G₁) (c₁)) :
    (((d₂) (a ⊗ₜ[T] ℓ)).eval b)
      (containmentKernelCongr (n := k + 1) (m := (k + 1) + 1)
        (F := F₁) (F' := F₂) (G := G₁) (G' := G₂) (c₁) (c₂) (hF) (hG) v) =
    (((d₁) ((β) a ⊗ₜ[T] familyDeterminantDualCongr (G₂) (G₁) (hG).symm ℓ)).eval ((β) b)) v :=
  orderedCanonicalDualOverlapNativeCoefficient_eq K k D E D' E' hSocle
    (F₁) (F₂) (G₁) (G₂) (hF) (hG) (hT₁) (hT₂) (c₁) (c₂) a b ℓ v

end QtSelection.Geometry.MonomialChart.Atlas
