import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualOverlapNativePointValues
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualSectionTransferredValues

/-!
# Native coinduction evaluated on the canonical residual kernel
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Character QuadraticChart Representable

universe u

set_option quotPrecheck false
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapFirstSmallerAlgebra
  orderedNestedOverlapSecondSmallerAlgebra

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
omit [Algebra ℚ K] [IsAlgClosed K] [Flat (isospectralToHilbert K hn)] in
private theorem overlapCanonicalNativePoints_eq : (q₁) = (q₂) :=
  nestedChartOverlapClassifying_eq K (n := k + 1) hn D D' E E'

local notation "hQ" => overlapCanonicalNativePoints_eq K k D E D' E'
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

set_option hygiene false
local notation "d₁" => orderedCanonicalDualChartCoefficientEquiv K k D hSocle T (F₁) (G₁) (hT₁) (c₁)
local notation "d₂" => orderedCanonicalDualChartCoefficientEquiv K k D' hSocle T (F₂) (G₂) (hT₂) (c₂)
local notation "ω" => nestedHilbertCanonicalSheaf K (k + 1)
local notation "C₁" => containmentKernel (F₁) (G₁) (c₁)
local notation "C₂" => containmentKernel (F₂) (G₂) (c₂)
set_option hygiene true

variable [Module.Finite (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Projective (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Finite (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D (nestedChartOverlapRing K D E D' E'))]
  [Module.Projective (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D (nestedChartOverlapRing K D E D' E'))]
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)
  [Module.Finite (CoordinateRing K (ferrersWords D')) (reducedOrderedChartRing K D')]
  [Module.Projective (CoordinateRing K (ferrersWords D')) (reducedOrderedChartRing K D')]
  [Module.Finite (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D' (nestedChartOverlapRing K D E D' E'))]
  [Module.Projective (nestedChartOverlapRing K D E D' E') (orderedChartFiberRing K D' (nestedChartOverlapRing K D E D' E'))]

local notation "firstDual[" a "," b "," ℓ "]" =>
  ((d₁) ((β) a ⊗ₜ[T] familyDeterminantDualCongr (G₂) (G₁) (hG).symm ℓ)).eval ((β) b)
local notation "secondDual[" a "," b "," ℓ "]" => ((d₂) (a ⊗ₜ[T] ℓ)).eval b

local instance orderedCanonicalDualOverlapNativeCanonicalSectionSecondOpen :
    IsOpenImmersion (q₂) := by
  let _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (f₂).toRingHom)) := by
    rw [nestedChartOverlapSecondCoeffHom_specMap]
    infer_instance
  exact IsOpenImmersion.comp _ _

/-- Transfer the second coinduction value to the first canonical coordinate. -/
theorem orderedCanonicalDualOverlapNativeCanonicalSection_eq
    (hq₂ : (q₂) ≫ nestedHilbertToBase K (k + 1) ((k + 1) + 1) = Spec.algebraMap K T)
    (E₂ : (⋀[T]^(2 * ((k + 1) + 1)) (KaehlerDifferential K T)) ≃ₗ[T] Dual T (C₂))
    (V : (N).Opens) (hV : (q₂).opensRange = V) (x : Γ(ω, V)) (f : Dual T (C₁))
    (a b : B₂) (ℓ : Dual T (⋀[T]^((k + 1) + 1) (MvPolynomial PlaneVar T ⧸ (G₂).ideal)))
    (hFirst : ∀ y, f y =
      nestedCanonicalResidualAffineSection_rightValue hq₂ (hQ) E₂ V hV x y)
    (hRead : (nestedCanonicalResidualAffineSectionCoordinates K T (q₂) hq₂ E₂).hom
      ((ω).presheaf.map (eqToHom hV).op x) = secondDual[a,b,ℓ]) :
    f = firstDual[a,b,ℓ] := by
  have hNative := orderedCanonicalDualOverlapNativeCoefficient_eq K k D E D' E' hSocle
    (F₁) (F₂) (G₁) (G₂) (hF) (hG) (hT₁) (hT₂) (c₁) (c₂) a b ℓ
  exact nestedCanonicalResidualSection_eq_of_transferred_values hq₂ (hQ) E₂ V hV x f
    firstDual[a,b,ℓ] secondDual[a,b,ℓ] hFirst hRead hNative

end QtSelection.Geometry.MonomialChart.Atlas
