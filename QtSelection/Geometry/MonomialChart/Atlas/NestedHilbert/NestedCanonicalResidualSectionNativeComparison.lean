import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualKernelCoordinateCongruence
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualSectionViaEqualPoint

/-!
# Comparing actual canonical section coordinates via their native pairings
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option backward.isDefEq.respectTransparency false

variable (S T : Type u) [CommRing S] [CommRing T] [Algebra S T] {n : ℕ}

local notation "ω" => nestedHilbertCanonicalSheaf S n
local notation "D" => ⋀[T]^(2 * (n + 1)) (KaehlerDifferential S T)
local notation "L[" q "]" => nestedChartResidualModuleAt S T q

variable (q₀ q₁ q₂ : Spec (CommRingCat.of T) ⟶ nestedHilbertScheme S n (n + 1))
  [IsOpenImmersion q₀] [IsOpenImmersion q₁] [IsOpenImmersion q₂]
  (h₀₁ : q₀ = q₁) (h₁₂ : q₁ = q₂)
  (h₁ : q₁ ≫ nestedHilbertToBase S n (n + 1) = Spec.algebraMap S T)
  (h₂ : q₂ ≫ nestedHilbertToBase S n (n + 1) = Spec.algebraMap S T)
  (e₁ : (⋀[T]^(2 * (n + 1)) (KaehlerDifferential S T)) ≃ₗ[T] Dual T (nestedChartResidualModuleAt S T q₁))
  (e₂ : (⋀[T]^(2 * (n + 1)) (KaehlerDifferential S T)) ≃ₗ[T] Dual T (nestedChartResidualModuleAt S T q₂))
  (V : (nestedHilbertScheme S n (n + 1)).Opens)
  (hV₀ : q₀.opensRange = V) (hV₁ : q₁.opensRange = V) (hV₂ : q₂.opensRange = V)

/-- After transporting the ambient scalar ring, the section coordinates
still give the same evaluation whenever the two native pairings agree. -/
theorem nestedCanonicalResidualSectionIsoViaEqualPoint_hom_same_value
    (he : ∀ (z : D) (y : L[q₁]), e₁ z y =
      e₂ z ((eqToHom (congrArg (nestedChartResidualModuleAt S T) h₁₂)) y))
    (x : Γ(ω, V)) (y : L[q₁]) :
    (show Dual T L[q₁] from
      (nestedCanonicalResidualSectionIsoViaEqualPoint S T q₀ q₁ h₀₁ h₁ e₁ V hV₀ hV₁).hom x) y =
      nestedCanonicalResidualAffineSection_rightValue h₂ h₁₂ e₂ V hV₂ x y := by
  have hRead := nestedCanonicalResidualSectionIsoViaEqualPoint_hom_apply S T q₀ q₁ h₀₁ h₁
    e₁ V hV₀ hV₁ x
  exact (congrArg (fun a : Dual T L[q₁] ↦ a y) hRead).trans
    (nestedCanonicalResidualAffineSectionCoordinates_congr_kernel h₁ h₂ h₁₂ e₁ e₂ he V hV₁ hV₂ x y)

end QtSelection.Geometry.MonomialChart.Atlas
