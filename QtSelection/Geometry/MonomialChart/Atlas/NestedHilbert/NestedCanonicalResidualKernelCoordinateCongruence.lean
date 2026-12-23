import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualCoordinateCongruence
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedChartResidualReclassification

/-!
# Canonical section coordinates on the reclassified residual kernel
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical

universe u


variable {S T : Type u} [CommRing S] [CommRing T] [Algebra S T] {n : ℕ}

local notation "N" => nestedHilbertScheme S n (n + 1)
local notation "Y" => Spec (CommRingCat.of T)
local notation "π" => nestedHilbertToBase S n (n + 1)
local notation "ω" => nestedHilbertCanonicalSheaf S n
local notation "D" => ⋀[T]^(2 * (n + 1)) (KaehlerDifferential S T)
local notation "L[" q "]" => nestedChartResidualModuleAt S T q

local notation "ι" => nestedHilbertInclusion S n (n + 1)
local notation "F[" t "]" => nestedHilbertFirstFamily S n (n + 1) ((t) ≫ (ι))
local notation "G[" t "]" => nestedHilbertSecondFamily S n (n + 1) ((t) ≫ (ι))
local notation "h[" t "]" => nestedHilbert_affinePoint_containment S n (t)

/-- Evaluate the target canonical coordinates on the transported residual vector. -/
def nestedCanonicalResidualAffineSection_rightValue
    {q q' : (Y) ⟶ (N)} [IsOpenImmersion q']
    (hq' : q' ≫ (π) = Spec.algebraMap S T) (hqq' : q = q')
    (E' : (D) ≃ₗ[T] Dual T L[q']) (V : (N).Opens) (hV' : q'.opensRange = V)
    (x : Γ(ω, V)) (y : L[q]) : T :=
  (nestedCanonicalResidualAffineSectionCoordinates S T q' hq' E').hom
    ((ω).presheaf.map (eqToHom hV').op x)
    (containmentKernelCongr (h[q]) (h[q'])
      (congrArg (fun t : (Y) ⟶ (N) ↦ F[t]) hqq')
      (congrArg (fun t : (Y) ⟶ (N) ↦ G[t]) hqq') y)

/-- An identified target functional computes the transported evaluation. -/
theorem nestedCanonicalResidualAffineSection_rightValue_eq_of_coordinate
    {q q' : (Y) ⟶ (N)} [IsOpenImmersion q']
    (hq' : q' ≫ (π) = Spec.algebraMap S T) (hqq' : q = q')
    (E' : (D) ≃ₗ[T] Dual T L[q']) (V : (N).Opens) (hV' : q'.opensRange = V)
    (x : Γ(ω, V)) (y : L[q]) (a : Dual T L[q'])
    (he : (nestedCanonicalResidualAffineSectionCoordinates S T q' hq' E').hom
      ((ω).presheaf.map (eqToHom hV').op x) = a) :
    nestedCanonicalResidualAffineSection_rightValue hq' hqq' E' V hV' x y =
      a (containmentKernelCongr (h[q]) (h[q'])
        (congrArg (fun t : (Y) ⟶ (N) ↦ F[t]) hqq')
        (congrArg (fun t : (Y) ⟶ (N) ↦ G[t]) hqq') y) :=
  congrArg (fun b : Dual T L[q'] ↦ b _) he

/-- An equality between the two native pairings gives the same scalar
on the common ambient canonical section in either affine coordinate system. -/
theorem nestedCanonicalResidualAffineSectionCoordinates_congr_kernel
    {q q' : (Y) ⟶ (N)} [IsOpenImmersion q] [IsOpenImmersion q']
    (hq : q ≫ (π) = Spec.algebraMap S T) (hq' : q' ≫ (π) = Spec.algebraMap S T)
    (hqq' : q = q') (E : (D) ≃ₗ[T] Dual T L[q]) (E' : (D) ≃ₗ[T] Dual T L[q'])
    (hE : ∀ (z : (D)) (y : L[q]), E z y =
      E' z ((eqToHom (congrArg (nestedChartResidualModuleAt S T) hqq')) y))
    (V : (N).Opens) (hV : q.opensRange = V) (hV' : q'.opensRange = V)
    (x : Γ(ω, V)) (y : L[q]) :
    (nestedCanonicalResidualAffineSectionCoordinates S T q hq E).hom
        ((ω).presheaf.map (eqToHom hV).op x) y =
    nestedCanonicalResidualAffineSection_rightValue hq' hqq' E' V hV' x y := by
  have he := nestedCanonicalResidualAffineSectionCoordinates_congr hq hq' hqq' E E' hE V hV hV' x y
  rw [nestedChartResidualModuleAt_eqToHom_apply S T hqq' y] at he
  exact he

end QtSelection.Geometry.MonomialChart.Atlas
