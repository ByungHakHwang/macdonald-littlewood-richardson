import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualAffineCoordinates

/-!
# Canonical section coordinates over equal affine points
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

/-- An equality between the two native pairings gives the same scalar
on the common ambient canonical section in either affine coordinate system. -/
theorem nestedCanonicalResidualAffineSectionCoordinates_congr
    {q q' : (Y) ⟶ (N)} [IsOpenImmersion q] [IsOpenImmersion q']
    (hq : q ≫ (π) = Spec.algebraMap S T) (hq' : q' ≫ (π) = Spec.algebraMap S T)
    (hqq' : q = q') (E : (D) ≃ₗ[T] Dual T L[q]) (E' : (D) ≃ₗ[T] Dual T L[q'])
    (hE : ∀ (z : (D)) (y : L[q]), E z y =
      E' z ((eqToHom (congrArg (nestedChartResidualModuleAt S T) hqq')) y))
    (V : (N).Opens) (hV : q.opensRange = V) (hV' : q'.opensRange = V)
    (x : Γ(ω, V)) (y : L[q]) :
    (nestedCanonicalResidualAffineSectionCoordinates S T q hq E).hom
        ((ω).presheaf.map (eqToHom hV).op x) y =
    (nestedCanonicalResidualAffineSectionCoordinates S T q' hq' E').hom
        ((ω).presheaf.map (eqToHom hV').op x)
        ((eqToHom (congrArg (nestedChartResidualModuleAt S T) hqq')) y) := by
  subst q'
  exact hE _ y

end QtSelection.Geometry.MonomialChart.Atlas
