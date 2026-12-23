import QtSelection.Geometry.MonomialChart.Atlas.AffineSectionCoordinatesCongruence
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualAffineCoordinates

/-!
# Canonical residual coordinates over an equal ambient open
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option hygiene false
local notation "ω" => nestedHilbertCanonicalSheaf S n
local notation "H" => ModuleCat.of T (Dual T (nestedChartResidualModuleAt S T q))
set_option hygiene true

variable (S T : Type u) [CommRing S] [CommRing T] [Algebra S T] {n : ℕ}

variable (q : Spec (CommRingCat.of T) ⟶ nestedHilbertScheme S n (n + 1)) [IsOpenImmersion q]
  (hq : q ≫ nestedHilbertToBase S n (n + 1) = Spec.algebraMap S T)
  (e : (⋀[T]^(2 * (n + 1)) (KaehlerDifferential S T)) ≃ₗ[T] Dual T (nestedChartResidualModuleAt S T q))

variable (V : (nestedHilbertScheme S n (n + 1)).Opens) (hV : q.opensRange = V)
  (f : Γ(nestedHilbertScheme S n (n + 1), V) →+* T)
  (hf : ∀ x : Γ(nestedHilbertScheme S n (n + 1), V),
    f x = (affineSpecOpenCoordinateIso q).hom ((nestedHilbertScheme S n (n + 1)).presheaf.map (eqToHom hV).op x))

/-- The canonical identification is linear over the prescribed
compatible coefficient homomorphism on the ambient affine open. -/
def nestedCanonicalResidualSectionIsoOnEqualOpen :
    (ω).val.obj (op V) ≅ (ModuleCat.restrictScalars f).obj (H) :=
  affineModuleSectionCoordinatesAlongHom V hV (ω) (H)
    (nestedCanonicalResidualAffineSectionIso S T q hq e) f hf

/-- Underlying the linear coordinate map is the native canonical
functional after restricting the actual section to the affine point's range. -/
theorem nestedCanonicalResidualSectionIsoOnEqualOpen_hom_apply (x : Γ(ω, V)) :
    (show Dual T (nestedChartResidualModuleAt S T q) from
      (nestedCanonicalResidualSectionIsoOnEqualOpen S T q hq e V hV f hf).hom x) =
    (nestedCanonicalResidualAffineSectionCoordinates S T q hq e).hom
      ((ω).presheaf.map (eqToHom hV).op x) :=
  affineModuleSectionCoordinatesAlongHom_apply V hV (ω) (H)
    (nestedCanonicalResidualAffineSectionIso S T q hq e) f hf x

end QtSelection.Geometry.MonomialChart.Atlas
