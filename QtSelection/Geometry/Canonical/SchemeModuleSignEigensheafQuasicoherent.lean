import QtSelection.Geometry.Canonical.SchemeModuleSignEigensheaf
import QtSelection.Geometry.Canonical.ProjectiveTwistBiproductQuasicoherence

/-!
# Quasi-coherence of native finite sign eigensheaves
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Canonical

universe u v

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts


/-- Simultaneous integer eigensheaves of a finite family on a quasi-coherent module are
quasi-coherent. -/
theorem schemeModuleSignEigensheaf_isQuasicoherent {X : Scheme.{u}} {G : Type v} [Finite G]
    {M : X.Modules} [M.IsQuasicoherent] (ρ : G → End M) (χ : G → ℤ) :
    (schemeModuleSignEigensheaf ρ χ).IsQuasicoherent := by
  let _ : Fintype G := Fintype.ofFinite G
  let F : G → X.Modules := fun _ ↦ M
  let _ : ∀ g, (F g).IsQuasicoherent := fun _ ↦ inferInstanceAs M.IsQuasicoherent
  let _ : (∏ᶜ F).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso (biproduct.isoProduct F)
      (ProjectiveSpace.isQuasicoherent_finiteSheafBiproduct F)
  exact isQuasicoherent_kernel (schemeModuleSignRelation ρ χ)

end QtSelection.Geometry.Canonical
