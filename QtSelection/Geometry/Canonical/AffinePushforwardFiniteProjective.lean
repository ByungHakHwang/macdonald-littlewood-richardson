import QtSelection.Geometry.Canonical.AffineCoherentPushforward
import QtSelection.Geometry.Canonical.RelativeExteriorAffine
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Finite projective direct-image sections and relative determinant quasicoherence
-/

noncomputable section


open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Canonical

universe u

/-- The structure-module direct image along a finite flat morphism over a
locally Noetherian scheme has finite projective sections on each affine open. -/
theorem schemeModuleUnitPushforward_sections_finite_projective {Z X : Scheme.{u}}
    (a : Z ⟶ X) [IsFinite a] [Flat a] [IsLocallyNoetherian X] (U : X.Opens) (hU : IsAffineOpen U) :
    Module.Finite Γ(X, U) Γ((Scheme.Modules.pushforward a).obj (SheafOfModules.unit Z.ringCatSheaf), U) ∧
      Module.Projective Γ(X, U) Γ((Scheme.Modules.pushforward a).obj (SheafOfModules.unit Z.ringCatSheaf), U) := by
  let R := Γ(X, U)
  let S := Γ(Z, a ⁻¹ᵁ U)
  let _ : Algebra R S := (a.app U).hom.toAlgebra
  let _ : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let _ : Module.Finite R S := a.finite_app U hU
  let _ : Module.Flat R S := RingHom.flat_algebraMap_iff.mp (by
    change (a.app U).hom.Flat
    rw [a.app_eq_appLE]
    exact a.flat_appLE hU (hU.preimage a) le_rfl)
  let _ : Module.FinitePresentation R S := Module.finitePresentation_of_finite R S
  change Module.Finite R S ∧ Module.Projective R S
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

/-- The actual exterior cotangent sheaf relative to an affine base is
quasicoherent in every exterior degree. -/
theorem relativeExteriorCotangent_isQuasicoherent {S : Type u} [CommRing S] {X : Scheme.{u}}
    (π : X ⟶ Spec (CommRingCat.of S)) (n : ℕ) :
    (relativeExteriorCotangentSheaf S π n).IsQuasicoherent := by
  apply Scheme.Modules.isQuasicoherent_of_affineSpecRestrictions
  intro U hU
  obtain ⟨c, hc⟩ := Spec.map_surjective (hU.fromSpec ≫ π)
  let _ : Algebra S Γ(X, U) := c.hom.toAlgebra
  have h : hU.fromSpec ≫ π = Spec.map (CommRingCat.ofHom (algebraMap S Γ(X, U))) := hc.symm
  let e := relativeExteriorCotangentChartIsoTilde S π Γ(X, U) hU.fromSpec h n
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso e.symm inferInstance

end QtSelection.Geometry.Canonical
