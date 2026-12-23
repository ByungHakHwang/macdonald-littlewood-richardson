import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualSectionOnEqualOpen

/-!
# Reading canonical sections using two equal affine parametrizations
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

set_option hygiene false
local notation "N" => nestedHilbertScheme S n (n + 1)
local notation "ω" => nestedHilbertCanonicalSheaf S n
local notation "τ" => (N).presheaf.mapIso (eqToIso h₀).op ≪≫ affineSpecOpenCoordinateIso q₀
local notation "L" => ModuleCat.of T (Dual T (nestedChartResidualModuleAt S T q₁))
set_option hygiene true

variable (S T : Type u) [CommRing S] [CommRing T] [Algebra S T] {n : ℕ}

variable (q₀ q₁ : Spec (CommRingCat.of T) ⟶ nestedHilbertScheme S n (n + 1))
  [IsOpenImmersion q₀] [IsOpenImmersion q₁] (he : q₀ = q₁)
  (hq : q₁ ≫ nestedHilbertToBase S n (n + 1) = Spec.algebraMap S T)
  (e : (⋀[T]^(2 * (n + 1)) (KaehlerDifferential S T)) ≃ₗ[T] Dual T (nestedChartResidualModuleAt S T q₁))
  (V : (nestedHilbertScheme S n (n + 1)).Opens) (h₀ : q₀.opensRange = V) (h₁ : q₁.opensRange = V)

/-- Canonical sections can be read in one affine parametrization and
regarded as modules over the scalar coordinates of an equal parametrization. -/
def nestedCanonicalResidualSectionIsoViaEqualPoint :
    (ω).val.obj (op V) ≅ (ModuleCat.restrictScalars (τ).hom.hom).obj (L) :=
  nestedCanonicalResidualSectionIsoOnEqualOpen S T q₁ hq e V h₁ (τ).hom.hom
    (affineSpecOpenCoordinateIsoOnEqualOpen_congr_apply V h₀ h₁ he)

/-- The ordinary value of the resulting linear identification is the native
canonical coordinate in the second parametrization. -/
theorem nestedCanonicalResidualSectionIsoViaEqualPoint_hom_apply (x : Γ(ω, V)) :
    (show Dual T (nestedChartResidualModuleAt S T q₁) from
      (nestedCanonicalResidualSectionIsoViaEqualPoint S T q₀ q₁ he hq e V h₀ h₁).hom x) =
    (nestedCanonicalResidualAffineSectionCoordinates S T q₁ hq e).hom
      ((ω).presheaf.map (eqToHom h₁).op x) := by
  have hs : nestedCanonicalResidualSectionIsoViaEqualPoint S T q₀ q₁ he hq e V h₀ h₁ =
      nestedCanonicalResidualSectionIsoOnEqualOpen S T q₁ hq e V h₁ (τ).hom.hom
      (affineSpecOpenCoordinateIsoOnEqualOpen_congr_apply V h₀ h₁ he) := rfl
  have h := nestedCanonicalResidualSectionIsoOnEqualOpen_hom_apply S T q₁ hq e V h₁ (τ).hom.hom
    (affineSpecOpenCoordinateIsoOnEqualOpen_congr_apply V h₀ h₁ he) x
  -- Over a variable isomorphism, the kernel does not unfold the affine section coordinates.
  obtain ⟨r, r_def⟩ : ∃ r, r = nestedCanonicalResidualSectionIsoViaEqualPoint S T q₀ q₁ he hq e V h₀ h₁ :=
    ⟨_, rfl⟩
  rw [← r_def] at hs ⊢
  obtain ⟨r', r_def'⟩ : ∃ r', r' = nestedCanonicalResidualSectionIsoOnEqualOpen S T q₁ hq e V h₁ (τ).hom.hom
      (affineSpecOpenCoordinateIsoOnEqualOpen_congr_apply V h₀ h₁ he) := ⟨_, rfl⟩
  rw [← r_def'] at h hs
  subst hs
  exact h

end QtSelection.Geometry.MonomialChart.Atlas
