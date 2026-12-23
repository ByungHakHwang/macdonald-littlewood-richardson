import QtSelection.Geometry.MonomialChart.Atlas.PrincipalOpen
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Testing an affine image ideal on principal opens meeting the image
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u


variable {R : Type u} [CommRing R] {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of R)) [QuasiCompact f]

set_option quotPrecheck false

local notation "Y" => Spec (CommRingCat.of R)
local notation "V" => fun s : R ↦ (principalMap s) ''ᵁ ⊤
local notation "a" => (Scheme.ΓSpecIso (CommRingCat.of R)).inv
local notation "aₛ" => fun s : R ↦ (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away s))).inv

private theorem principalMap_invApp_top_algebraMap (s r : R) :
    ((principalMap s).appIso ⊤).inv (aₛ s (algebraMap R (Localization.Away s) r)) =
      ((Y).presheaf.map (homOfLE (le_top : V s ≤ ⊤)).op) (a r) := by
  let u := principalMap s
  let V₀ := V s
  have hNat : (Y).presheaf.map (homOfLE (le_top : V₀ ≤ ⊤)).op ≫ (u.appIso ⊤).hom = u.appTop := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    exact (Scheme.Hom.app_eq_appLE (f := u) (U := ⊤)).symm
  have hValue : (u.appIso ⊤).hom (((Y).presheaf.map (homOfLE (le_top : V₀ ≤ ⊤)).op) (a r)) =
      aₛ s (algebraMap R (Localization.Away s) r) := by
    let q := CommRingCat.ofHom (algebraMap R (Localization.Away s))
    calc
      _ = u.appTop (a r) := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hNat) (a r)
      _ = _ := (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality q)) r).symm
  apply (u.appIso ⊤).commRingCatIsoToRingEquiv.injective
  change (u.appIso ⊤).hom ((u.appIso ⊤).inv _) = _
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id]
  exact hValue.symm

private theorem mem_comap_ker_principal_iff (s r : R) :
    aₛ s (algebraMap R (Localization.Away s) r) ∈
      (f.ker.comap (principalMap s)).ideal ⟨⊤, isAffineOpen_top _⟩ ↔
    (X.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ V s ≤ ⊤)).op) (f.appTop (a r)) = 0 := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap,
    principalMap_invApp_top_algebraMap, Scheme.Hom.ker_apply, RingHom.mem_ker]
  rw [← CommRingCat.comp_apply, f.naturality]
  rfl

/-- An affine image ideal is detected by restricting it to a family of
principal opens covering the image of the morphism. -/
theorem mem_ker_idealTop_iff_principal_cover (B : Set R)
    (hCover : ∀ x : X, ∃ s ∈ B, f x ∈ PrimeSpectrum.basicOpen s) (r : R) :
    a r ∈ f.ker.ideal ⟨⊤, isAffineOpen_top _⟩ ↔
      ∀ s ∈ B, aₛ s (algebraMap R (Localization.Away s) r) ∈
        (f.ker.comap (principalMap s)).ideal ⟨⊤, isAffineOpen_top _⟩ := by
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
  constructor
  · intro h s hs
    change f.appTop (a r) = 0 at h
    rw [mem_comap_ker_principal_iff f, h, map_zero]
  · intro hs
    apply X.IsSheaf.section_ext
    intro x hx
    obtain ⟨s, hsB, hsx⟩ := hCover x
    have hV : V s = PrimeSpectrum.basicOpen s :=
      ((principalMap s).image_top_eq_opensRange).trans (principalMap_opensRange s)
    have hxV : x ∈ f ⁻¹ᵁ V s := by
      change f x ∈ V s
      rwa [hV]
    refine ⟨f ⁻¹ᵁ V s, le_top, hxV, ?_⟩
    rw [map_zero]
    exact (mem_comap_ker_principal_iff f s r).mp (hs s hsB)

end QtSelection.Geometry.MonomialChart.Atlas
