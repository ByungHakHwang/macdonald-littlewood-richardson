import QtSelection.Geometry.Canonical.SchemeModuleAffineExt
import QtSelection.Geometry.Canonical.CochainLinearDualExtNaturality

/-!
# Naturality of the affine section Ext comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex HomologicalComplex Opposite QtSelection.Geometry.Cohomology

namespace QtSelection.Geometry.Canonical

universe u

variable (R : CommRingCat.{u})

local notation "X" => Spec R
local notation "F" => moduleSpecΓFunctor (R := R)
local notation "F₁" => Functor.mapHomologicalComplex (F) (ComplexShape.up ℤ)

private instance : (F).IsRightAdjoint := (tilde.adjunction (R := R)).isRightAdjoint

set_option backward.isDefEq.respectTransparency false in
/-- The affine comparison commutes with a native map of complexes. -/
@[reassoc]
theorem moduleSpecSectionComplexHomologyIso_naturality
    {K L : CochainComplex (X).Modules ℤ} (φ : K ⟶ L) (i : ℤ)
    (hK : ∀ j : ℤ, (K.X j).IsQuasicoherent) (hL : ∀ j : ℤ, (L.X j).IsQuasicoherent) :
    homologyMap ((F₁).map φ) i ≫ (moduleSpecSectionComplexHomologyIso R L i hL).hom =
      (moduleSpecSectionComplexHomologyIso R K i hK).hom ≫ (F).map (homologyMap φ i) := by
  let G := schemeLinearSections (𝟙 (X)) ⊤
  let G₁ := G.mapHomologicalComplex (.up ℤ)
  let e := specLinearGlobalSectionsIso R
  let e₁ := NatIso.mapHomologicalComplex e (.up ℤ)
  let H := homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i
  have h₁ : H.map ((F₁).map φ) ≫ H.map (e₁.inv.app L) = H.map (e₁.inv.app K) ≫ H.map (G₁.map φ) := by
    rw [← H.map_comp, ← H.map_comp, e₁.inv.naturality φ]
  have h₂ := schemeLinearSectionsHomologyIso_naturality (𝟙 (X)) ⊤ (isAffineOpen_top (X)) φ i hK hL
    (schemeComplexHomology_isQuasicoherent K i hK) (schemeComplexHomology_isQuasicoherent L i hL)
  have h₃ : G.map (homologyMap φ i) ≫ e.hom.app (L.homology i) =
      e.hom.app (K.homology i) ≫ (F).map (homologyMap φ i) := e.hom.naturality _
  simp only [moduleSpecSectionComplexHomologyIso, Iso.trans_hom, homologyMapIso_hom, Iso.symm_hom, Category.assoc]
  change H.map ((F₁).map φ) ≫ H.map (e₁.inv.app L) ≫ _ ≫ e.hom.app (L.homology i) =
    H.map (e₁.inv.app K) ≫ _ ≫ e.hom.app (K.homology i) ≫ _
  rw [reassoc_of% h₁]
  change H.map (e₁.inv.app K) ≫ homologyMap (G₁.map φ) i ≫ _ ≫ e.hom.app (L.homology i) = _
  rw [reassoc_of% h₂, h₃]

end QtSelection.Geometry.Canonical
