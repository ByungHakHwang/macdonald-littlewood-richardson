import QtSelection.Geometry.MonomialChart.Atlas.AffineChartSectionRestriction

/-!
# Section transport through two descriptions of an affine open
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
  (q : Spec (CommRingCat.of T) ⟶ X) [IsOpenImmersion q]
  (hq : q = Spec.algebraMap R T ≫ j)

/-- The affine coefficient-linear section comparison acts by transporting
actual sections along the corresponding equality of opens. -/
theorem affineModuleSectionsIsoOfFactor_hom_eqToHom_apply
    (U : (Spec (CommRingCat.of R)).Opens) (h : q.opensRange = j ''ᵁ U)
    (M : X.Modules) (x : Γ(M.restrict j, U)) :
    (affineModuleSectionsIsoOfFactor j q hq U h M).hom x =
      M.presheaf.map (eqToHom h).op ((M.restrictAppIso j U).hom x) := rfl

/-- Going through any ambient presentation of the image open gives the
same transport of the actual section. -/
theorem affineModuleSectionsIsoOfFactor_hom_via_eqToHom
    (U : (Spec (CommRingCat.of R)).Opens) (V : X.Opens)
    (h₁ : q.opensRange = V) (h₂ : j ''ᵁ U = V)
    (M : X.Modules) (x : Γ(M.restrict j, U)) :
    M.presheaf.map (eqToHom h₁).op (M.presheaf.map (eqToHom h₂.symm).op x) =
      (affineModuleSectionsIsoOfFactor j q hq U (h₁.trans h₂.symm) M).hom x := by
  rw [affineModuleSectionsIsoOfFactor_hom_eqToHom_apply]
  change M.presheaf.map (eqToHom h₁).op (M.presheaf.map (eqToHom h₂.symm).op x) =
    M.presheaf.map (eqToHom (h₁.trans h₂.symm)).op x
  let f := (eqToHom h₂.symm).op
  let g := (eqToHom h₁).op
  let v := (eqToHom (h₁.trans h₂.symm)).op
  have hf : f ≫ g = v := Subsingleton.elim _ _
  change M.presheaf.map g (M.presheaf.map f x) = M.presheaf.map v x
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hf]

end QtSelection.Geometry.MonomialChart.Atlas
