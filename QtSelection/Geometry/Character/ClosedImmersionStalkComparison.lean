import QtSelection.Geometry.Character.LocalClosedImmersionQuotient
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Comparing the actual local map with an affine chart localization
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace QtSelection.Geometry

set_option backward.isDefEq.respectTransparency false in
/-- For compatible open affine charts, the map on the original stalks is
exactly the localized affine algebra map under the two stalk isomorphisms. -/
theorem exists_stalkIso_closedImmersionLocalAlgHom
    {K : Type u} [CommRing K] {A B : CommRingCat.{u}} [Algebra K A] [Algebra K B]
    {X Y : Scheme.{u}} (j : X ⟶ Y) (a : Spec A ⟶ Y) (b : Spec B ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b] (f : A →ₐ[K] B)
    (hc : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a = b ≫ j)
    (y : PrimeSpectrum B) :
    ∃ (eY : Y.presheaf.stalk (j (b y)) ≅
        CommRingCat.of (Localization.AtPrime (y.comap f.toRingHom).asIdeal))
      (eX : X.presheaf.stalk (b y) ≅ CommRingCat.of (Localization.AtPrime y.asIdeal)),
      eY.hom ≫ CommRingCat.ofHom (closedImmersionLocalAlgHom f y.asIdeal).toRingHom =
        j.stalkMap (b y) ≫ eX.hom := by
  let s := CommRingCat.ofHom f.toRingHom
  let p := y.comap f.toRingHom
  have hpt : a p = j (b y) := congrArg (fun g : Spec B ⟶ Y ↦ g y) hc
  let u := Y.presheaf.stalkCongr (.of_eq hpt.symm)
  let : IsIso (a.stalkMap p) := IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion a› |>.2 p
  let : IsIso (b.stalkMap y) := IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion b› |>.2 y
  refine ⟨u ≪≫ asIso (a.stalkMap p) ≪≫ Spec.stalkIso A p,
    asIso (b.stalkMap y) ≪≫ Spec.stalkIso B y, ?_⟩
  have hl : (Spec.stalkIso A p).hom ≫
      CommRingCat.ofHom (closedImmersionLocalAlgHom f y.asIdeal).toRingHom =
      (Spec.map s).stalkMap y ≫ (Spec.stalkIso B y).hom := by
    have hloc : (Spec.stalkIso A p).hom ≫
        CommRingCat.ofHom (closedImmersionLocalAlgHom f y.asIdeal).toRingHom ≫
        (Spec.stalkIso B y).inv = (Spec.map s).stalkMap y :=
      Scheme.localRingHom_comp_stalkIso s y
    rw [← hloc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hsq : u.hom ≫ (Spec.map s ≫ a).stalkMap y = (b ≫ j).stalkMap y := by
    rw [Scheme.Hom.stalkMap_congr_hom _ _ hc, ← Category.assoc]
    have hcomp : u.hom ≫ (Y.presheaf.stalkCongr (.of_eq (by exact hpt))).hom =
        𝟙 (Y.presheaf.stalk (j (b y))) := by
      simp only [u, TopCat.Presheaf.stalkCongr_hom,
        TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl]
    rw [hcomp, Category.id_comp]
  simp only [Iso.trans_hom, asIso_hom, Category.assoc, hl]
  change u.hom ≫ a.stalkMap ((Spec.map s) y) ≫ (Spec.map s).stalkMap y ≫
    (Spec.stalkIso B y).hom = _
  simpa only [Scheme.Hom.stalkMap_comp, Category.assoc] using
    congrArg (· ≫ (Spec.stalkIso B y).hom) hsq

end QtSelection.Geometry
