import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Stalk

/-!
# Stalk actions at fixed points

A scheme automorphism fixing a point induces an automorphism of its stalk.
Equivariant maps between schemes give equivariant maps of these stalks.
-/

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry

universe u

noncomputable section

variable {X Y : Scheme.{u}}

/-- The pullback automorphism on the stalk at a fixed point. -/
def fixedPointStalkIso (e : X ≅ X) (x : X) (hx : e.hom x = x) :
    X.presheaf.stalk x ≅ X.presheaf.stalk x := by
  let : IsOpenImmersion e.hom := inferInstance
  let : IsIso (e.hom.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.mp ‹_›).2 x
  exact X.presheaf.stalkCongr (.of_eq hx.symm) ≪≫ asIso (e.hom.stalkMap x)

@[simp]
theorem fixedPointStalkIso_hom (e : X ≅ X) (x : X) (hx : e.hom x = x) :
    (fixedPointStalkIso e x hx).hom =
      (X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ e.hom.stalkMap x := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Taking stalks at fixed points preserves the equivariance square. -/
theorem fixedPointStalkIso_naturality (f : X ⟶ Y) (eX : X ≅ X) (eY : Y ≅ Y)
    (he : f ≫ eY.hom = eX.hom ≫ f) (x : X)
    (hx : eX.hom x = x) (hy : eY.hom (f x) = f x) :
    (fixedPointStalkIso eY (f x) hy).hom ≫ f.stalkMap x =
      f.stalkMap x ≫ (fixedPointStalkIso eX x hx).hom := by
  simp only [fixedPointStalkIso_hom, Category.assoc]
  rw [← Scheme.Hom.stalkMap_comp f eY.hom, Scheme.Hom.stalkMap_congr_hom _ _ he x]
  conv_rhs =>
    rw [f.stalkMap_congr_point_assoc x (eX.hom x) hx.symm,
      ← Scheme.Hom.stalkMap_comp eX.hom f]
  rw [← Category.assoc]
  congr 1
  simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_comp]

@[simp]
theorem fixedPointStalkIso_refl (x : X) (hx : (Iso.refl X).hom x = x) :
    fixedPointStalkIso (Iso.refl X) x hx = Iso.refl _ := by
  apply Iso.ext
  simp only [fixedPointStalkIso_hom, Iso.refl_hom, Scheme.Hom.stalkMap_id]
  change X.presheaf.stalkSpecializes (specializes_refl x) ≫ 𝟙 _ = 𝟙 _
  rw [TopCat.Presheaf.stalkSpecializes_refl, Category.comp_id]

/-- For an automorphism over a base scheme, the fixed-point stalk action
commutes with the structure map from the stalk of the base. -/
theorem stalkMap_comp_fixedPointStalkIso (f : X ⟶ Y) (e : X ≅ X) (he : e.hom ≫ f = f)
    (x : X) (hx : e.hom x = x) :
    f.stalkMap x ≫ (fixedPointStalkIso e x hx).hom = f.stalkMap x := by
  have hy : (Iso.refl Y).hom (f x) = f x := by simp
  have h := fixedPointStalkIso_naturality f e (Iso.refl Y)
    (by simpa only [Iso.refl_hom, Category.comp_id] using he.symm) x hx hy
  rw [fixedPointStalkIso_refl (f x) hy, Iso.refl_hom, Category.id_comp] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- A map from an affine local scheme fixed by an automorphism induces an
invariant map from the stalk at its closed-point image. -/
theorem fixedPointStalkIso_comp_stalkClosedPointTo {R : Type u} [CommRing R] [IsLocalRing R]
    (e : X ≅ X) (p : Spec (CommRingCat.of R) ⟶ X) (hp : p ≫ e.hom = p)
    (hx : e.hom (p (IsLocalRing.closedPoint R)) = p (IsLocalRing.closedPoint R)) :
    (fixedPointStalkIso e _ hx).hom ≫ Scheme.stalkClosedPointTo p =
      Scheme.stalkClosedPointTo p := by
  let x := IsLocalRing.closedPoint R
  rw [fixedPointStalkIso_hom, Category.assoc, ← Scheme.stalkClosedPointTo_comp p e.hom]
  change (X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫
      ((p ≫ e.hom).stalkMap x ≫ (stalkClosedPointIso (CommRingCat.of R)).hom) =
    p.stalkMap x ≫ (stalkClosedPointIso (CommRingCat.of R)).hom
  rw [Scheme.Hom.stalkMap_congr_hom _ _ hp x]
  simp only [← Category.assoc, TopCat.Presheaf.stalkCongr_hom,
    TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl]
  rw [Category.id_comp]

end

end QtSelection.Geometry
